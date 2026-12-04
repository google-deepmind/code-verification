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
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates

/-!
# SR-10 Router Query Certificates — `RouterQuerySessOKGen`

**Not trusted.** §2C Monadic `HybridCosted` Subroutines: `prependNewSkippedBody`, `genStepKcBody`, `genUpToBody`, & `corruptSender` (split from `RouterQuerySessOK` to keep every module well below 540s).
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

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen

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

open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (HybHsAtomTy
  SessOK.liftRe_ret_pure SessOK.opaqueB_le ShieldLe exprFitsW_of_pureBoundE
  exprWork_zero_of_noOpsB liftQFree_of_noOpsB noOpsB noOpsB_of_pureBoundE optMax2 pureBoundE)
open Computational.Proofs.WordRAM.Session.AutoSessRestRouter (substOK_of_real_coinComp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst (PureEnvMap
  SessOK.liftSubstPureOp compilePureComp_renameM_eq compilePureExpr_multi_eq_prgZero envTopFst
  evalEnvMap_envTopFst exprFitsW_substExpr isWireOnly_envTopFst liftFsCoinComp_renameM_eq
  liftFsSlotComp_renameM_eq noMLoopsB noMLoopsB_compilePureComp noMLoopsB_liftFsSlotComp
  noOpsB_compilePureExpr noOpsB_liftFsExpr noOpsB_substExpr pureBoundE_compilePureExpr
  pureBoundE_liftFsExpr pureBoundE_substExpr substQueryComp_renameM_eq)

section HybMonadicSubroutines

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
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

/-- Compositional `real`-branch `SessOK` rule for `callC arg body = .bind (.ret arg) body` where
`body = body0.renameM renId1` on the small `HybridCosted` source AST (`rfl`!). -/
theorem SessOK.liftCallC_real
    {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ unifSpec}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ (coinOnlyBaseIface ℓ Pt))
    {Γ : List (Ty S₁)} {dom cod : Ty S₁}
    (arg : Expr O₁ Γ dom) (body : Comp O₁ I₁ (dom :: Γ) cod) (body0 : Comp O₁ I₁ [dom] cod)
    (hbody : body = body0.renameM renId1)
    {P : Env (mapPureCtx M.baseTy Γ) → Prop}
    {Qa : Env (mapPureCtx M.baseTy Γ) → (mapTy M.baseTy dom).denote → Prop}
    {Pm : (mapTy M.baseTy dom).denote → Prop}
    {Qm : (mapTy M.baseTy dom).denote → (mapTy M.baseTy cod).denote → Prop}
    {Q : Env (mapPureCtx M.baseTy Γ) → (mapTy M.baseTy cod).denote → Prop}
    {Ba Bm B : ℕ}
    (hm : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => Pm (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (compilePureComp M body0)))
      (fun ρ y => Qm (envHd ρ) y) Bm)
    (ha : SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (compilePureExpr M arg)))
      Qa Ba)
    (hPm : ∀ ρ x, P ρ → Qa ρ x → Pm x)
    (hpost : ∀ ρ x y, P ρ → Qa ρ x → Qm x y → Q ρ y)
    (hB : Ba + Bm ≤ B) :
    SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (compilePureComp M (.bind (.ret arg) body))))
      Q B := by
  have heq :
      liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureComp M (.bind (.ret arg) body)) =
      .bind (.ret (liftFsExpr (compilePureExpr M arg)))
        ((liftFsCoinComp (compilePureComp M body0)).renameM renId1) := by
    subst hbody
    change Comp.bind (Comp.ret _)
      (liftFsCoinComp (compilePureComp M (body0.renameM renId1))) = _
    rw [compilePureComp_renameM_eq M renId1 renId1
      (fun _ v => by cases v with | zero => rfl | succ w => cases w) body0,
      liftFsCoinComp_renameM_eq]
  rw [heq]
  exact (SessOK.liftRe_bind ha
    ((SessOK.liftRe_renId1 hm).conseq
      (fun ρ' h => hPm (envTl ρ') (envHd ρ') h.1 h.2)
      (fun ρ' y h hy => hpost (envTl ρ') (envHd ρ') y h.1 h.2 hy) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) hB

/-- Compositional `slot`-branch `SubstOK` rule for `callC arg body = .bind (.ret arg) body` where
`body = body0.renameM renId1` (`rfl`!) and `noMLoopsB` holds (`rfl`!). Eliminates `Γ` and `envMap`
when certifying `body0`! -/
theorem SubstOK.liftCallC_slot
    {S₁ : Sig} {O₁ : Ops S₁}
    {I₁ : Iface S₁ (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ (slotOtccaTargetIface ℓ Pt))
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {dom cod : Ty S₁} {rStTy : Ty (atomicSig ℓ Pt)}
    {qImpl : (g : OTCCATag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        [(slotOtccaTargetIface ℓ Pt).dom g, rStTy]
        (.prod ((slotOtccaTargetIface ℓ Pt).cod g) rStTy)}
    (envMap : ∀ ⦃u⦄, Var (mapPureCtx M.baseTy Γ) u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u)
    (rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy)
    (arg : Expr O₁ Γ dom) (body : Comp O₁ I₁ (dom :: Γ) cod) (body0 : Comp O₁ I₁ [dom] cod)
    (hbody : body = body0.renameM renId1)
    (hml : noMLoopsB (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureComp M body0)) = true)
    {P : Env Δ → Prop}
    {Qa : Env Δ → ((mapTy M.baseTy dom).prod rStTy).denote → Prop}
    {Pm : ((mapTy M.baseTy dom).prod rStTy).denote → Prop}
    {Qm : ((mapTy M.baseTy dom).prod rStTy).denote → ((mapTy M.baseTy cod).prod rStTy).denote → Prop}
    {Q : Env Δ → ((mapTy M.baseTy cod).prod rStTy).denote → Prop}
    {Ba Bm B : ℕ}
    (hm : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf
      (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl
      (envTopFst (Δ := Δ)) (.snd (.var .zero))
      (fun ρ' => Pm (envHd ρ'))
      (liftFsSlotComp (compilePureComp M body0))
      (fun ρ' y => Qm (envHd ρ') y) Bm)
    (ha : SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (.pair (substExpr envMap (liftFsExpr (compilePureExpr M arg))) rExpr))
      Qa Ba)
    (hPm : ∀ ρ xr, P ρ → Qa ρ xr → Pm xr)
    (hpost : ∀ ρ xr yr, P ρ → Qa ρ xr → Qm xr yr → Q ρ yr)
    (hB : Ba + Bm ≤ B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf
      (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl
      envMap rExpr P
      (liftFsSlotComp (compilePureComp M (.bind (.ret arg) body)))
      Q B := by
  refine .direct ?_
  have hSubEq :
      substQueryComp (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr
        (liftFsSlotComp (compilePureComp M (.bind (.ret arg) body))) =
      .bind (.ret (.pair (substExpr envMap (liftFsExpr (compilePureExpr M arg))) rExpr))
        (substQueryComp (fun s {_} e => liftBaseSamp s e) qImpl
          (envTopFst (Δ := Δ)) (.snd (.var .zero))
          (liftFsSlotComp (compilePureComp M body0))) := by
    subst hbody
    change Comp.bind _
      (substQueryComp (fun s {_} e => liftBaseSamp s e) qImpl
        (liftEnvFst envMap) (.snd (.var .zero))
        (liftFsSlotComp (compilePureComp M (body0.renameM renId1)))) = _
    rw [compilePureComp_renameM_eq M renId1 renId1
      (fun _ v => by cases v with | zero => rfl | succ w => cases w) body0,
      liftFsSlotComp_renameM_eq]
    exact congrArg (Comp.bind _)
      (substQueryComp_renameM_eq (fun s {_} e => liftBaseSamp s e) qImpl
        renId1 (liftEnvFst envMap) (envTopFst (Δ := Δ)) (.snd (.var .zero))
        (fun _ v => by cases v with | zero => rfl | succ w => cases w) _ hml)
  rw [hSubEq]
  exact (SessOK.liftRe_bind ha
    (hm.sessOK.conseq
      (fun ρ' h => hPm (envTl ρ') (envHd ρ') h.1 h.2)
      (fun ρ' yr h hy => hpost (envTl ρ') (envHd ρ') yr h.1 h.2 hy) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) hB

/-! #### 1. `prependNewSkippedBody` (`real` & `slot`, `0` work, `0` queries) -/

theorem prependNewSkippedBody_real_sessOK {capK u uMax qR j : ℕ} (hu : u ≤ uMax)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env (S := atomicSig ℓ Pt) [.prod .nat (.prod .nat (.tbl .bool))] =>
        (envHd ρ).1 ≤ u * (maxForwardJumps + 1) ∧
        (envHd ρ).2.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
        (∀ idx, (envHd ρ).2.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody (Γ := [])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps))))
      (fun _ out => ∀ idx, out idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) 0 := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have hLimFit : (u + 1) * (maxForwardJumps + 1) < 2 ^ w := by
    have hmul : (u + 1) * (maxForwardJumps + 1) ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)
    omega
  have hSkipFit : Fits w maxForwardJumps := by
    have h1 : maxForwardJumps + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    show maxForwardJumps < 2 ^ w; omega
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  let I0 := fsaeadHeaderIface ℓ Pt
  let P0 : Env (S := atomicSig ℓ Pt) [.prod .nat (.prod .nat (.tbl .bool))] → Prop := fun ρ =>
    (envHd ρ).1 ≤ u * (maxForwardJumps + 1) ∧
    (envHd ρ).2.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
    (∀ idx, (envHd ρ).2.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))
  have hStep1 : SessOK w (aEnc ℓ Pt) Af Wdf P0
      (liftReE C K Dh encPt encT decT lam I0 hw0 (.fst (.snd (.var .zero))))
      (fun _ iV => iV ≤ (u + 1) * (maxForwardJumps + 1)) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by cases ρ with | cons x _ => exact hp.2.1)
  let P1 : Env (S := atomicSig ℓ Pt) [.nat, .prod .nat (.prod .nat (.tbl .bool))] → Prop := fun ρ =>
    P0 (envTl ρ) ∧ envHd ρ ≤ (u + 1) * (maxForwardJumps + 1)
  let initE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [.nat, .prod .nat (.prod .nat (.tbl .bool))] (.prod .nat (.tbl .bool)) :=
    .pair (.add (.fst (.var (.succ .zero))) (.nat 1)) (.snd (.snd (.var (.succ .zero))))
  have hInit : SessOK w (aEnc ℓ Pt) Af Wdf P1
      (liftReE C K Dh encPt encT decT lam I0 hw0 initE)
      (fun _ (acc : ℕ × (ℕ → Bool)) => ∀ idx, acc.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) 0 :=
    SessOK.liftRe_ret (B := 0) initE (liftQFree_of_noOpsB _ rfl)
      (fun ρ hp _ => by
        cases ρ with | cons iV ρ1 => cases ρ1 with | cons x _ =>
        rcases x with ⟨iB, i0, sk⟩
        have hiB : iB + 1 ≤ (u + 1) * (maxForwardJumps + 1) :=
          calc iB + 1 ≤ u * (maxForwardJumps + 1) + (maxForwardJumps + 1) :=
                Nat.add_le_add hp.1.1 (Nat.le_add_left 1 maxForwardJumps)
            _ = (u + 1) * (maxForwardJumps + 1) := (Nat.succ_mul u _).symm
        exact ⟨⟨trivial, h1w, lt_of_le_of_lt hiB hLimFit⟩, trivial⟩)
      (fun ρ hp _ => by
        cases ρ with | cons _ ρ1 => cases ρ1 with | cons x _ => exact hp.1.2.2)
      (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ)
  let bodyE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [.prod .nat (.tbl .bool), .nat, .prod .nat (.prod .nat (.tbl .bool))] (.prod .nat (.tbl .bool)) :=
    .ite (.lt (.fst (.var .zero)) (.var (.succ .zero)))
      (.pair (.add (.fst (.var .zero)) (.nat 1))
        (.tset (.snd (.var .zero)) (.fst (.var .zero)) (.bool true)))
      (.var .zero)
  have hBody : ∀ k < maxForwardJumps,
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env (S := atomicSig ℓ Pt) [.prod .nat (.tbl .bool), .nat, .prod .nat (.prod .nat (.tbl .bool))] =>
          P1 (envTl ρ) ∧ ∀ idx, (envHd ρ).2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))
        (liftReC C K Dh encPt encT decT lam I0 hw0 (.ret bodyE))
        (fun _ acc => ∀ idx, acc.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) 0 := by
    intro _ _
    exact SessOK.liftRe_ret (B := 0) bodyE (liftQFree_of_noOpsB _ rfl)
      (fun ρ hp _ => by
        cases ρ with | cons stp ρ1 => cases ρ1 with | cons iV _ =>
        rcases stp with ⟨idx, acc⟩
        refine ⟨⟨trivial, trivial⟩, ?_⟩
        change if decide (idx < iV) = true then _ else True
        split_ifs with hlt
        have hlt' : idx < iV := of_decide_eq_true hlt
        have hiV : iV ≤ (u + 1) * (maxForwardJumps + 1) := hp.1.2
        exact ⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_lt_of_le hlt' hiV)) hLimFit⟩,
          ⟨trivial, trivial, trivial⟩⟩)
      (fun ρ hp _ kIdx hj => by
        cases ρ with | cons stp ρ1 => cases ρ1 with | cons iV _ =>
        rcases stp with ⟨idx, acc⟩
        change (if decide (idx < iV) then (idx + 1, fun x => if x = idx then true else acc x)
          else (idx, acc)).2 kIdx = true at hj
        split_ifs at hj with hlt
        · dsimp only at hj
          split_ifs at hj with hjeq
          · rw [hjeq]
            exact le_of_lt (lt_of_lt_of_le (of_decide_eq_true hlt) hp.1.2)
          · exact hp.2 kIdx hj
        · exact hp.2 kIdx hj)
      (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ)
  have hIter := SessOK.liftRe_iter_any (n := maxForwardJumps) initE
    (fun _ _ (acc : ℕ × (ℕ → Bool)) => ∀ idx, acc.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))
    hSkipFit hInit hBody
  have hOut : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env (S := atomicSig ℓ Pt) [.prod .nat (.tbl .bool), .nat, .prod .nat (.prod .nat (.tbl .bool))] =>
        P1 (envTl ρ) ∧ ∀ idx, (envHd ρ).2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))
      (liftReE C K Dh encPt encT decT lam I0 hw0 (.snd (.var .zero)))
      (fun _ out => ∀ idx, out idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by cases ρ with | cons acc _ => exact hp.2)
  have hTail : SessOK w (aEnc ℓ Pt) Af Wdf P1
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (.bind (.iter maxForwardJumps initE (.ret bodyE)) (.ret (.snd (.var .zero)))))
      (fun _ (out : (Ty.tbl (S := atomicSig ℓ Pt) .bool).denote) =>
        ∀ idx, out idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) 0 :=
    (SessOK.liftRe_bind
      (Qb := fun _ (out : (Ty.tbl (S := atomicSig ℓ Pt) .bool).denote) =>
        ∀ idx, out idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))
      hIter hOut).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hEq :
      liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody (Γ := [])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps)) =
      .bind (.ret (.fst (.snd (.var .zero))))
        (.bind (.iter maxForwardJumps initE (.ret bodyE)) (.ret (.snd (.var .zero)))) := rfl
  rw [hEq]
  exact (SessOK.liftRe_bind
    (Qb := fun _ (out : (Ty.tbl (S := atomicSig ℓ Pt) .bool).denote) =>
      ∀ idx, out idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))
    hStep1 hTail).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-! #### 2. `prgGenOp`, Base Sampler Helpers, `KcSlotInv`, `genStepKcBody`, & `genUpToBody` -/

abbrev HybSrcTy (ℓ : ℕ) (Pt : Type) : Type :=
  Ty (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)

abbrev HybSrcOps (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps
      (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
      (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs))
      (fun pw => (lChainPRG C.F pw.1).gen pw.2) 1)
    (CryptoGames.OTCCA.Costed.otccaOps
      (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
      (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg) (.base .ct)
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) 1 .unit (fun _ => ()))

theorem SessOK.liftRe_ret_noOps {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (hno : noOpsB e = true)
    (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hQ : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) Q 0 :=
  SessOK.liftRe_ret (B := 0) e (liftQFree_of_noOpsB e hno) hfit hQ
    (fun ρ _ _ => exprWork_zero_of_noOpsB e hno ρ)

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
private theorem multiMacroBundle_samp_noMLoops (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ s, noMLoopsB ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) = true
  | .inl () => rfl
  | .inr .bool => rfl
  | .inr (.index _) => rfl
  | .inr (.base true) => rfl
  | .inr (.base false) => rfl

omit [BitCodec Pt] [Zero Pt] [SampleableType Pt] in
private theorem multiMacroBundle_query_noMLoops (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ q, noMLoopsB ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro q) = true
  | .enc => rfl
  | .dec => rfl

theorem multiMacroBundle_noMLoops
    {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (c : Comp (HybSrcOps ℓ Pt C encT idOf) _ Γ t)
    (hc : noMLoopsB c = true) :
    noMLoopsB (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c)) = true := by
  rw [noMLoopsB_liftFsSlotComp,
    noMLoopsB_compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
      (multiMacroBundle_samp_noMLoops C encT idOf)
      (multiMacroBundle_query_noMLoops C encT idOf)]
  exact hc

omit [BitCodec Pt] [SampleableType Pt] in
theorem noOpsB_liftFsExpr_compilePureExpr {S₁ : Sig} {O₁ : Ops S₁}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (he : noOpsB e = true) :
    noOpsB (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M e)) = true := by
  rw [noOpsB_liftFsExpr]
  exact noOpsB_compilePureExpr M e he

omit [BitCodec Pt] [SampleableType Pt] in
theorem pureBoundE_liftFsExpr_compilePureExpr {S₁ : Sig} {O₁ : Ops S₁}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) {m : ℕ} (he : pureBoundE e = some m) :
    pureBoundE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M e)) = some m := by
  rw [pureBoundE_liftFsExpr]
  exact pureBoundE_compilePureExpr M e he

abbrev HybKcAtomTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .nat (.tbl (.opt BV256))

abbrev HybSlotAtomTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum .unit (.sum BV256 (.prod .nat (.prod BV256 BV256)))

@[expose] def KcSlotInv (K lim : ℕ)
    (ks : ((HybKcAtomTy ℓ Pt).prod (HybSlotAtomTy ℓ Pt)).denote) : Prop :=
  ks.1.1 ≤ lim ∧
  (∀ i mk, ks.1.2 i = some mk → Sat (aEnc ℓ Pt) BV256 (K + 2, K) mk) ∧
  (match ks.2 with
    | .inl _ => True
    | .inr (.inl w0) => Sat (aEnc ℓ Pt) BV256 (K + 2, K) w0
    | .inr (.inr (pos, w', mk)) =>
      pos ≤ lim ∧
      Sat (aEnc ℓ Pt) BV256 (K + 2, K) w' ∧
      Sat (aEnc ℓ Pt) BV256 (K + 2, K) mk)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem kcSlotInv_of_hybSessInv {K u lim maxNat : ℕ} (hlim : u * (maxForwardJumps + 1) ≤ lim)
    {s : (hybSessStTy ℓ Pt).denote} (hs : HybSessInv K u maxNat s) :
    KcSlotInv (ℓ := ℓ) (Pt := Pt) K lim (s.1.2.2.1, s.2) := by
  rcases s with ⟨hs1, _ | w0 | ⟨pos, w', mk⟩⟩
  · exact ⟨hs.2.2.2.1.trans hlim, hs.2.2.2.2.2.2.2.2.2.1, trivial⟩
  · exact ⟨hs.2.2.2.1.trans hlim, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨hs.2.2.2.1.trans hlim, hs.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.1.trans hlim, hs.2.2.2.2.2.2.2.2.2.2.2.2⟩

@[expose] def prgGenOpBudget (capK : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  aWorkL (Γ := [.prod .nat BV256]) w
    (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW)
    (.cons (maxWNat w, (capK + 2, capK)) .nil)
    (liftFsExpr (chainGenExpr ℓ Pt C encT (.snd (.var .zero))))

omit [BitCodec Pt] [SampleableType Pt] in
private theorem prgGenOp_aOk {capK uMax qR j : ℕ}
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) :
    (aExprL w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) capK (maxWNat w) opW)
      (.cons (maxWNat w, (capK + 2, capK)) .nil)
      (liftFsExpr (chainGenExpr ℓ Pt C encT (Γ := [.prod .nat BV256]) (.snd (.var .zero))))).2 := by
  have hLit : ∀ (bs : Bytes), bs.length = 1 →
      LiftReExprSOK.opObl w (RouterHooks (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (lam := lam) capK (maxWNat w) opW) (.inl (.inl (.bytesLit 1 bs))) () := fun bs hbs =>
    ⟨by rcases hBK with ⟨_, _, h3, _, _⟩
        change 9 * bs.length + 1 < 2 ^ w; omega,
     hBK.fits_opIo (by
       change (1 + (((1 : ℕ+).val * (0 + ((1 : ℕ+).val + bs.length)) + 31) / 32 + 1)) + 1 ≤ _
       simp only [PNat.val_ofNat, hbs, Nat.zero_add]; omega)⟩
  exact ⟨trivial,
    ⟨⟨⟨trivial, ⟨trivial, hLit _ rfl⟩⟩, trivial⟩,
     ⟨⟨trivial, ⟨trivial, hLit _ rfl⟩⟩, trivial⟩⟩⟩

theorem prgGenOp_sessOK_le {capK uMax qR j : ℕ}
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf) :
    ∃ Bprg : ℕ, ShieldLe Bprg (prgGenOpBudget (w := w) capK opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod .nat BV256] =>
          Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2)
        (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (liftFsExpr (hybOpMacro (Pt := Pt) C ℓ encT idOf (.inl ()))))
        (fun _ p => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) p.1 ∧
          Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) p.2)
        Bprg := by
  obtain ⟨Bprg, hB_le, h0⟩ := SessOK.opaqueB_le
    (liftReE_sound (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf)
      (RouterHooks capK (maxWNat w) opW) hHK
      (liftFsExpr (chainGenExpr ℓ Pt C encT (Γ := [.prod .nat BV256]) (.snd (.var .zero))))
      (.cons (maxWNat w, (capK + 2, capK)) .nil)
      (prgGenOp_aOk hBK opW))
  refine ⟨Bprg, ⟨hB_le⟩, ?_⟩
  exact LiftReTabledSOK.SessOK.conseqF h0
    (fun ρ hp hρ => by
      cases ρ with | cons x r => cases r with | nil =>
      exact ⟨⟨le_maxWNat_of_fits hρ.1.1, hp⟩, trivial⟩)
    (fun _ y _ _ hy => hy) le_rfl

private theorem hybSampBv256_false_real_sessOK
    {Γ : List (HybSrcTy ℓ Pt)}
    {capK Bbool Bs128 Bs256 : ℕ} (hKlo : 9 * ℓ + 4096 ≤ capK)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop) :
    SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (Comp.sample (Γ := Γ) (Sum.inr (.base false)) .unit))))
      (fun _ y => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) y) Bs256 := by
  change SessOK w (aEnc ℓ Pt) Af Wdf P
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (.bind (.ret .unit)
        (Comp.sample (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (UniformSamplerTag.base .bv256) .unit)))
    (fun _ y => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) y) Bs256
  exact (SessOK.liftRe_bind
    (Qb := fun _ y => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) y)
    (SessOK.liftRe_ret_pure (Q := fun _ _ => True) _ rfl (Nat.two_pow_pos w) (fun _ _ _ => trivial))
    (SessOK.liftRe_sample_bv256 (Be := 0) (Bs := Bs256) .unit rfl
      (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hS.w256⟩)
      (fun _ _ _ y hy => ⟨hS.fit256 y hy, sat_bv256 (by omega) y⟩))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem hybSampBv256_true_real_sessOK
    {Γ : List (HybSrcTy ℓ Pt)}
    {capK Bbool Bs128 Bs256 : ℕ} (hKlo : 9 * ℓ + 4096 ≤ capK)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop) :
    SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (Comp.sample (Γ := Γ) (Sum.inr (.base true)) .unit))))
      (fun _ y => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) y) Bs256 := by
  change SessOK w (aEnc ℓ Pt) Af Wdf P
    (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
      (.bind (.ret .unit)
        (Comp.sample (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (UniformSamplerTag.base .bv256) .unit)))
    (fun _ y => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) y) Bs256
  exact (SessOK.liftRe_bind
    (Qb := fun _ y => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) y)
    (SessOK.liftRe_ret_pure (Q := fun _ _ => True) _ rfl (Nat.two_pow_pos w) (fun _ _ _ => trivial))
    (SessOK.liftRe_sample_bv256 (Be := 0) (Bs := Bs256) .unit rfl
      (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hS.w256⟩)
      (fun _ _ _ y hy => ⟨hS.fit256 y hy, sat_bv256 (by omega) y⟩))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def genStepKcBudget (capK Bs256 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  Bs256 + prgGenOpBudget (w := w) capK opW

@[expose] def genUpToBudget (capK Bs256 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  (maxForwardJumps + 1) * genStepKcBudget (w := w) capK Bs256 opW

theorem env_cons_eta {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ = .cons (envHd ρ) (envTl ρ) := by
  cases ρ with | cons _ _ => rfl

private theorem genStepKcBody_real_sessOK_le {capK lim uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hlimFit : Fits w lim)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bstep : ℕ, ShieldLe Bstep (genStepKcBudget (w := w) capK Bs256 opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
            .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] =>
          (envHd ρ).1.1 < lim ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (envHd ρ))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
            (CryptoGames.FSAEAD.Thm5.Costed.genStepKcBody
              (Γ := [.prod .nat CryptoGames.FSAEAD.Thm5.Costed.stTy])
              (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1))))
        (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') Bstep := by
  have hKlo := hBK.2.1
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  obtain ⟨Bprg, hBprg_le, hPrg⟩ := prgGenOp_sessOK_le (idOf := idOf) hBK opW hHK
  let I0 := fsaeadHeaderIface ℓ Pt
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  let Src0 : List (HybSrcTy ℓ Pt) := [.prod CryptoGames.FSAEAD.Thm5.Costed.kcTy CryptoGames.FSAEAD.Thm5.Costed.slotTy,
    .prod .nat .nat, .prod .nat CryptoGames.FSAEAD.Thm5.Costed.stTy]
  let OutSrc : HybSrcTy ℓ Pt := .prod CryptoGames.FSAEAD.Thm5.Costed.kcTy CryptoGames.FSAEAD.Thm5.Costed.slotTy
  let RestSrc : HybSrcTy ℓ Pt := .sum (CryptoGames.FSAEAD.Costed.bt .ss)
    (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs)))
  let P0 : Env [Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
      .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop := fun ρ =>
    (envHd ρ).1.1 < lim ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (envHd ρ)
  have hAppendInv : ∀ (kc : (HybKcAtomTy ℓ Pt).denote) (mk : BitVec 256),
      kc.1 < lim →
      (∀ i m, kc.2 i = some m → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) m) →
      Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk →
      (kc.1 + 1 ≤ lim ∧ ∀ i m, (if i = kc.1 then some mk else kc.2 i) = some m →
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) m) := by
    intro kc mk hlt htbl hmk
    refine ⟨Nat.succ_le_of_lt hlt, fun i m hi => ?_⟩
    split_ifs at hi with heq
    · cases hi; exact hmk
    · exact htbl i m hi
  -- Left arm: .unknown u0 (`u0 : .unit`)
  let PUnk : Env [.unit, Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
      .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop := fun ρ =>
    P0 (envTl ρ) ∧ (envHd (envTl ρ)).2 = .inl (envHd ρ)
  have hUnkT : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => PUnk ρ ∧ True)
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.bind (Γ := .unit :: Src0) (u := OutSrc)
            (Comp.sample (Sum.inr (.base false)) .unit)
            (.ret (.pair (CryptoGames.FSAEAD.Thm5.Costed.appendKcE
                (Γ := CryptoGames.FSAEAD.Costed.bt .rs :: .unit :: Src0)
                (.fst (.var (.succ (.succ .zero)))) (.var .zero))
              (.inl .unit)))))))
      (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') Bs256 := by
    have hRet : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [BV256, .unit, Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
            .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] =>
          (PUnk (envTl ρ) ∧ True) ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I0 hw0
          (liftFsCoinComp (compilePureComp M
            (Comp.ret (Γ := CryptoGames.FSAEAD.Costed.bt .rs :: .unit :: Src0) (t := OutSrc)
              (.pair (CryptoGames.FSAEAD.Thm5.Costed.appendKcE
                  (Γ := CryptoGames.FSAEAD.Costed.bt .rs :: .unit :: Src0)
                  (.fst (.var (.succ (.succ .zero)))) (.var .zero))
                (.inl .unit))))))
        (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') 0 := by
      apply SessOK.liftRe_ret_noOps
      · rfl
      · intro ρ hp _
        rw [env_cons_eta ρ, env_cons_eta (envTl ρ), env_cons_eta (envTl (envTl ρ))]
        exact ⟨⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.succ_le_of_lt hp.1.1.1.1) hlimFit⟩,
          ⟨trivial, trivial, trivial⟩⟩, trivial⟩
      · intro ρ hp _
        let K0 := envHd ρ
        let ks := envHd (envTl (envTl ρ))
        rw [env_cons_eta ρ, env_cons_eta (envTl ρ), env_cons_eta (envTl (envTl ρ))]
        obtain ⟨h1, h2⟩ := hAppendInv ks.1 K0 hp.1.1.1.1 hp.1.1.1.2.2.1 hp.2
        exact ⟨h1, h2, trivial⟩
    exact (SessOK.liftRe_bind
      (Qb := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
      (hybSampBv256_false_real_sessOK (Γ := .unit :: Src0) hKlo hS (fun ρ => PUnk ρ ∧ True)) hRet).conseq (B' := Bs256)
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bs256).le
  have hUnkF : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => PUnk ρ ∧ True)
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.bind (Γ := .unit :: Src0) (u := OutSrc)
            (Comp.sample (Sum.inr (.base true)) .unit)
            (.ret (.letE (CryptoGames.FSAEAD.Thm5.Costed.prgGenE ae G 1 1
                (.pair (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero)))
              (.pair (CryptoGames.FSAEAD.Thm5.Costed.appendKcE
                  (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)))
                (.inr (.inl (.fst (.var .zero)))))))))))
      (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') (Bs256 + Bprg) := by
    let prgArgUnk := liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M
      (Expr.pair (Γ := CryptoGames.FSAEAD.Costed.bt .ss :: .unit :: Src0)
        (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero)))
    have hPrgCall : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env (mapPureCtx M.baseTy (CryptoGames.FSAEAD.Costed.bt .ss :: .unit :: Src0)) =>
          (PUnk (envTl ρ) ∧ True) ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ))
        (liftReE C K Dh encPt encT decT lam I0 hw0
          (liftFsExpr (compilePureExpr M
            (CryptoGames.FSAEAD.Thm5.Costed.prgGenE
              (Γ := CryptoGames.FSAEAD.Costed.bt .ss :: .unit :: Src0) ae G 1 1
              (.pair (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero))))))
        (fun _ p => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) p.1 ∧
          Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) p.2) Bprg :=
      SessOK.liftPureOp M
        (Γ := CryptoGames.FSAEAD.Costed.bt .ss :: .unit :: Src0) (.inl ())
        (.pair (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero))
        hPrg
        (SessOK.liftRe_ret_pure prgArgUnk rfl (Nat.two_pow_pos w)
          (fun ρ hp _ => by rw [env_cons_eta ρ]; exact hp.2))
        (fun _ _ y _ _ hy => hy) (Nat.zero_add Bprg).le
    have hLetBody : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env (mapPureCtx M.baseTy
            (.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs) ::
              CryptoGames.FSAEAD.Costed.bt .ss :: .unit :: Src0)) =>
          ((PUnk (envTl (envTl ρ)) ∧ True) ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd (envTl ρ))) ∧
          (Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
           Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2))
        (liftReE C K Dh encPt encT decT lam I0 hw0
          (liftFsExpr (compilePureExpr M
            (Expr.pair (Γ := .prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs) ::
                CryptoGames.FSAEAD.Costed.bt .ss :: .unit :: Src0)
              (u := (CryptoGames.FSAEAD.Thm5.Costed.slotTy : HybSrcTy ℓ Pt))
              (CryptoGames.FSAEAD.Thm5.Costed.appendKcE
                (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)))
              (.inr (.inl (.fst (.var .zero))))))))
        (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') 0 := by
      apply SessOK.liftRe_ret_noOps
      · rfl
      · intro ρ hp _
        rw [env_cons_eta ρ, env_cons_eta (envTl ρ), env_cons_eta (envTl (envTl ρ)),
          env_cons_eta (envTl (envTl (envTl ρ)))]
        exact ⟨⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.succ_le_of_lt hp.1.1.1.1.1) hlimFit⟩,
          ⟨trivial, trivial, trivial⟩⟩, trivial⟩
      · intro ρ hp _
        let wk := envHd ρ
        let ks := envHd (envTl (envTl (envTl ρ)))
        rw [env_cons_eta ρ, env_cons_eta (envTl ρ), env_cons_eta (envTl (envTl ρ)),
          env_cons_eta (envTl (envTl (envTl ρ)))]
        obtain ⟨h1, h2⟩ := hAppendInv ks.1 wk.2 hp.1.1.1.1.1 hp.1.1.1.1.2.2.1 hp.2.2
        exact ⟨h1, h2, hp.2.1⟩
    have hRet := (SessOK.liftReE_letE (Q := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
      _ _ hPrgCall hLetBody).conseq (B' := Bprg)
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bprg).le
    exact (SessOK.liftRe_bind
      (Qb := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
      (hybSampBv256_true_real_sessOK (Γ := .unit :: Src0) hKlo hS (fun ρ => PUnk ρ ∧ True)) hRet).conseq (B' := Bs256 + Bprg)
      (fun _ h => h) (fun _ _ _ h => h) le_rfl
  let condUnkE := liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M
    (Expr.lt (Γ := .unit :: Src0) (.fst (.fst (.var (.succ .zero)))) (.snd (.var (.succ (.succ .zero))))))
  have hUnk := (SessOK.liftRe_ite_any condUnkE
    (Qb := fun _ _ => True)
    (SessOK.liftRe_ret_pure condUnkE rfl (Nat.two_pow_pos w) (fun _ _ _ => trivial))
    hUnkT hUnkF).conseq (B' := Bs256 + Bprg) (fun _ h => h) (fun _ _ _ h => h)
    (by rw [Nat.zero_add]; exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, le_rfl⟩)
  -- Right-left arm: .seed w0
  let PRest : Env [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)),
      Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
      .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop := fun ρ =>
    P0 (envTl ρ) ∧ (envHd (envTl ρ)).2 = .inr (envHd ρ)
  let PSeed : Env [BV256, Ty.sum BV256 (.prod .nat (.prod BV256 BV256)),
      Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
      .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop := fun ρ =>
    PRest (envTl ρ) ∧ envHd (envTl ρ) = .inl (envHd ρ)
  have hSeed : SessOK w (aEnc ℓ Pt) Af Wdf PSeed
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.ret (Γ := CryptoGames.FSAEAD.Costed.bt .ss :: RestSrc :: Src0) (t := OutSrc)
            (.letE (CryptoGames.FSAEAD.Thm5.Costed.prgGenE ae G 1 1
                (.pair (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero)))
              (.pair (CryptoGames.FSAEAD.Thm5.Costed.appendKcE
                  (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)))
                (.inr (.inl (.fst (.var .zero))))))))))
      (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') (Bs256 + Bprg) := by
    let prgArgSeed := liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M
      (Expr.pair (Γ := CryptoGames.FSAEAD.Costed.bt .ss :: RestSrc :: Src0)
        (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero)))
    have hPrgCall : SessOK w (aEnc ℓ Pt) Af Wdf PSeed
        (liftReE C K Dh encPt encT decT lam I0 hw0
          (liftFsExpr (compilePureExpr M
            (CryptoGames.FSAEAD.Thm5.Costed.prgGenE
              (Γ := CryptoGames.FSAEAD.Costed.bt .ss :: RestSrc :: Src0) ae G 1 1
              (.pair (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero))))))
        (fun _ p => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) p.1 ∧
          Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) p.2) Bprg :=
      SessOK.liftPureOp M
        (Γ := CryptoGames.FSAEAD.Costed.bt .ss :: RestSrc :: Src0) (.inl ())
        (.pair (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero))
        hPrg
        (SessOK.liftRe_ret_pure prgArgSeed rfl (Nat.two_pow_pos w)
          (fun ρ hp _ => by
            let w0 := envHd ρ
            let ks := envHd (envTl (envTl ρ))
            have hslot : ks.2 = .inr (.inl w0) := hp.1.2.trans (congrArg Sum.inr hp.2)
            have hks : KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks := hp.1.1.2
            have hks2 := hks.2.2
            rw [hslot] at hks2
            rw [env_cons_eta ρ]
            exact hks2))
        (fun _ _ y _ _ hy => hy) (Nat.zero_add Bprg).le
    have hLetBody : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env (mapPureCtx M.baseTy
            (.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs) ::
              CryptoGames.FSAEAD.Costed.bt .ss :: RestSrc :: Src0)) =>
          PSeed (envTl ρ) ∧
          (Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
           Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2))
        (liftReE C K Dh encPt encT decT lam I0 hw0
          (liftFsExpr (compilePureExpr M
            (Expr.pair (Γ := .prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs) ::
                CryptoGames.FSAEAD.Costed.bt .ss :: RestSrc :: Src0)
              (u := (CryptoGames.FSAEAD.Thm5.Costed.slotTy : HybSrcTy ℓ Pt))
              (CryptoGames.FSAEAD.Thm5.Costed.appendKcE
                (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)))
              (.inr (.inl (.fst (.var .zero))))))))
        (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') 0 := by
      apply SessOK.liftRe_ret_noOps
      · rfl
      · intro ρ hp _
        rw [env_cons_eta ρ, env_cons_eta (envTl ρ), env_cons_eta (envTl (envTl ρ)),
          env_cons_eta (envTl (envTl (envTl ρ)))]
        exact ⟨⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.succ_le_of_lt hp.1.1.1.1) hlimFit⟩,
          ⟨trivial, trivial, trivial⟩⟩, trivial⟩
      · intro ρ hp _
        let wk := envHd ρ
        let ks := envHd (envTl (envTl (envTl ρ)))
        rw [env_cons_eta ρ, env_cons_eta (envTl ρ), env_cons_eta (envTl (envTl ρ)),
          env_cons_eta (envTl (envTl (envTl ρ)))]
        obtain ⟨h1, h2⟩ := hAppendInv ks.1 wk.2 hp.1.1.1.1 hp.1.1.1.2.2.1 hp.2.2
        exact ⟨h1, h2, hp.2.1⟩
    exact (SessOK.liftReE_letE (Q := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
      _ _ hPrgCall hLetBody).conseq (B' := Bs256 + Bprg)
      (fun _ h => h) (fun _ _ _ h => h) ((Nat.add_zero Bprg).le.trans (Nat.le_add_left Bprg Bs256))
  -- Right-right arm: .mat pm
  let MatElemSrc : HybSrcTy ℓ Pt := .prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs))
  let PMat : Env [Ty.prod .nat (.prod BV256 BV256),
      Ty.sum BV256 (.prod .nat (.prod BV256 BV256)),
      Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
      .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop :=
    fun ρ => PRest (envTl ρ) ∧ envHd (envTl ρ) = .inr (envHd ρ)
  have hMatT : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => PMat ρ ∧ True)
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.bind (Γ := MatElemSrc :: RestSrc :: Src0) (u := OutSrc)
            (Comp.sample (Sum.inr (.base false)) .unit)
            (.ret (.pair (CryptoGames.FSAEAD.Thm5.Costed.appendKcE
                (Γ := CryptoGames.FSAEAD.Costed.bt .rs :: MatElemSrc :: RestSrc :: Src0)
                (.fst (.var (.succ (.succ (.succ .zero))))) (.var .zero))
              (.inr (.inr (.var (.succ .zero))))))))))
      (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') Bs256 := by
    have hRet : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [BV256, Ty.prod .nat (.prod BV256 BV256),
            Ty.sum BV256 (.prod .nat (.prod BV256 BV256)),
            Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
            .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] =>
          (PMat (envTl ρ) ∧ True) ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I0 hw0
          (liftFsCoinComp (compilePureComp M
            (Comp.ret (Γ := CryptoGames.FSAEAD.Costed.bt .rs :: MatElemSrc :: RestSrc :: Src0) (t := OutSrc)
              (.pair (CryptoGames.FSAEAD.Thm5.Costed.appendKcE
                  (Γ := CryptoGames.FSAEAD.Costed.bt .rs :: MatElemSrc :: RestSrc :: Src0)
                  (.fst (.var (.succ (.succ (.succ .zero))))) (.var .zero))
                (.inr (.inr (.var (.succ .zero)))))))))
        (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') 0 := by
      apply SessOK.liftRe_ret_noOps
      · rfl
      · intro ρ hp _
        rw [env_cons_eta ρ, env_cons_eta (envTl ρ), env_cons_eta (envTl (envTl ρ)),
          env_cons_eta (envTl (envTl (envTl ρ)))]
        exact ⟨⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.succ_le_of_lt hp.1.1.1.1.1) hlimFit⟩,
          ⟨trivial, trivial, trivial⟩⟩, trivial⟩
      · intro ρ hp _
        let K0 := envHd ρ
        let pm := envHd (envTl ρ)
        let ks := envHd (envTl (envTl (envTl ρ)))
        obtain ⟨h1, h2⟩ := hAppendInv ks.1 K0 hp.1.1.1.1.1 hp.1.1.1.1.2.2.1 hp.2
        have hslot : ks.2 = .inr (.inr pm) := hp.1.1.1.2.trans (congrArg Sum.inr hp.1.1.2)
        have hks : KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks := hp.1.1.1.1.2
        have hks2 := hks.2.2
        rw [hslot] at hks2
        rw [env_cons_eta ρ, env_cons_eta (envTl ρ), env_cons_eta (envTl (envTl ρ)),
          env_cons_eta (envTl (envTl (envTl ρ)))]
        exact ⟨h1, h2, hks2⟩
    exact (SessOK.liftRe_bind
      (Qb := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
      (hybSampBv256_false_real_sessOK (Γ := MatElemSrc :: RestSrc :: Src0) hKlo hS (fun ρ => PMat ρ ∧ True)) hRet).conseq (B' := Bs256)
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bs256).le
  have hMatF : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => PMat ρ ∧ True)
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.ret (Γ := MatElemSrc :: RestSrc :: Src0) (t := OutSrc)
            (.pair (CryptoGames.FSAEAD.Thm5.Costed.appendKcE
                (.fst (.var (.succ (.succ .zero)))) (.snd (.snd (.var .zero))))
              (.inr (.inl (.fst (.snd (.var .zero))))))))))
      (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') 0 := by
    apply SessOK.liftRe_ret_noOps
    · rfl
    · intro ρ hp _
      rw [env_cons_eta ρ, env_cons_eta (envTl ρ), env_cons_eta (envTl (envTl ρ))]
      exact ⟨⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.succ_le_of_lt hp.1.1.1.1) hlimFit⟩,
        ⟨trivial, trivial, trivial⟩⟩, trivial⟩
    · intro ρ hp _
      let pm := envHd ρ
      let ks := envHd (envTl (envTl ρ))
      have hslot : ks.2 = .inr (.inr pm) := hp.1.1.2.trans (congrArg Sum.inr hp.1.2)
      have hks : KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks := hp.1.1.1.2
      have hks2 := hks.2.2
      rw [hslot] at hks2
      obtain ⟨h1, h2⟩ := hAppendInv ks.1 pm.2.2 hp.1.1.1.1 hp.1.1.1.2.2.1 hks2.2.2
      rw [env_cons_eta ρ, env_cons_eta (envTl ρ), env_cons_eta (envTl (envTl ρ))]
      exact ⟨h1, h2, hks2.2.1⟩
  let condMatE := liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M
    (Expr.lt (Γ := MatElemSrc :: RestSrc :: Src0)
      (.fst (.fst (.var (.succ (.succ .zero))))) (.fst (.var .zero))))
  have hMat := (SessOK.liftRe_ite_any condMatE
    (Qb := fun _ _ => True)
    (SessOK.liftRe_ret_pure condMatE rfl (Nat.two_pow_pos w) (fun _ _ _ => trivial))
    hMatT hMatF).conseq (B' := Bs256 + Bprg) (fun _ h => h) (fun _ _ _ h => h)
    (by rw [Nat.zero_add]; exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.zero_le _⟩)
  let restScrutE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)),
       Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
       .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)]
      (Ty.sum BV256 (.prod .nat (.prod BV256 BV256))) := .var .zero
  have hRest := (SessOK.liftRe_caseSum_any restScrutE
    (Qe := fun ρ s1 => envHd ρ = s1)
    (Q := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
    (SessOK.liftRe_ret_pure restScrutE rfl (Nat.two_pow_pos w)
      (fun ρ _ _ => by rw [env_cons_eta ρ]; rfl))
    hSeed hMat).conseq (B' := Bs256 + Bprg) (fun _ h => h) (fun _ _ _ h => h)
    (by rw [Nat.zero_add]; exact Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)
  refine ⟨Bs256 + Bprg, ⟨Nat.add_le_add le_rfl hBprg_le.out⟩, ?_⟩
  let topScrutE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
       .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)]
      (HybSlotAtomTy ℓ Pt) := .snd (.var .zero)
  exact (SessOK.liftRe_caseSum_any topScrutE
    (Qe := fun (ρ : Env [Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
        .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)]) sl => (envHd ρ).2 = sl)
    (Q := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
    (SessOK.liftRe_ret_pure topScrutE rfl (Nat.two_pow_pos w)
      (fun ρ _ _ => by rw [env_cons_eta ρ]; rfl))
    hUnk hRest).conseq (B' := Bs256 + Bprg) (fun _ h => h) (fun _ _ _ h => h)
    (by rw [Nat.zero_add]; exact Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)

/-! #### 3. `genStepKcBody` (`slot`), `genUpToBody` (`real` & `slot`), and `corruptSender` Subroutines -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hybSessInv_of_withKc {K u u' maxNat : ℕ} (hu : u ≤ u')
    {s : (hybSessStTy ℓ Pt).denote} {kc' : (HybKcAtomTy ℓ Pt).denote}
    {slot' : (HybSlotAtomTy ℓ Pt).denote}
    (hs : HybSessInv K u maxNat s)
    (hks : KcSlotInv (ℓ := ℓ) (Pt := Pt) K (u' * (maxForwardJumps + 1)) (kc', slot')) :
    HybSessInv K u' maxNat ((s.1.1, (s.1.2.1, (kc', s.1.2.2.2))), slot') := by
  have hlim : u * (maxForwardJumps + 1) ≤ u' * (maxForwardJumps + 1) :=
    Nat.mul_le_mul_right _ hu
  rcases hs with ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, _, h11, _⟩
  refine ⟨h1.trans hu, fun c hc => (h2 c hc).trans hu, h3.trans hlim, hks.1,
    fun idx hsk => (h5 idx hsk).trans hlim, h6.trans hu, h7.trans hu,
    fun r hr => ?_, fun c hc => (h9 c hc).trans hu, hks.2.1, h11, hks.2.2⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := h8 r hr
  exact ⟨r1.trans hu, r2.trans hu, r3, r4, r5⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem HybSessInv.mono {K u u' maxNat : ℕ} (hu : u ≤ u')
    {s : (hybSessStTy ℓ Pt).denote} (hs : HybSessInv K u maxNat s) :
    HybSessInv K u' maxNat s :=
  hybSessInv_of_withKc hu hs
    (kcSlotInv_of_hybSessInv (Nat.mul_le_mul_right _ hu) hs)

theorem genUpToBody_real_sessOK_le {capK lim uMax jPos qR j Bbool Bs128 Bs256 : ℕ}
    (hlimFit : Fits w lim) (hjPos : Fits w jPos)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bgen : ℕ, ShieldLe Bgen (genUpToBudget (w := w) capK Bs256 opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod .nat (hybSessStTy ℓ Pt)] =>
          (envHd ρ).1 ≤ lim ∧
          KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ((envHd ρ).2.1.2.2.1, (envHd ρ).2.2))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
            (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (Γ := [])
              (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
              maxForwardJumps jPos))))
        (fun ρ s' =>
          s'.1.1 = (envHd ρ).2.1.1 ∧
          s'.1.2.1 = (envHd ρ).2.1.2.1 ∧
          s'.1.2.2.2 = (envHd ρ).2.1.2.2.2 ∧
          KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (s'.1.2.2.1, s'.2)) Bgen := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have hIterFit : Fits w (maxForwardJumps + 1) := by
    have h1 : maxForwardJumps + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    show maxForwardJumps + 1 < 2 ^ w; omega
  obtain ⟨Bstep, hBstep_le, hStep0⟩ := genStepKcBody_real_sessOK_le (idOf := idOf)
    hlimFit hBK opW hHK hS
  let I0 := fsaeadHeaderIface ℓ Pt
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  let P0 : Env [.prod .nat (hybSessStTy ℓ Pt)] → Prop := fun ρ =>
    (envHd ρ).1 ≤ lim ∧
    KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ((envHd ρ).2.1.2.2.1, (envHd ρ).2.2)
  have hHead : SessOK w (aEnc ℓ Pt) Af Wdf P0
      (liftReC C K Dh encPt encT decT lam I0 hw0 (.ret (.pair (.fst (.var .zero)) (.nat jPos))))
      (fun _ tj => tj.1 ≤ lim) 0 :=
    SessOK.liftRe_ret (B := 0) _ (liftQFree_of_noOpsB _ rfl)
      (fun _ _ _ => ⟨trivial, hjPos⟩)
      (fun ρ hp _ => by cases ρ with | cons x _ => exact hp.1)
      (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ)
  let P1 : Env [.prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop := fun ρ =>
    P0 (envTl ρ) ∧ (envHd ρ).1 ≤ lim
  let initKsE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [.prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)]
      (.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt)) :=
    .pair (.pair
        (.fst (.fst (.snd (.snd (.fst (.snd (.var (.succ .zero))))))))
        (.snd (.fst (.snd (.snd (.fst (.snd (.var (.succ .zero)))))))))
      (.snd (.snd (.var (.succ .zero))))
  have hInitKs : SessOK w (aEnc ℓ Pt) Af Wdf P1
      (liftReE C K Dh encPt encT decT lam I0 hw0 initKsE)
      (fun _ ks => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by cases ρ with | cons _ ρ1 => cases ρ1 with | cons x _ => exact hp.1.2)
  have hIterBody : ∀ _ < maxForwardJumps + 1,
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
            .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] =>
          P1 (envTl ρ) ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I0 hw0
          (liftFsCoinComp (compilePureComp M
            (Comp.ite (Γ := (.prod CryptoGames.FSAEAD.Thm5.Costed.kcTy CryptoGames.FSAEAD.Thm5.Costed.slotTy ::
                .prod .nat .nat :: [.prod .nat CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt)))
              (.lt (.fst (.fst (.var .zero))) (.fst (.var (.succ .zero))))
              (CryptoGames.FSAEAD.Thm5.Costed.genStepKcBody ae G 1 1)
              (.ret (.var .zero))))))
        (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') Bstep := by
    intro _ _
    exact (SessOK.liftRe_ite_any _
      (Qb := fun (ρ : Env [.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
          .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)]) b => b = true → (envHd ρ).1.1 < lim)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (fun ρ hp _ hb => by
          cases ρ with | cons ks ρ1 => cases ρ1 with | cons tj _ =>
          exact lt_of_lt_of_le (of_decide_eq_true hb) hp.1.2))
      (hStep0.conseq (fun ρ hp => ⟨hp.2 rfl, hp.1.2⟩) (fun _ _ _ h => h) le_rfl)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (fun ρ hp _ => by cases ρ with | cons ks _ => exact hp.1.2))).conseq (B' := Bstep)
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hIter := (SessOK.liftRe_iter_any (n := maxForwardJumps + 1) initKsE
    (fun _ _ ks => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks)
    hIterFit hInitKs hIterBody).conseq
    (B' := (maxForwardJumps + 1) * Bstep) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine ⟨(maxForwardJumps + 1) * Bstep,
    ⟨Nat.mul_le_mul_left _ hBstep_le.out⟩, ?_⟩
  have hRetOut : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
          .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] =>
        P1 (envTl ρ) ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (envHd ρ))
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.ret (Γ := (.prod CryptoGames.FSAEAD.Thm5.Costed.kcTy CryptoGames.FSAEAD.Thm5.Costed.slotTy ::
              .prod .nat .nat :: [.prod .nat CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt)))
            (t := (CryptoGames.FSAEAD.Thm5.Costed.stTy : HybSrcTy ℓ Pt))
            (.pair (CryptoGames.FSAEAD.Thm5.Costed.withKcE
                (.fst (.snd (.var (.succ (.succ .zero))))) (.fst (.var .zero)))
              (.snd (.var .zero)))))))
      (fun ρ (s' : (hybSessStTy ℓ Pt).denote) =>
        s'.1.1 = (envHd (envTl (envTl ρ))).2.1.1 ∧
        s'.1.2.1 = (envHd (envTl (envTl ρ))).2.1.2.1 ∧
        s'.1.2.2.2 = (envHd (envTl (envTl ρ))).2.1.2.2.2 ∧
        KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (s'.1.2.2.1, s'.2)) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by
        cases ρ with | cons ks' ρ1 => cases ρ1 with | cons _ ρ2 => cases ρ2 with | cons x _ =>
        exact ⟨rfl, rfl, rfl, hp.2⟩)
  exact (SessOK.liftRe_bind hHead
    ((SessOK.liftRe_bind hIter hRetOut).conseq (B' := (maxForwardJumps + 1) * Bstep)
      (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-! #### 4. Non-`qFree` `liftReE` Helpers & `corruptSender` Subroutines (`real` only) -/

private theorem dropReSamp_eq_local {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {x y : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I)
        (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid
          (SessionPrim.sessPrimSpec ℓ Pt) W)
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I))) Δ t}
    (heq : x = y) (hx : _) :
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC x hx) =
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC y (heq ▸ hx)) := by
  subst heq; rfl

theorem SessOK.liftReE_fst {Δ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Q : Env Δ → a.denote → Prop} {B : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (.prod a b))
    (he : SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 e)
      (fun ρ p => Q ρ p.1) B) :
    SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.fst e)) Q B := by
  let I0 := fsaeadHeaderIface ℓ Pt
  by_cases hqe : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam e
  · have hq : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam (.fst e) := hqe
    rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I0 hw0 (.fst e) hq]
    have he' : SessOK w (aEnc ℓ Pt) Af Wdf P (.ret (liftReX C K Dh encPt encT decT lam e))
        (fun ρ p => Q ρ p.1) B := by
      unfold liftReE at he
      rwa [liftReC_ret_of_qFree C K Dh encPt encT decT lam I0 hw0 e hqe] at he
    exact Computational.Proofs.WordRAM.Session.Fig8LiftSOK.SessOK.ret Af Wdf
      (fun ρ hp hρ => (SessOK.ret_dest he' ρ hp hρ).1)
      (fun ρ hp hρ => (SessOK.ret_dest he' ρ hp hρ).2.2)
      (fun ρ hp hρ => (SessOK.ret_dest he' ρ hp hρ).2.1)
  · have hqf' : Computational.Proofs.ReductionDsl.OpQuery.qFree
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsE
          (Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsE e)).fst = false :=
      Bool.eq_false_iff.mpr hqe
    have h1 :
        Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I0)
          (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0)
          (.ret (liftReX C K Dh encPt encT decT lam (.fst e))) =
        .bind
          (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I0)
            (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
            (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
            (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0)
            (liftReX C K Dh encPt encT decT lam e))
          (.ret (.fst (.var .zero))) := by
      change Computational.Proofs.ReductionDsl.OpQuery.guardQ _ _ _ = _
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.guardQ]
      rw [hqf']; rfl
    have hEq : liftReE C K Dh encPt encT decT lam I0 hw0 (.fst e) =
        .bind (liftReE C K Dh encPt encT decT lam I0 hw0 e) (.ret (.fst (.var .zero))) :=
      (dropReSamp_eq_local I0 hw0 h1 _).trans rfl
    rw [hEq]
    have hFstRet : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ' : Env (.prod a b :: Δ) => P (envTl ρ') ∧ Q (envTl ρ') (envHd ρ').1)
        (.ret (.fst (.var .zero)))
        (fun ρ' y => Q (envTl ρ') y) 0 :=
      Computational.Proofs.WordRAM.Session.Fig8LiftSOK.SessOK.ret Af Wdf (B := 0)
        (fun _ _ _ => trivial)
        (fun ρ' hp _ => by cases ρ' with | cons p _ => exact hp.2)
        (fun _ _ _ => Nat.zero_le _)
    exact (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.SessOK.bind he hFstRet).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem SessOK.liftReE_ite_notQFree {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Qc : Env Δ → Bool → Prop} {Q : Env Δ → t.denote → Prop}
    {Bc Ba Bb : ℕ}
    (c : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ .bool)
    (ea eb : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ t)
    (hqf : Computational.Proofs.WordRAM.Session.LiftReExprSOK.exprFig8QFree (.ite c ea eb) = false)
    (hc : SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 c) Qc Bc)
    (ha : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => P ρ ∧ Qc ρ true)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 ea) Q Ba)
    (hb : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => P ρ ∧ Qc ρ false)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 eb) Q Bb) :
    SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (.ite c ea eb))
      Q (Bc + max Ba Bb) := by
  let I0 := fsaeadHeaderIface ℓ Pt
  have hqf' : Computational.Proofs.ReductionDsl.OpQuery.qFree
      (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.ite c ea eb)) = false := by
    rw [LiftReExprSOK.qFree_liftReX_eq]; exact hqf
  have h1 :
      Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I0)
        (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0)
        (.ret (liftReX C K Dh encPt encT decT lam (.ite c ea eb))) =
      .bind
        (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I0)
          (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0)
          (liftReX C K Dh encPt encT decT lam c))
        (.ite (.var .zero)
          (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I0)
            (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
            (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
            (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0)
            (liftReX C K Dh encPt encT decT lam ea)).wk1
          (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I0)
            (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
            (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
            (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0)
            (liftReX C K Dh encPt encT decT lam eb)).wk1) := by
    change Computational.Proofs.ReductionDsl.OpQuery.guardQ _ _ _ = _
    dsimp only [Computational.Proofs.ReductionDsl.OpQuery.guardQ]
    change (if Computational.Proofs.ReductionDsl.OpQuery.qFree _
        (liftReX C K Dh encPt encT decT lam (.ite c ea eb)) = true then _ else _) = _
    rw [hqf']; rfl
  have hEq : liftReE C K Dh encPt encT decT lam I0 hw0 (.ite c ea eb) =
      .bind (liftReE C K Dh encPt encT decT lam I0 hw0 c)
        (.ite (.var .zero)
          (liftReE C K Dh encPt encT decT lam I0 hw0 ea).wk1
          (liftReE C K Dh encPt encT decT lam I0 hw0 eb).wk1) := by
    refine (dropReSamp_eq_local I0 hw0 h1 _).trans ?_
    dsimp only [Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC,
      Computational.Proofs.WordRAM.Compile.ReSamp.reSampC]
    congr 1; congr 1
    · exact LiftReTabledSOK.liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
    · exact LiftReTabledSOK.liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
  rw [hEq]
  have ha' := (LiftReTabledSOK.SessOK.wk1 ha).conseq
    (P' := fun ρ' : Env (.bool :: Δ) => (P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) ∧
      (Expr.var (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Var.zero).eval ρ' = true)
    (fun ρ' hp => by cases ρ' with | cons b ρ => cases hp.2; exact hp.1)
    (fun _ _ _ hy => hy) (Nat.le_max_left Ba Bb)
  have hb' := (LiftReTabledSOK.SessOK.wk1 hb).conseq
    (P' := fun ρ' : Env (.bool :: Δ) => (P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) ∧
      (Expr.var (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Var.zero).eval ρ' = false)
    (fun ρ' hp => by cases ρ' with | cons b ρ => cases hp.2; exact hp.1)
    (fun _ _ _ hy => hy) (Nat.le_max_right Ba Bb)
  exact (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.SessOK.bind (Qb := Q) hc
    (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.SessOK.ite (b := .var .zero) (Bb := 0) (Bbody := max Ba Bb)
      (fun _ _ _ => ⟨trivial, Nat.zero_le _⟩) ha' hb')).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem revealBody_real_sessOK_le {capK u Bbool Bs128 Bs256 : ℕ}
    (hKlo : 9 * ℓ + 4096 ≤ capK)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [hybSessStTy ℓ Pt] => HybSessInv capK u (maxWNat w) (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.FSAEAD.Thm5.Costed.revealBody (Γ := [])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1))))
      (fun ρ ws =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
        ws.2.1 = (envHd ρ).1 ∧
        HybSessInv capK u (maxWNat w) ws.2) Bs256 := by
  let I0 := fsaeadHeaderIface ℓ Pt
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let OutSrc : HybSrcTy ℓ Pt :=
    Ty.prod (CryptoGames.FSAEAD.Costed.bt .ss) CryptoGames.FSAEAD.Thm5.Costed.stTy
  let RestSrc : HybSrcTy ℓ Pt := Ty.sum (CryptoGames.FSAEAD.Costed.bt .ss)
    (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs)))
  let MatElemSrc : HybSrcTy ℓ Pt :=
    Ty.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs))
  let P0 : Env [hybSessStTy ℓ Pt] → Prop := fun ρ => HybSessInv capK u (maxWNat w) (envHd ρ)
  have hSetSeed : ∀ (s : (hybSessStTy ℓ Pt).denote) (w0 : BitVec 256),
      HybSessInv capK u (maxWNat w) s →
      Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) w0 →
      HybSessInv capK u (maxWNat w) (s.1, .inr (.inl w0)) := by
    rintro s w0 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩ hw
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hw⟩
  have hUnk : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.unit, hybSessStTy ℓ Pt] => P0 (envTl ρ) ∧ (envHd (envTl ρ)).2 = .inl (envHd ρ))
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.bind (Γ := ([.unit, CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt))) (u := OutSrc)
            (Comp.sample (Sum.inr (.base true)) .unit)
            (.ret (.pair (.var .zero) (.pair (.fst (.var (.succ (.succ .zero))))
              (.inr (.inl (.var .zero))))))))))
      (fun ρ ws =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
        ws.2.1 = (envHd (envTl ρ)).1 ∧
        HybSessInv capK u (maxWNat w) ws.2) Bs256 :=
    (SessOK.liftRe_bind
      (Qb := fun (ρ : Env [.unit, hybSessStTy ℓ Pt]) (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
        ws.2.1 = (envHd (envTl ρ)).1 ∧
        HybSessInv capK u (maxWNat w) ws.2)
      (hybSampBv256_true_real_sessOK
        (Γ := [.unit, CryptoGames.FSAEAD.Thm5.Costed.stTy]) hKlo hS _)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (fun ρ hp _ => by
          cases ρ with | cons w0 ρ1 => cases ρ1 with | cons _ ρ2 => cases ρ2 with | cons s _ =>
          exact ⟨hp.2, rfl, hSetSeed s w0 hp.1.1 hp.2⟩))).conseq (B' := Bs256)
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let PRest : Env [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt] → Prop :=
    fun ρ => P0 (envTl ρ) ∧ (envHd (envTl ρ)).2 = .inr (envHd ρ)
  have hSeed : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [BV256, Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt] =>
        PRest (envTl ρ) ∧ envHd (envTl ρ) = .inl (envHd ρ))
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.ret (Γ := [CryptoGames.FSAEAD.Costed.bt .ss, RestSrc, CryptoGames.FSAEAD.Thm5.Costed.stTy])
            (t := OutSrc) (.pair (.var .zero) (.var (.succ (.succ .zero))))))))
      (fun ρ ws =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
        ws.2.1 = (envHd (envTl (envTl ρ))).1 ∧
        HybSessInv capK u (maxWNat w) ws.2) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by
        cases ρ with | cons w0 ρ1 => cases ρ1 with | cons sr ρ2 => cases ρ2 with | cons s _ =>
        have hsl : s.2 = .inr (.inl w0) := hp.1.2.trans (congrArg Sum.inr hp.2)
        have hs0 : HybSessInv capK u (maxWNat w) s := hp.1.1
        rcases hs0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
        have hinv := h12
        rw [hsl] at hinv
        exact ⟨hinv, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩)
  have hMat : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [Ty.prod .nat (.prod BV256 BV256), Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt] =>
        PRest (envTl ρ) ∧ envHd (envTl ρ) = .inr (envHd ρ))
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.bind (Γ := [MatElemSrc, RestSrc, CryptoGames.FSAEAD.Thm5.Costed.stTy]) (u := OutSrc)
            (Comp.sample (Sum.inr (.base true)) .unit)
            (.ret (.pair (.var .zero) (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.inr (.inl (.var .zero))))))))))
      (fun ρ ws =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
        ws.2.1 = (envHd (envTl (envTl ρ))).1 ∧
        HybSessInv capK u (maxWNat w) ws.2) Bs256 :=
    (SessOK.liftRe_bind
      (Qb := fun (ρ : Env [Ty.prod .nat (.prod BV256 BV256),
          Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt])
          (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
        ws.2.1 = (envHd (envTl (envTl ρ))).1 ∧
        HybSessInv capK u (maxWNat w) ws.2)
      (hybSampBv256_true_real_sessOK
        (Γ := [MatElemSrc, RestSrc, CryptoGames.FSAEAD.Thm5.Costed.stTy]) hKlo hS _)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (fun ρ hp _ => by
          cases ρ with | cons w0 ρ1 => cases ρ1 with | cons _ ρ2 =>
          cases ρ2 with | cons _ ρ3 => cases ρ3 with | cons s _ =>
          exact ⟨hp.2, rfl, hSetSeed s w0 hp.1.1.1 hp.2⟩))).conseq (B' := Bs256)
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let restRevE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt]
      (Ty.sum BV256 (.prod .nat (.prod BV256 BV256))) := .var .zero
  have hRest := (SessOK.liftRe_caseSum_any restRevE
    (Qe := fun (ρ : Env [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt]) v =>
      envHd ρ = v)
    (Q := fun (ρ : Env [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt])
        (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
      Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
      ws.2.1 = (envHd (envTl ρ)).1 ∧
      HybSessInv capK u (maxWNat w) ws.2)
    (SessOK.liftRe_ret_pure restRevE rfl (Nat.two_pow_pos w)
      (fun ρ _ _ => by cases ρ with | cons _ _ => rfl))
    hSeed hMat).conseq (B' := Bs256) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let slRevE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [hybSessStTy ℓ Pt] (HybSlotAtomTy ℓ Pt) := .snd (.var .zero)
  exact (SessOK.liftRe_caseSum_any slRevE
    (Qe := fun (ρ : Env [hybSessStTy ℓ Pt]) sl => (envHd ρ).2 = sl)
    (Q := fun (ρ : Env [hybSessStTy ℓ Pt]) (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
      Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
      ws.2.1 = (envHd ρ).1 ∧
      HybSessInv capK u (maxWNat w) ws.2)
    (SessOK.liftRe_ret_pure slRevE rfl (Nat.two_pow_pos w)
      (fun ρ _ _ => by cases ρ with | cons _ _ => rfl))
    hUnk hRest).conseq (B' := Bs256) (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def chainFromBudget (capK qSim : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  qSim * prgGenOpBudget (w := w) capK opW

theorem chainFromBody_real_sessOK_le {capK uMax qR j : ℕ}
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf) :
    ∃ Bch : ℕ, ShieldLe Bch (chainFromBudget (w := w) capK (2 * qR + 4) opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod .nat (.prod BV256 .nat)] =>
          (envHd ρ).1 ≤ uMax ∧
          Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2.1 ∧
          (envHd ρ).2.2 ≤ uMax)
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
            (CryptoGames.FSAEAD.Thm5.Costed.chainFromBody (Γ := [])
              (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (2 * qR + 4)))))
        (fun _ wOut => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) wOut) Bch := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have h2uFit : 2 * uMax < 2 ^ w := by
    have h1 : 2 * uMax + 2 ≤ (uMax + 1) * (maxForwardJumps + 1) := by
      have : 2 ≤ maxForwardJumps + 1 := by decide
      exact Nat.mul_le_mul_left (uMax + 1) this |>.trans' (by omega)
    omega
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  obtain ⟨Bprg, hBprg_le, hPrg⟩ := prgGenOp_sessOK_le (idOf := idOf) hBK opW hHK
  let I0 := fsaeadHeaderIface ℓ Pt
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  let IterCtx : List (HybSrcTy ℓ Pt) := [Ty.prod .nat (CryptoGames.FSAEAD.Costed.bt .ss),
    .prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ss) .nat)]
  let P0 : Env [.prod .nat (.prod BV256 .nat)] → Prop := fun ρ =>
    (envHd ρ).1 ≤ uMax ∧
    Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2.1 ∧
    (envHd ρ).2.2 ≤ uMax
  let initE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [.prod .nat (.prod BV256 .nat)] (.prod .nat BV256) :=
    .pair (.nat 0) (.fst (.snd (.var .zero)))
  have hInit : SessOK w (aEnc ℓ Pt) Af Wdf P0
      (liftReE C K Dh encPt encT decT lam I0 hw0 initE)
      (fun _ stp => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) stp.2) 0 :=
    SessOK.liftRe_ret (B := 0) initE (liftQFree_of_noOpsB _ rfl)
      (fun _ _ _ => ⟨Nat.two_pow_pos w, trivial⟩)
      (fun ρ hp _ => by cases ρ with | cons x _ => exact hp.2.1)
      (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ)
  have hIterBody : ∀ _ < 2 * qR + 4,
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod .nat BV256, .prod .nat (.prod BV256 .nat)] =>
          P0 (envTl ρ) ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2)
        (liftReC C K Dh encPt encT decT lam I0 hw0
          (liftFsCoinComp (compilePureComp M
            (Comp.ret (Γ := IterCtx) (t := .prod .nat (CryptoGames.FSAEAD.Costed.bt .ss))
              (.ite (.lt (.fst (.var .zero)) (.snd (.snd (.var (.succ .zero)))))
                (.pair (.add (.fst (.var .zero)) (.nat 1))
                  (.fst (CryptoGames.FSAEAD.Thm5.Costed.prgGenE ae G 1 1
                    (.pair (.add (.fst (.var (.succ .zero))) (.fst (.var .zero)))
                      (.snd (.var .zero))))))
                (.var .zero))))))
        (fun _ stp' => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) stp'.2) Bprg := by
    intro _ _
    have hPrgCall : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod .nat BV256, .prod .nat (.prod BV256 .nat)] =>
          (P0 (envTl ρ) ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2) ∧
          (envHd ρ).1 < (envHd (envTl ρ)).2.2)
        (liftReE C K Dh encPt encT decT lam I0 hw0
          (liftFsExpr (compilePureExpr M
            (CryptoGames.FSAEAD.Thm5.Costed.prgGenE (Γ := IterCtx) ae G 1 1
              (.pair (.add (.fst (.var (.succ .zero))) (.fst (.var .zero)))
                (.snd (.var .zero)))))))
        (fun _ p => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) p.1) Bprg :=
      SessOK.liftPureOp M (Γ := IterCtx) (.inl ())
        (.pair (.add (.fst (.var (.succ .zero))) (.fst (.var .zero))) (.snd (.var .zero)))
        hPrg
        (SessOK.liftRe_ret (B := 0) _ (liftQFree_of_noOpsB _ rfl)
          (fun ρ hp _ => by
            cases ρ with | cons stp ρ1 => cases ρ1 with | cons cwm _ =>
            let c0 : ℕ := cwm.1
            let m0 : ℕ := cwm.2.2
            let k0 : ℕ := stp.1
            have hc : c0 ≤ uMax := hp.1.1.1
            have hm : m0 ≤ uMax := hp.1.1.2.2
            have hlt : k0 < m0 := hp.2
            exact ⟨⟨trivial, trivial, show c0 + k0 < 2 ^ w by omega⟩, trivial⟩)
          (fun ρ hp _ => by cases ρ with | cons stp _ => exact hp.1.2)
          (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ))
        (fun _ _ y _ _ hy => hy.1) (Nat.zero_add Bprg).le
    have hThenE : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod .nat BV256, .prod .nat (.prod BV256 .nat)] =>
          (P0 (envTl ρ) ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).2) ∧
          (envHd ρ).1 < (envHd (envTl ρ)).2.2)
        (liftReE C K Dh encPt encT decT lam I0 hw0
          (liftFsExpr (compilePureExpr M
            (Expr.pair (Γ := IterCtx) (.add (.fst (.var .zero)) (.nat 1))
              (.fst (CryptoGames.FSAEAD.Thm5.Costed.prgGenE ae G 1 1
                (.pair (.add (.fst (.var (.succ .zero))) (.fst (.var .zero)))
                  (.snd (.var .zero)))))))))
        (fun _ stp' => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) stp'.2) Bprg :=
      (SessOK.liftReE_pair _ _
        (SessOK.liftRe_ret (Q := fun _ _ => True) (B := 0) _ (liftQFree_of_noOpsB _ rfl)
          (fun ρ hp _ => by
            cases ρ with | cons stp ρ1 => cases ρ1 with | cons cwm _ =>
            let m0 : ℕ := cwm.2.2
            let k0 : ℕ := stp.1
            have hm : m0 ≤ uMax := hp.1.1.2.2
            have hlt : k0 < m0 := hp.2
            exact ⟨trivial, h1w, show k0 + 1 < 2 ^ w by omega⟩)
          (fun _ _ _ => trivial)
          (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ))
        (SessOK.liftReE_fst _ hPrgCall)).conseq (B' := Bprg)
        (fun _ h => h) (fun _ _ _ h => h.2) (by omega)
    exact (SessOK.liftReE_ite_notQFree
      (Qc := fun (ρ : Env [.prod .nat BV256, .prod .nat (.prod BV256 .nat)]) b =>
        b = true → (envHd ρ).1 < (envHd (envTl ρ)).2.2)
      _ _ _ rfl
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (fun ρ _ _ hb => by
          cases ρ with | cons stp ρ1 => cases ρ1 with | cons cwm _ =>
          exact of_decide_eq_true hb))
      (hThenE.conseq (fun ρ hp => ⟨hp.1, hp.2 rfl⟩) (fun _ _ _ h => h) le_rfl)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (fun ρ hp _ => by cases ρ with | cons stp _ => exact hp.1.2))).conseq (B' := Bprg)
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hIter := (SessOK.liftRe_iter_any (n := 2 * qR + 4) initE
    (fun _ _ stp => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) stp.2)
    hBK.fits_qSim hInit hIterBody).conseq
    (B' := (2 * qR + 4) * Bprg) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine ⟨(2 * qR + 4) * Bprg, ⟨Nat.mul_le_mul_left _ hBprg_le.out⟩, ?_⟩
  exact (SessOK.liftRe_bind
    (Qb := fun _ wOut => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) wOut)
    hIter
    (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by cases ρ with | cons stp _ => exact hp.2))).conseq (B' := (2 * qR + 4) * Bprg)
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def senderKeyBudget (capK qSim Bs256 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  Bs256 + chainFromBudget (w := w) capK qSim opW

theorem senderKeyBody_real_sessOK_le {capK u uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hu : u ≤ uMax)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bsk : ℕ, ShieldLe Bsk (senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [hybSessStTy ℓ Pt] => HybSessInv capK u (maxWNat w) (envHd ρ))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
            (CryptoGames.FSAEAD.Thm5.Costed.senderKeyBody (Γ := [])
              (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (2 * qR + 4)))))
        (fun ρ ws =>
          Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
          ws.2.1 = (envHd ρ).1 ∧
          HybSessInv capK u (maxWNat w) ws.2) Bsk := by
  have hKlo := hBK.2.1
  obtain ⟨Bch, hBch_le, hChain0⟩ := chainFromBody_real_sessOK_le (idOf := idOf) hBK opW hHK
  have hRev0 := revealBody_real_sessOK_le (K := K) (Dh := Dh) (encPt := encPt) (decT := decT)
    (lam := lam) (hw0 := hw0) (idOf := idOf) (u := u) hKlo hS
  let I0 := fsaeadHeaderIface ℓ Pt
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  let I_hyb := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface
      (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
    (CryptoGames.OTCCA.Costed.idealSamplers
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  let P0 : Env [hybSessStTy ℓ Pt] → Prop := fun ρ => HybSessInv capK u (maxWNat w) (envHd ρ)
  let PC : Env [.nat, hybSessStTy ℓ Pt] → Prop := fun ρ =>
    P0 (envTl ρ) ∧ (envHd (envTl ρ)).1.1.1.2.1 = some (envHd ρ)
  have hRevCall : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.nat, hybSessStTy ℓ Pt] => PC ρ ∧ (envHd (envTl ρ)).1.2.2.2.1 = none)
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (CryptoGames.FSAEAD.Thm5.Costed.callC
            (Γ := ([.nat, CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt)))
            (.var (.succ .zero))
            (CryptoGames.FSAEAD.Thm5.Costed.revealBody (I₀ := I_hyb) ae G 1 1)))))
      (fun ρ ws =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
        ws.2.1 = (envHd (envTl ρ)).1 ∧
        HybSessInv capK u (maxWNat w) ws.2) Bs256 :=
    SessOK.liftCallC_real M
      (Γ := ([.nat, CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt)))
      (.var (.succ .zero))
      (CryptoGames.FSAEAD.Thm5.Costed.revealBody (I₀ := I_hyb) ae G 1 1)
      (CryptoGames.FSAEAD.Thm5.Costed.revealBody (I₀ := I_hyb) (Γ := []) ae G 1 1) rfl
      (Pm := fun s => HybSessInv capK u (maxWNat w) s)
      (Qm := fun s ws =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
        ws.2.1 = s.1 ∧
        HybSessInv capK u (maxWNat w) ws.2)
      hRev0
      (SessOK.liftRe_ret_pure
        (liftFsExpr (compilePureExpr M
          (Expr.var (Γ := ([.nat, CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt))) (.succ .zero))))
        rfl (Nat.two_pow_pos w)
        (Q := fun ρ s => s = envHd (envTl ρ))
        (fun ρ _ _ => by cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ _ => rfl))
      (fun ρ s hp hs => by
        cases ρ with | cons _ ρ1 => cases ρ1 with | cons s0 _ =>
        subst hs; exact hp.1.1)
      (fun ρ s ws _ hs hq => by
        cases ρ with | cons _ ρ1 => cases ρ1 with | cons s0 _ =>
        subst hs; exact hq)
      (Nat.zero_add Bs256).le
  have hSomeW : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [BV256, .nat, hybSessStTy ℓ Pt] =>
        PC (envTl ρ) ∧ (envHd (envTl (envTl ρ))).1.2.2.2.1 = some (envHd ρ))
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.bind
            (Γ := ([CryptoGames.FSAEAD.Costed.bt .ss, .nat, CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt)))
            (u := (Ty.prod (CryptoGames.FSAEAD.Costed.bt .ss) CryptoGames.FSAEAD.Thm5.Costed.stTy : HybSrcTy ℓ Pt))
            (CryptoGames.FSAEAD.Thm5.Costed.chainFromC ae G 1 1 (2 * qR + 4)
              (.var (.succ .zero)) (.var .zero)
              (.sub (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent (.fst (.var (.succ (.succ .zero)))))
                (.var (.succ .zero))))
            (.ret (.pair (.var .zero) (.var (.succ (.succ (.succ .zero))))))))))
      (fun ρ ws =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
        ws.2.1 = (envHd (envTl (envTl ρ))).1 ∧
        HybSessInv capK u (maxWNat w) ws.2) Bch := by
    let chArgE := liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M
      (Expr.pair
        (Γ := ([CryptoGames.FSAEAD.Costed.bt .ss, .nat, CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt)))
        (.var (.succ .zero))
        (.pair (.var .zero)
          (.sub (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent (.fst (.var (.succ (.succ .zero)))))
            (.var (.succ .zero))))))
    have hChCall : SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [BV256, .nat, hybSessStTy ℓ Pt] =>
          PC (envTl ρ) ∧ (envHd (envTl (envTl ρ))).1.2.2.2.1 = some (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I0 hw0
          (liftFsCoinComp (compilePureComp M
            (CryptoGames.FSAEAD.Thm5.Costed.chainFromC
              (Γ := ([CryptoGames.FSAEAD.Costed.bt .ss, .nat, CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt)))
              ae G 1 1 (2 * qR + 4)
              (.var (.succ .zero)) (.var .zero)
              (.sub (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent (.fst (.var (.succ (.succ .zero)))))
                (.var (.succ .zero)))))))
        (fun _ w' => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) w') Bch :=
      SessOK.liftCallC_real M
        (Γ := ([CryptoGames.FSAEAD.Costed.bt .ss, .nat, CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt)))
        _
        (CryptoGames.FSAEAD.Thm5.Costed.chainFromBody ae G 1 1 (2 * qR + 4))
        (CryptoGames.FSAEAD.Thm5.Costed.chainFromBody (Γ := []) ae G 1 1 (2 * qR + 4)) rfl
        (Pm := fun x : (Ty.prod .nat (.prod BV256 .nat)).denote =>
          x.1 ≤ uMax ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) x.2.1 ∧ x.2.2 ≤ uMax)
        (Qm := fun _ w' => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) w')
        hChain0
        (SessOK.liftRe_ret_pure chArgE rfl (Nat.two_pow_pos w)
          (Q := fun _ (x : (Ty.prod .nat (.prod BV256 .nat)).denote) =>
            x.1 ≤ uMax ∧ Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) x.2.1 ∧ x.2.2 ≤ uMax)
          (fun ρ hp _ => by
            cases ρ with | cons w0 ρ1 => cases ρ1 with | cons c ρ2 => cases ρ2 with | cons s _ =>
            have hs : HybSessInv capK u (maxWNat w) s := hp.1.1
            rcases hs with ⟨hls, hca, _, _, _, _, _, _, _, _, hck, _⟩
            have hc : (c : ℕ) ≤ u := hca c hp.1.2
            have hls' : (s.1.1.1.1.2 : ℕ) ≤ u := hls
            have hw : Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) w0 := hck w0 hp.2
            exact ⟨hc.trans hu, hw, (Nat.sub_le _ _).trans (hls'.trans hu)⟩))
        (fun _ _ _ h => h)
        (fun _ _ w' _ _ hq => hq) (Nat.zero_add Bch).le
    let retSomeWE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        [BV256, BV256, .nat, hybSessStTy ℓ Pt] (.prod BV256 (hybSessStTy ℓ Pt)) :=
      .pair (.var .zero) (.var (.succ (.succ (.succ .zero))))
    exact (SessOK.liftRe_bind
      (Qb := fun (ρ : Env [BV256, .nat, hybSessStTy ℓ Pt])
          (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
        ws.2.1 = (envHd (envTl (envTl ρ))).1 ∧
        HybSessInv capK u (maxWNat w) ws.2)
      hChCall
      (SessOK.liftRe_ret_pure retSomeWE rfl (Nat.two_pow_pos w)
        (fun ρ hp _ => by
          cases ρ with | cons w' ρ1 => cases ρ1 with | cons _ ρ2 =>
          cases ρ2 with | cons _ ρ3 => cases ρ3 with | cons s _ =>
          exact ⟨hp.2, rfl, hp.1.1.1⟩))).conseq (B' := Bch)
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bch).le
  let ckOptE := liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M
    (CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey
      (Γ := ([.nat, CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt)))
      (.fst (.var (.succ .zero)))))
  have hInner := (SessOK.liftRe_caseOpt_any ckOptE
    (Qe := fun (ρ : Env [.nat, hybSessStTy ℓ Pt]) ck => (envHd (envTl ρ)).1.2.2.2.1 = ck)
    (Q := fun (ρ : Env [.nat, hybSessStTy ℓ Pt]) (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
      Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
      ws.2.1 = (envHd (envTl ρ)).1 ∧
      HybSessInv capK u (maxWNat w) ws.2)
    (SessOK.liftRe_ret_pure ckOptE rfl (Nat.two_pow_pos w)
      (fun ρ _ _ => by cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ _ => rfl))
    hRevCall hSomeW).conseq (B' := Bs256 + Bch) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine ⟨Bs256 + Bch, ⟨Nat.add_le_add le_rfl hBch_le.out⟩, ?_⟩
  let caOptE := liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M
    (CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt
      (Γ := ([CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt)))
      (.fst (.var .zero))))
  exact (SessOK.liftRe_caseOpt_any caOptE
    (Qe := fun (ρ : Env [hybSessStTy ℓ Pt]) ca => (envHd ρ).1.1.1.2.1 = ca)
    (Q := fun (ρ : Env [hybSessStTy ℓ Pt]) (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
      Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) ws.1 ∧
      ws.2.1 = (envHd ρ).1 ∧
      HybSessInv capK u (maxWNat w) ws.2)
    (SessOK.liftRe_ret_pure caOptE rfl (Nat.two_pow_pos w)
      (fun ρ _ _ => by cases ρ with | cons _ _ => rfl))
    (hRev0.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    hInner).conseq (B' := Bs256 + Bch) (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem eval_caseOpt_id {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a : Ty S}
    (e : Expr O Γ (.opt a)) (en : Expr O Γ a) (ρ : Env Γ) :
    (Expr.caseOpt e en (.var .zero)).eval ρ = (e.eval ρ).getD (en.eval ρ) := by
  dsimp only [Expr.eval]
  cases e.eval ρ <;> rfl

theorem corruptSenderBody_real_sessOK_le {capK u uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hu : u ≤ uMax) (la : Bool)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bcs : ℕ, ShieldLe Bcs (senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [hybSessStTy ℓ Pt] => HybSessInv capK u (maxWNat w) (envHd ρ))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
            (CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (Γ := [])
              (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (2 * qR + 4) la))))
        (fun _ rs =>
          Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧
          HybSessInv capK u (maxWNat w) rs.2) Bcs := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have huMaxNat : u ≤ maxWNat w := by
    have : u < 2 ^ w := by
      have h1 : u + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) :=
        (Nat.add_le_add_right hu 1).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      omega
    exact le_maxWNat_of_fits this
  obtain ⟨Bsk, hBsk_le, hSk⟩ := senderKeyBody_real_sessOK_le (idOf := idOf) (u := u)
    hu hBK opW hHK hS
  let I0 := fsaeadHeaderIface ℓ Pt
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  let OutSrc : HybSrcTy ℓ Pt :=
    Ty.prod (.opt CryptoGames.FSAEAD.Costed.rssTy) CryptoGames.FSAEAD.Thm5.Costed.stTy
  let P0 : Env [hybSessStTy ℓ Pt] → Prop := fun ρ => HybSessInv capK u (maxWNat w) (envHd ρ)
  have hEndedArm : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => P0 ρ ∧ True)
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.ret (Γ := [CryptoGames.FSAEAD.Thm5.Costed.stTy]) (t := OutSrc)
            (.pair .none (.var .zero))))))
      (fun _ rs =>
        Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧
        HybSessInv capK u (maxWNat w) rs.2) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by cases ρ with | cons s _ => exact ⟨trivial, hp.1⟩)
  have hEnv1Eta : ∀ {a : Ty (atomicSig ℓ Pt)} (ρ : Env [a]), ρ = .cons (envHd ρ) .nil := by
    intro _ ρ; cases ρ with | cons x r => cases r; rfl
  let laTrueAtomE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [hybSessStTy ℓ Pt] (.prod (.opt fsSendStT) (hybSessStTy ℓ Pt)) :=
    let st0 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) _ (HybHsAtomTy ℓ Pt) :=
      .fst (.var .zero)
    let b0 := Expr.fst (.fst (.fst (.fst st0)))
    let ls0 := Expr.snd (.fst (.fst (.fst st0)))
    let ca0 := Expr.fst (.snd (.fst (.fst st0)))
    let ri0 := Expr.snd (.snd (.fst (.fst st0)))
    let wn0 := Expr.fst (.snd (.snd (.fst st0)))
    let lf0 := Expr.snd (.snd (.snd (.fst st0)))
    let it0 := Expr.fst (.fst (.snd st0))
    let ch0 := Expr.snd (.fst (.snd st0))
    let nk0 := Expr.fst (.fst (.snd (.snd st0)))
    let kt0 := Expr.snd (.fst (.snd (.snd st0)))
    let ck0 := Expr.fst (.snd (.snd (.snd st0)))
    let sk0 := Expr.snd (.snd (.snd (.snd st0)))
    .pair .none
      (.pair
        (.pair (.pair (.pair (.pair b0 ls0) (.pair ca0 ri0))
            (.pair (.bool true) (.pair wn0 lf0)))
          (.pair (.pair it0 ch0)
            (.pair (.pair nk0 kt0) (.pair ck0 sk0))))
        (.snd (.var .zero)))
  have hLaTrue : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => (P0 ρ ∧ True) ∧ True)
      (liftReC C K Dh encPt encT decT lam I0 hw0 (.ret laTrueAtomE))
      (fun _ rs =>
        Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧
        HybSessInv capK u (maxWNat w) rs.2) 0 :=
    SessOK.liftRe_ret_pure laTrueAtomE rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by
        let s := envHd ρ
        have hs0 : HybSessInv capK u (maxWNat w) s := hp.1.1
        rw [hEnv1Eta ρ]
        rcases hs0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
        exact ⟨trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩)
  let csRetSrc : Expr (HybSrcOps ℓ Pt C encT idOf)
      ([.prod (CryptoGames.FSAEAD.Costed.bt .ss) CryptoGames.FSAEAD.Thm5.Costed.stTy,
        CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt))
      OutSrc :=
    let st0 : Expr (HybSrcOps ℓ Pt C encT idOf) _ _ := .fst (.var (.succ .zero))
    let st1 : Expr (HybSrcOps ℓ Pt C encT idOf) _ _ := .fst (.snd (.var .zero))
    let corrAt' := Expr.caseOpt (CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt st0)
      (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent st0) (.var .zero)
    let corrKey' := Expr.caseOpt (CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey st0)
      (.fst (.var .zero)) (.var .zero)
    .pair (.some (.pair (.fst (.var .zero))
        (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent st0)))
      (.pair (CryptoGames.FSAEAD.Thm5.Costed.mkHS
          (CryptoGames.FSAEAD.Thm5.Costed.hsB st1)
          (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent st1)
          (.some corrAt')
          (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx st1)
          (CryptoGames.FSAEAD.Thm5.Costed.hsEnded st1)
          (CryptoGames.FSAEAD.Thm5.Costed.hsWin st1)
          (CryptoGames.FSAEAD.Thm5.Costed.hsLf st1)
          (CryptoGames.FSAEAD.Thm5.Costed.hsInTransit st1)
          (CryptoGames.FSAEAD.Thm5.Costed.hsChalls st1)
          (CryptoGames.FSAEAD.Thm5.Costed.hsNKeys st1)
          (CryptoGames.FSAEAD.Thm5.Costed.hsKeysT st1)
          (.some corrKey')
          (CryptoGames.FSAEAD.Thm5.Costed.hsSkipped st1))
        (.snd (.snd (.var .zero))))
  let csRetAtomE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      [.prod BV256 (hybSessStTy ℓ Pt), hybSessStTy ℓ Pt]
      (.prod (.opt fsSendStT) (hybSessStTy ℓ Pt)) :=
    let st0 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) _ (HybHsAtomTy ℓ Pt) :=
      .fst (.var (.succ .zero))
    let st1 : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) _ (HybHsAtomTy ℓ Pt) :=
      .fst (.snd (.var .zero))
    let ls0 := Expr.snd (.fst (.fst (.fst st0)))
    let ca0 := Expr.fst (.snd (.fst (.fst st0)))
    let ck0 := Expr.fst (.snd (.snd (.snd st0)))
    let corrAt' := Expr.caseOpt ca0 ls0 (.var .zero)
    let corrKey' := Expr.caseOpt ck0 (.fst (.var .zero)) (.var .zero)
    let b1 := Expr.fst (.fst (.fst (.fst st1)))
    let ls1 := Expr.snd (.fst (.fst (.fst st1)))
    let ri1 := Expr.snd (.snd (.fst (.fst st1)))
    let en1 := Expr.fst (.snd (.fst st1))
    let wn1 := Expr.fst (.snd (.snd (.fst st1)))
    let lf1 := Expr.snd (.snd (.snd (.fst st1)))
    let it1 := Expr.fst (.fst (.snd st1))
    let ch1 := Expr.snd (.fst (.snd st1))
    let nk1 := Expr.fst (.fst (.snd (.snd st1)))
    let kt1 := Expr.snd (.fst (.snd (.snd st1)))
    let sk1 := Expr.snd (.snd (.snd (.snd st1)))
    .pair (.some (.pair (.fst (.var .zero)) ls0))
      (.pair
        (.pair (.pair (.pair (.pair b1 ls1) (.pair (.some corrAt') ri1))
            (.pair en1 (.pair wn1 lf1)))
          (.pair (.pair it1 ch1)
            (.pair (.pair nk1 kt1) (.pair (.some corrKey') sk1))))
        (.snd (.snd (.var .zero))))
  have hEnv2Eta : ∀ {a b : Ty (atomicSig ℓ Pt)} (ρ : Env [a, b]),
      ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ)) .nil) := by
    intro _ _ ρ; cases ρ with | cons x r => cases r with | cons y r2 => cases r2; rfl
  have hCsRet : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod BV256 (hybSessStTy ℓ Pt), hybSessStTy ℓ Pt] =>
        ((P0 (envTl ρ) ∧ True) ∧ True) ∧
        (Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
         (envHd ρ).2.1 = (envHd (envTl ρ)).1 ∧
         HybSessInv capK u (maxWNat w) (envHd ρ).2))
      (liftReC C K Dh encPt encT decT lam I0 hw0 (.ret csRetAtomE))
      (fun _ rs =>
        Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧
        HybSessInv capK u (maxWNat w) rs.2) 0 :=
    SessOK.liftRe_ret_pure csRetAtomE rfl (Nat.two_pow_pos w)
      (fun ρ hp _ => by
        let ws := envHd ρ
        let s := envHd (envTl ρ)
        have hs0 : HybSessInv capK u (maxWNat w) s := hp.1.1.1
        have hs1 : HybSessInv capK u (maxWNat w) ws.2 := hp.2.2.2
        have hρ : ρ = .cons ws (.cons s .nil) := hEnv2Eta ρ
        rw [hρ]
        rcases hs0 with ⟨h0_1, h0_2, _, _, _, _, _, _, _, _, h0_11, _⟩
        rcases hs1 with ⟨h1_1, _, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, _, h1_12⟩
        refine ⟨⟨hp.2.1, h0_1.trans huMaxNat⟩,
          h1_1, ?_, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, ?_, h1_12⟩
        · intro c' hc'
          change Option.some _ = some c' at hc'
          cases hc'
          rw [eval_caseOpt_id]
          change s.1.1.1.2.1.getD s.1.1.1.1.2 ≤ u
          cases hca : s.1.1.1.2.1 with
          | none => exact h0_1
          | some c0 => exact h0_2 c0 hca
        · intro ck' hck'
          change Option.some _ = some ck' at hck'
          cases hck'
          rw [eval_caseOpt_id]
          change Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (s.1.2.2.2.1.getD ws.1)
          cases hck : s.1.2.2.2.1 with
          | none => exact hp.2.1
          | some ck0 => exact h0_11 ck0 hck)
  have hLaFalse : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => (P0 ρ ∧ True) ∧ True)
      (liftReC C K Dh encPt encT decT lam I0 hw0
        (liftFsCoinComp (compilePureComp M
          (Comp.bind (Γ := ([CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt))) (u := OutSrc)
            (CryptoGames.FSAEAD.Thm5.Costed.senderKeyBody ae G 1 1 (2 * qR + 4))
            (.ret csRetSrc)))))
      (fun _ rs =>
        Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧
        HybSessInv capK u (maxWNat w) rs.2) Bsk :=
    (SessOK.liftRe_bind
      (Qb := fun _ (rs : (Ty.prod (.opt fsSendStT) (hybSessStTy ℓ Pt)).denote) =>
        Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧
        HybSessInv capK u (maxWNat w) rs.2)
      (hSk.conseq (P' := fun ρ => (P0 ρ ∧ True) ∧ True) (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl)
      hCsRet).conseq (B' := Bsk)
      (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bsk).le
  have hElse := (SessOK.liftRe_ite_any (.bool la) (Qb := fun _ _ => True)
    (SessOK.liftRe_ret_pure (.bool la) rfl (Nat.two_pow_pos w) (fun _ _ _ => trivial))
    hLaTrue hLaFalse).conseq (B' := Bsk) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let endedE := liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M
    (CryptoGames.FSAEAD.Thm5.Costed.hsEnded
      (Γ := ([CryptoGames.FSAEAD.Thm5.Costed.stTy] : List (HybSrcTy ℓ Pt)))
      (.fst (.var .zero))))
  refine ⟨Bsk, hBsk_le, ?_⟩
  exact (SessOK.liftRe_ite_any endedE (Qb := fun _ _ => True)
    (SessOK.liftRe_ret_pure endedE rfl (Nat.two_pow_pos w) (fun _ _ _ => trivial))
    hEndedArm hElse).conseq (B' := Bsk) (fun _ h => h) (fun _ _ _ h => h) (by omega)

end HybMonadicSubroutines

end Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen
