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
import Computational.Proofs.WordRAM.Session.AutoSessRestRouter
import Computational.Proofs.WordRAM.Session.RedFSAuthBody

public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge  -- proof-setup: allow-public-import SlotHybCallOK appears in exported encIdxBody/decIdxBody signatures

/-!
# SR-10 Router Query Certificates — `RouterQuerySessOKEncDec`

**Not trusted.** §2D `hybSampIdeal`, `encIdxBody`, & `decIdxBody` (`real` & `slot`), unified over
`AutoSessRestHybJudge.HybJudge`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (BV256 Comp Env Expr Iface OTCCATag Ops PlainT Sig Ty UniformSamplerTag Var
  atomicFig8Ops atomicSessionOps atomicSig coinOnlyBaseIface fig8PubAdT fsaeadHeaderIface slotAdT
  slotOtccaTargetIface wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOKEncDec

open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy multiMacroBundle
  prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compWkTop1 compilePureComp compilePureExpr
  mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadRDecExpr aeadREncExpr chainGenExpr
  clampedProtoSignalCodec eqPlainExpr sampleIdealComp)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (evalEnvMap evalEnvMap_liftEnvFst
  exprWk1 hybSessStTy liftBaseSamp liftEnvFst liftFsCoinComp liftFsExpr liftFsSlotComp renId1
  saltSlotStAtomTy slotOtccaImpl substExpr substQueryComp)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge (HybExprOK HybJudge RealHybOK
  SlotHybCallOK SlotHybOK realHybIface realHybJudge slotHybIface slotHybJudge)
open Computational.Proofs.WordRAM.Session.AutoSessRestRouter (SessOK.liftReE_substWire
  substOK_of_real_coinComp)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (SessOK.liftRe_bind)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.RedFSAuthBody (isWireOnly)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget HybSessInv
  RouterHooks SaltSlotInv SessOK.liftRe_renId1 fig8PubAdShp maxWNat slotAdShp wireSaltCtShp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (AeadKDecSessOK HybHsAtomTy
  SessOK.liftRe_ret_pure SessOK.shieldB ShieldLe aeadRDecExpr_of_kd_sessOK aeadRDecOfKdBudget
  slotOtccaAsymBudget slotOtccaAsymDomSat slotOtccaImpl_asym_sessOK_le
  slotOtccaImpl_of_kd_sessOK_le slotOtccaOfKdBudget)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen (HybSrcOps HybSrcTy
  pureBoundE_liftFsExpr_compilePureExpr)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst (aeadREncBudget
  aeadREncExpr_sessOK_le comp_renameM_comp_eq compilePureExpr_multi_eq_prgZero
  liftFsCoinComp_renameM_eq liftFsSlotComp_renameM_eq sampleIdealBudget sampleIdealComp_sessOK_le
  substQueryComp_renameM_eq)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair SubstOK.queryE
  SubstOK.retE)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (BaseSampBounds SessOK.liftPureOp
  SessOK.liftReE_caseOpt)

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

/-! #### 5. `hybSampIdeal`, `encIdxBody`, & `decIdxBody` (`real` & `slot`) -/

theorem env1_eta {S : Sig} {a : Ty S} (ρ : Env [a]) :
    ρ = .cons (envHd ρ) .nil := by
  cases ρ with | cons x r => cases r; rfl

theorem env2_eta {S : Sig} {a b : Ty S} (ρ : Env [a, b]) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ)) .nil) := by
  cases ρ with | cons x r => cases r with | cons y r2 => cases r2; rfl

theorem env3_eta {S : Sig} {a b c : Ty S} (ρ : Env [a, b, c]) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ)) (.cons (envHd (envTl (envTl ρ))) .nil)) := by
  cases ρ with | cons x r => cases r with | cons y r2 => cases r2 with | cons z r3 => cases r3; rfl

theorem env4_eta {S : Sig} {a b c d : Ty S} (ρ : Env [a, b, c, d]) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ))
      (.cons (envHd (envTl (envTl ρ))) (.cons (envHd (envTl (envTl (envTl ρ)))) .nil))) := by
  cases ρ with | cons x r => cases r with | cons y r2 =>
  cases r2 with | cons z r3 => cases r3 with | cons u r4 => cases r4; rfl

theorem env5_eta {S : Sig} {a b c d e : Ty S} (ρ : Env [a, b, c, d, e]) :
    ρ = .cons (envHd ρ) (.cons (envHd (envTl ρ))
      (.cons (envHd (envTl (envTl ρ)))
        (.cons (envHd (envTl (envTl (envTl ρ))))
          (.cons (envHd (envTl (envTl (envTl (envTl ρ))))) .nil)))) := by
  cases ρ with | cons x r => cases r with | cons y r2 =>
  cases r2 with | cons z r3 => cases r3 with | cons u r4 =>
  cases r4 with | cons v r5 => cases r5; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hybSessInv_of_withSkipped {K u maxNat : ℕ} {s : (hybSessStTy ℓ Pt).denote}
    {sk : ℕ → Bool}
    (hs : HybSessInv K u maxNat s)
    (hsk : ∀ idx, sk idx = true → idx ≤ u * (maxForwardJumps + 1)) :
    HybSessInv K u maxNat
      ((s.1.1, (s.1.2.1, (s.1.2.2.1, (s.1.2.2.2.1, sk)))), s.2) :=
  ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hsk, hs.2.2.2.2.2⟩

private theorem compWkTop1_eq_renId1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {a t : Ty S} (c : Comp O I [a] t) :
    compWkTop1 (Γ := Γ) c = c.renameM renId1 :=
  (comp_renameM_comp_eq _ (fun ⦃_⦄ v => v) _ (fun _ _ => rfl) c).symm.trans
    (comp_renameM_comp_eq _ (fun ⦃_⦄ v => v) renId1
      (fun _ v => by cases v with | zero => rfl | succ w => cases w) c)

theorem sessOK_of_comp_eq
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → a.denote → Prop} {B : ℕ}
    {c₁ c₂ : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ a}
    (h : SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 c₂) Q B)
    (hc : c₁ = c₂) :
    SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 c₁) Q B :=
  hc ▸ h

theorem substOK_of_comp_eq
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a rStTy : Ty (atomicSig ℓ Pt)}
    {qImpl : ∀ (g : OTCCATag),
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        [(slotOtccaTargetIface ℓ Pt).dom g, rStTy]
        (.prod ((slotOtccaTargetIface ℓ Pt).cod g) rStTy)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (a.prod rStTy).denote → Prop} {B : ℕ}
    {c₁ c₂ : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (slotOtccaTargetIface ℓ Pt) Γ a}
    (h : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf
      (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr P c₂ Q B)
    (hc : c₁ = c₂) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf
      (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr P c₁ Q B :=
  hc ▸ h

/-- Closed `0 * capQ` budget for `encIdxBody` on `real` sessions. -/
@[expose] def encIdxRealBudget (capK Bs128 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  sampleIdealBudget (w := w) capK Bs128 opW + aeadREncBudget (idOf := idOf) (w := w) capK opW

/-- Closed `0 * capQ` budget for `encIdxBody` on `slot` sessions. -/
@[expose] def encIdxSlotBudget (capK uMax qR Bs128 Bs256 : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  slotOtccaAsymBudget (idOf := idOf) (w := w) capK capK uMax qR Bs128 Bs256 opW .enc +
    sampleIdealBudget (w := w) capK Bs128 opW +
    aeadREncBudget (idOf := idOf) (w := w) capK opW

/-- Closed `Bkd`-parameterized budget for `decIdxBody` on `slot` sessions (`max` of mutually
exclusive `slotOtccaOfKdBudget .dec` and `aeadRDecOfKdBudget` arms). -/
@[expose] def decIdxSlotOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  max (slotOtccaOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW .dec)
    (aeadRDecOfKdBudget (w := w) capQ Bkd opW)

private theorem hybSampIdeal_real_hybOK
    {Γ : List (HybSrcTy ℓ Pt)} {capK Bideal : ℕ}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → PUnit → Prop}
    (a : Expr (HybSrcOps ℓ Pt C encT idOf) Γ (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)))
    (hIdeal : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
      (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) Bideal)
    (ha : SessOK w (aEnc ℓ Pt) Af Wdf (fun ρ => P ρ PUnit.unit)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a)))
      (fun _ ad => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) ad) 0) :
    RealHybOK (idOf := idOf) Af Wdf P
      (Comp.sample (I := realHybIface ℓ Pt C encT) (Sum.inl (Sum.inr ())) a)
      (fun _ ct _ => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) Bideal := by
  have heq :
      liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (Comp.sample (I := realHybIface ℓ Pt C encT) (Sum.inl (Sum.inr ())) a)) =
      .bind (.ret (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a)))
        ((liftFsCoinComp (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))).renameM renId1) :=
    congrArg (Comp.bind (.ret (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a))))
      ((congrArg (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam))
          (compWkTop1_eq_renId1 (Γ := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) _)).trans
        (liftFsCoinComp_renameM_eq (Dh := Dh) (encPt := encPt) (lam := lam)
          (renId1 (Γ := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ))
          (sampleIdealComp ℓ Pt C encT
            (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
  exact sessOK_of_comp_eq
    ((SessOK.liftRe_bind
      (Qb := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) ha
      ((SessOK.liftRe_renId1
        (Q := fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) hIdeal).conseq
        (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le) heq

private theorem hybSampIdeal_slot_hybOK
    {qImpl : (g : OTCCATag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
        (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt)))}
    {Γ : List (HybSrcTy ℓ Pt)} {capK Bideal : ℕ}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {Pextra : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    (a : Expr (HybSrcOps ℓ Pt C encT idOf) Γ (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)))
    (hIdeal : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [slotAdT] => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsCoinComp (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
      (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) Bideal)
    (ha : ∀ ρ s, P ρ s →
      Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w))
        ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
          (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a)).eval ρ) ∧ Pextra s)
    (hpb : RouterQuerySessOKAsym.pureBoundE a = some 0) :
    SlotHybOK (idOf := idOf) Af Wdf qImpl P
      (Comp.sample (I := slotHybIface ℓ Pt C encT) (Sum.inl ()) a)
      (fun _ ct s' => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ Pextra s') Bideal := by
  intro Δ envMap henv rExpr hr
  have heq :
      liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
          (Comp.sample (I := slotHybIface ℓ Pt C encT) (Sum.inl ()) a)) =
      .bind (.ret (liftFsExpr (compilePureExpr (multiMacroBundle (Pt := Pt) C ℓ encT idOf) a)))
        ((liftFsSlotComp (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))).renameM renId1) :=
    congrArg (Comp.bind (.ret (liftFsExpr (compilePureExpr (multiMacroBundle (Pt := Pt) C ℓ encT idOf) a))))
      ((congrArg (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam))
          (compWkTop1_eq_renId1 (Γ := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) _)).trans
        (liftFsSlotComp_renameM_eq (Dh := Dh) (encPt := encPt) (lam := lam)
          (renId1 (Γ := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ))
          (sampleIdealComp ℓ Pt C encT
            (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
  have hRet : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr
      (fun ρ => P (evalEnvMap envMap ρ) (rExpr.eval ρ))
      (.ret (liftFsExpr (compilePureExpr (multiMacroBundle (Pt := Pt) C ℓ encT idOf) a)))
      (fun _ adr => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) adr.1 ∧ Pextra adr.2) 0 := by
    refine SubstOK.retE ?_
    rw [compilePureExpr_multi_eq_prgZero]
    let σr : ∀ ⦃u⦄, Var [.tbl (saltSlotStAtomTy ℓ Pt)] u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u
      | _, .zero => rExpr
    have hσr : ∀ ⦃u⦄ (v : Var [.tbl (saltSlotStAtomTy ℓ Pt)] u), isWireOnly (σr v) = true
      | _, .zero => hr
    exact (SessOK.liftReE_pair
      (Qa := fun ρ x => x = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a)).eval (evalEnvMap envMap ρ))
      (Qb := fun ρ y => y = rExpr.eval ρ) _ _
      (SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) envMap henv
        (SessOK.liftRe_ret_pure (P := fun _ => True)
          (Q := fun ρ x => x = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
            (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a)).eval ρ)
          _ (pureBoundE_liftFsExpr_compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a hpb)
          (Nat.two_pow_pos w) fun _ _ _ => rfl)
        (fun _ _ => trivial) (fun _ _ _ h => h))
      (SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) σr hσr
        (SessOK.liftRe_ret_pure (P := fun _ => True) (Q := fun ρ y => y = envHd ρ)
          (.var .zero) rfl (Nat.two_pow_pos w) fun ρ _ _ => by rcases ρ with _ | ⟨_, _ | _⟩; rfl)
        (fun _ _ => trivial) (fun _ _ _ h => h))).conseq
      (fun _ h => h)
      (fun ρ adr hp hq => by rw [hq.1, hq.2]; exact ha _ _ hp) (Nat.add_zero 0).le
  let σ0 : ∀ ⦃u⦄, Var [slotAdT] u →
      Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (.prod slotAdT (.tbl (saltSlotStAtomTy ℓ Pt)) :: Δ) u :=
    fun ⦃_⦄ v => liftEnvFst envMap (renId1 v)
  have hσ0 : ∀ ⦃u⦄ (v : Var [slotAdT] u), isWireOnly (σ0 v) = true := by
    rintro _ (_ | v); · rfl
    exact nomatch v
  have hSubEq :
      substQueryComp (fun s {_} e => liftBaseSamp s e) qImpl (liftEnvFst envMap) (.snd (.var .zero))
        ((liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam)
          (sampleIdealComp ℓ Pt C encT
            (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))).renameM renId1) =
      substQueryComp (fun s {_} e => liftBaseSamp s e) qImpl σ0 (.snd (.var .zero))
        (liftFsSlotComp (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))) :=
    substQueryComp_renameM_eq (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (fun s {_} e => liftBaseSamp s e) qImpl renId1 (liftEnvFst envMap) σ0
      (.snd (.var .zero)) (fun _ _ => rfl) _ rfl
  have hTail : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl (liftEnvFst envMap) (.snd (.var .zero))
      (fun ρ => P (evalEnvMap envMap (envTl ρ)) (rExpr.eval (envTl ρ)) ∧
        (Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).1 ∧ Pextra (envHd ρ).2))
      ((liftFsSlotComp (sampleIdealComp ℓ Pt C encT
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))).renameM renId1)
      (fun _ r => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) r.1 ∧ Pextra r.2) Bideal := by
    have hSub := (substOK_of_real_coinComp (qImpl := qImpl) σ0 hσ0 (.snd (.var .zero)) rfl
      rfl hIdeal Pextra).conseq
      (P' := fun ρ : Env (.prod slotAdT (.tbl (saltSlotStAtomTy ℓ Pt)) :: Δ) =>
        P (evalEnvMap envMap (envTl ρ)) (rExpr.eval (envTl ρ)) ∧
        (Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).1 ∧ Pextra (envHd ρ).2))
      (fun ρ h => by rcases ρ with _ | ⟨x, _⟩; exact h.2)
      (fun _ _ _ h => h) le_rfl
    exact SubstOK.direct (by rw [hSubEq]; exact hSub.sessOK)
  exact substOK_of_comp_eq
    ((SubstOK.bind
      (fun _ adr => Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) adr.1 ∧ Pextra adr.2)
      hRet hTail).conseq (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le) heq

private theorem hybOtccaEnc_slot_hybOK
    {qImpl : (g : OTCCATag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
        (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt)))}
    {Γ : List (HybSrcTy ℓ Pt)}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {DomP : ((slotOtccaTargetIface ℓ Pt).dom .enc).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {CodQ : ((slotOtccaTargetIface ℓ Pt).cod .enc).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {Bq : ℕ}
    (a : Expr (HybSrcOps ℓ Pt C encT idOf) Γ
      (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)))
    (hQImpl : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [(slotOtccaTargetIface ℓ Pt).dom .enc, .tbl (saltSlotStAtomTy ℓ Pt)] =>
        DomP (envHd ρ) (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (qImpl .enc))
      (fun _ r => CodQ r.1 r.2) Bq)
    (hpb : RouterQuerySessOKAsym.pureBoundE a = some 0)
    (ha : ∀ ρ s, P ρ s →
      DomP ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a)).eval ρ) s) :
    SlotHybOK (idOf := idOf) Af Wdf qImpl P
      (Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc a)
      (fun _ y s' => CodQ y s') Bq := by
  intro Δ envMap henv rExpr hr
  have hRet : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr
      (fun ρ => P (evalEnvMap envMap ρ) (rExpr.eval ρ))
      (.ret (liftFsExpr (compilePureExpr (multiMacroBundle (Pt := Pt) C ℓ encT idOf) a)))
      (fun _ xr => DomP xr.1 xr.2) 0 := by
    refine SubstOK.retE ?_
    rw [compilePureExpr_multi_eq_prgZero]
    let σr : ∀ ⦃u⦄, Var [.tbl (saltSlotStAtomTy ℓ Pt)] u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u
      | _, .zero => rExpr
    have hσr : ∀ ⦃u⦄ (v : Var [.tbl (saltSlotStAtomTy ℓ Pt)] u), isWireOnly (σr v) = true
      | _, .zero => hr
    exact (SessOK.liftReE_pair
      (Qa := fun ρ x => x = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a)).eval (evalEnvMap envMap ρ))
      (Qb := fun ρ y => y = rExpr.eval ρ) _ _
      (SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) envMap henv
        (SessOK.liftRe_ret_pure (P := fun _ => True)
          (Q := fun ρ x => x = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
            (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a)).eval ρ)
          _ (pureBoundE_liftFsExpr_compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a hpb)
          (Nat.two_pow_pos w) fun _ _ _ => rfl)
        (fun _ _ => trivial) (fun _ _ _ h => h))
      (SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) σr hσr
        (SessOK.liftRe_ret_pure (P := fun _ => True) (Q := fun ρ y => y = envHd ρ)
          (.var .zero) rfl (Nat.two_pow_pos w) fun ρ _ _ => by rcases ρ with _ | ⟨_, _ | _⟩; rfl)
        (fun _ _ => trivial) (fun _ _ _ h => h))).conseq
      (fun _ h => h) (fun ρ xr hp hq => by rw [hq.1, hq.2]; exact ha _ _ hp) (Nat.add_zero 0).le
  have hQ : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl (liftEnvFst envMap) (.snd (.var .zero))
      (fun ρ => P (evalEnvMap envMap (envTl ρ)) (rExpr.eval (envTl ρ)) ∧ DomP (envHd ρ).1 (envHd ρ).2)
      (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))
      (fun _ r => CodQ r.1 r.2) Bq :=
    (SubstOK.queryE (I := fsaeadHeaderIface ℓ Pt) (enc := aEnc ℓ Pt) (A := Af) (Wd := Wdf)
      (I₁ := slotOtccaTargetIface ℓ Pt) (mapSamp := fun s {_} e => liftBaseSamp s e)
      (qImpl := qImpl) (envMap := liftEnvFst envMap) (rExpr := .snd (.var .zero))
      OTCCATag.enc (Be := 0) (Bq := Bq) (e := .var .zero) DomP (fun _ _ r => CodQ r.1 r.2)
      (SessOK.liftRe_ret_pure (.pair (.fst (.var .zero)) (.snd (.var .zero))) rfl (Nat.two_pow_pos w)
        fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2)
      hQImpl (fun _ _ _ _ _ _ hy => hy)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  exact (SubstOK.bind (fun _ xr => DomP xr.1 xr.2) hRet hQ).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

private theorem hybOtccaDec_slot_hybOK
    {qImpl : (g : OTCCATag) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        [(slotOtccaTargetIface ℓ Pt).dom g, .tbl (saltSlotStAtomTy ℓ Pt)]
        (.prod ((slotOtccaTargetIface ℓ Pt).cod g) (.tbl (saltSlotStAtomTy ℓ Pt)))}
    {Γ : List (HybSrcTy ℓ Pt)}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ) → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {DomP : ((slotOtccaTargetIface ℓ Pt).dom .dec).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {CodQ : ((slotOtccaTargetIface ℓ Pt).cod .dec).denote → (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop}
    {Bq : ℕ}
    (a : Expr (HybSrcOps ℓ Pt C encT idOf) Γ
      (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct)))
    (hQImpl : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [(slotOtccaTargetIface ℓ Pt).dom .dec, .tbl (saltSlotStAtomTy ℓ Pt)] =>
        DomP (envHd ρ) (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (qImpl .dec))
      (fun _ r => CodQ r.1 r.2) Bq)
    (hpb : RouterQuerySessOKAsym.pureBoundE a = some 0)
    (ha : ∀ ρ s, P ρ s →
      DomP ((liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a)).eval ρ) s) :
    SlotHybOK (idOf := idOf) Af Wdf qImpl P
      (Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.dec a)
      (fun _ y s' => CodQ y s') Bq := by
  intro Δ envMap henv rExpr hr
  have hRet : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr
      (fun ρ => P (evalEnvMap envMap ρ) (rExpr.eval ρ))
      (.ret (liftFsExpr (compilePureExpr (multiMacroBundle (Pt := Pt) C ℓ encT idOf) a)))
      (fun _ xr => DomP xr.1 xr.2) 0 := by
    refine SubstOK.retE ?_
    rw [compilePureExpr_multi_eq_prgZero]
    let σr : ∀ ⦃u⦄, Var [.tbl (saltSlotStAtomTy ℓ Pt)] u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u
      | _, .zero => rExpr
    have hσr : ∀ ⦃u⦄ (v : Var [.tbl (saltSlotStAtomTy ℓ Pt)] u), isWireOnly (σr v) = true
      | _, .zero => hr
    exact (SessOK.liftReE_pair
      (Qa := fun ρ x => x = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a)).eval (evalEnvMap envMap ρ))
      (Qb := fun ρ y => y = rExpr.eval ρ) _ _
      (SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) envMap henv
        (SessOK.liftRe_ret_pure (P := fun _ => True)
          (Q := fun ρ x => x = (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
            (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a)).eval ρ)
          _ (pureBoundE_liftFsExpr_compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) a hpb)
          (Nat.two_pow_pos w) fun _ _ _ => rfl)
        (fun _ _ => trivial) (fun _ _ _ h => h))
      (SessOK.liftReE_substWire (I := fsaeadHeaderIface ℓ Pt) σr hσr
        (SessOK.liftRe_ret_pure (P := fun _ => True) (Q := fun ρ y => y = envHd ρ)
          (.var .zero) rfl (Nat.two_pow_pos w) fun ρ _ _ => by rcases ρ with _ | ⟨_, _ | _⟩; rfl)
        (fun _ _ => trivial) (fun _ _ _ h => h))).conseq
      (fun _ h => h) (fun ρ xr hp hq => by rw [hq.1, hq.2]; exact ha _ _ hp) (Nat.add_zero 0).le
  have hQ : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl (liftEnvFst envMap) (.snd (.var .zero))
      (fun ρ => P (evalEnvMap envMap (envTl ρ)) (rExpr.eval (envTl ρ)) ∧ DomP (envHd ρ).1 (envHd ρ).2)
      (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))
      (fun _ r => CodQ r.1 r.2) Bq :=
    (SubstOK.queryE (I := fsaeadHeaderIface ℓ Pt) (enc := aEnc ℓ Pt) (A := Af) (Wd := Wdf)
      (I₁ := slotOtccaTargetIface ℓ Pt) (mapSamp := fun s {_} e => liftBaseSamp s e)
      (qImpl := qImpl) (envMap := liftEnvFst envMap) (rExpr := .snd (.var .zero))
      OTCCATag.dec (Be := 0) (Bq := Bq) (e := .var .zero) DomP (fun _ _ r => CodQ r.1 r.2)
      (SessOK.liftRe_ret_pure (.pair (.fst (.var .zero)) (.snd (.var .zero))) rfl (Nat.two_pow_pos w)
        fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2)
      hQImpl (fun _ _ _ _ _ _ hy => hy)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le
  exact (SubstOK.bind (fun _ xr => DomP xr.1 xr.2) hRet hQ).conseq
    (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add _).le

section
attribute [local irreducible] aeadREncExpr aeadRDecExpr eqPlainExpr chainGenExpr sampleIdealComp
  slotOtccaImpl

/-- Unified `real`/`slot` `HybJudge` certificate for `encIdxBody`. -/
private theorem encIdxBody_hyb_ok
    {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    {I_src : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      I_src St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {capK mSlot Bideal BsEnc BaeadE : ℕ}
    (h1w : Fits w 1) (hmSlot1 : Fits w (mSlot + 1))
    (StIn StOut : St → Prop) (hStMono : ∀ s, StIn s → StOut s)
    (sIdeal : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ' (CryptoGames.FSAEAD.Costed.bt .ct))
    (sEnc : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ' (CryptoGames.FSAEAD.Costed.bt .ct))
    (hIdeal : OK
      (Γ := [.prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy])
      (fun (ρ : Env [.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)]) s =>
        ((envHd ρ).1.1 ≤ maxWNat w ∧
         Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (envHd ρ).1.2.1 ∧
         Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).1.2.2 ∧
         (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧ StIn s)
      (sIdeal (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero))))))
      (fun _ ct s' => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ StOut s') Bideal)
    (hSEnc : OK
      (Γ := [.prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy])
      (fun (ρ : Env [.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)]) s =>
        ((envHd ρ).1.1 ≤ maxWNat w ∧
         Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (envHd ρ).1.2.1 ∧
         Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).1.2.2 ∧
         (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧ StIn s)
      (sEnc (.pair (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero)))))
        (.snd (.snd (.fst (.var .zero))))))
      (fun _ ct s' => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ StOut s') BsEnc)
    (hAeadE : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod BV256 (.prod slotAdT PlainT)] =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capK (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.2)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (aeadREncExpr ℓ Pt C encT idOf)))
      (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) BaeadE) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    CallBodyOK
      (dom := .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy)
      (fun (d : (Ty.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)).denote) s =>
        (d.1.1 ≤ maxWNat w ∧
         Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) d.1.2.1 ∧
         Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2.2 ∧
         (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧ StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (Γ := []) ae G 1 1 mSlot sIdeal (some sEnc))
      (fun _ ct s' => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ StOut s')
      (max Bideal (max BsEnc (max Bideal BaeadE))) := by
  intro ae G
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let DomSrc : HybSrcTy ℓ Pt :=
    .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
      CryptoGames.FSAEAD.Thm5.Costed.hsTy
  let DomAtom : Ty (atomicSig ℓ Pt) := .prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)
  let PDom : DomAtom.denote → Prop := fun d =>
    d.1.1 ≤ maxWNat w ∧
    Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) d.1.2.1 ∧
    Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2.2 ∧
    (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)
  let aeadEncArgSrc : Expr (HybSrcOps ℓ Pt C encT idOf)
      [CryptoGames.FSAEAD.Costed.bt .rs, DomSrc]
      (.prod (CryptoGames.FSAEAD.Costed.bt .rs)
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg))) :=
    .pair (.var .zero)
      (.pair (.pair (.fst (.fst (.var (.succ .zero)))) (.fst (.snd (.fst (.var (.succ .zero))))))
        (.snd (.snd (.fst (.var (.succ .zero))))))
  refine J.toCallBodyOK ?_
  refine J.ite_pure _ ?_ (Nat.two_pow_pos w)
    (J.conseq hIdeal (fun _ _ h => h.1) (fun _ _ _ _ _ h => h) le_rfl) ?_
  · rfl
  refine J.ite_noOps _ ?_ ?_
    (J.conseq hSEnc (fun _ _ h => h.1.1) (fun _ _ _ _ _ h => h) le_rfl) ?_
  · rfl
  · intro ρ _ _ _
    exact ⟨⟨trivial, ⟨lt_of_le_of_lt (Nat.le_succ mSlot) hmSlot1, h1w, hmSlot1⟩⟩,
      RouterQuerySessOKAsym.exprFitsW_of_pureBoundE _
        (pureBoundE_liftFsExpr_compilePureExpr M _ rfl) (Nat.two_pow_pos w) ρ⟩
  refine J.caseOpt_pure _ ?_ h1w
    (J.conseq hIdeal (fun _ _ h => h.1.1.1) (fun _ _ _ _ _ h => h) le_rfl) ?_
  · rfl
  refine J.ret_expr (CryptoGames.FSAEAD.Thm5.Costed.aeadEncE ae G 1 1 aeadEncArgSrc)
    (Pe := fun ρ : Env [BV256, DomAtom] =>
      PDom (envHd (envTl ρ)) ∧ (envHd (envTl ρ)).2.2.2.1.2 ((envHd (envTl ρ)).1.1 - 1) = some (envHd ρ))
    (SessOK.liftPureOp M (Γ := [CryptoGames.FSAEAD.Costed.bt .rs, DomSrc]) (.inr .enc) aeadEncArgSrc hAeadE
      (SessOK.liftRe_ret_pure (liftFsExpr (compilePureExpr M aeadEncArgSrc)) rfl (Nat.two_pow_pos w)
        fun ρ hp _ => by
          have hmk := hp.1.2.2.2 _ _ hp.2
          rw [env2_eta ρ]
          exact ⟨hmk, ⟨hp.1.1, hp.1.2.1⟩, hp.1.2.2.1⟩)
      (fun _ _ y _ _ hy => hy) (Nat.zero_add BaeadE).le)
    (fun ρ _ h => by
      refine ⟨h.1.1.1.1, ?_⟩
      have hev := h.2
      rcases ρ with _ | ⟨x, _ | ⟨d, _ | _⟩⟩
      exact hev)
    (fun _ _ _ h hq => ⟨hq, hStMono _ h.1.1.1.2⟩)

theorem encIdxBody_real_sessOK_le {capK mSlot uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hmSlot1 : Fits w (mSlot + 1))
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    let I₀ := Iface.withSamp
      (CryptoGames.PRG.Costed.prgIface
        (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
      (CryptoGames.OTCCA.Costed.idealSamplers
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
        (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    let sIdeal : ∀ {Δ}, Expr _ Δ _ → Comp _ (I₀.withSamp _) Δ _ := fun a =>
      Comp.sample (I := I₀.withSamp _) (Sum.inl (Sum.inr ())) a
    ∃ Benc : ℕ, ShieldLe Benc (encIdxRealBudget (idOf := idOf) (w := w) capK Bs128 opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)] =>
          (envHd ρ).1.1 ≤ maxWNat w ∧
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (envHd ρ).1.2.1 ∧
          Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).1.2.2 ∧
          (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
            (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (Γ := []) ae G 1 1
              mSlot sIdeal (some (fun x => sIdeal (.fst x)))))))
        (fun _ ct => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct) Benc := by
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  obtain ⟨Bideal, hBideal_le, hIdeal⟩ := sampleIdealComp_sessOK_le hBK opW hHK hS
  obtain ⟨BaeadE, hBaeadE_le, hAeadE⟩ := aeadREncExpr_sessOK_le
    (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf) (idOf := idOf) hBK opW hHK
  let DomSrc : HybSrcTy ℓ Pt :=
    .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
      CryptoGames.FSAEAD.Thm5.Costed.hsTy
  let PDom : Env [.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)] → PUnit → Prop :=
    fun ρ _ =>
      ((envHd ρ).1.1 ≤ maxWNat w ∧
       Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (envHd ρ).1.2.1 ∧
       Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).1.2.2 ∧
       (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧ True
  have hId : RealHybOK (idOf := idOf) (Γ := [DomSrc]) Af Wdf PDom
      (Comp.sample (I := realHybIface ℓ Pt C encT) (Sum.inl (Sum.inr ()))
        (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero))))))
      (fun _ ct _ => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ True) Bideal :=
    (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf)).conseq
      (hybSampIdeal_real_hybOK (P := PDom) (Γ := [DomSrc])
        (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero))))) hIdeal
        (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
          rw [env1_eta ρ]; exact ⟨hp.1.1, hp.1.2.1⟩))
      (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h, trivial⟩) le_rfl
  have hEnc : RealHybOK (idOf := idOf) (Γ := [DomSrc]) Af Wdf PDom
      (Comp.sample (I := realHybIface ℓ Pt C encT) (Sum.inl (Sum.inr ()))
        (.fst (.pair (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero)))))
          (.snd (.snd (.fst (.var .zero)))))))
      (fun _ ct _ => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ True) Bideal :=
    (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf)).conseq
      (hybSampIdeal_real_hybOK (P := PDom) (Γ := [DomSrc])
        (.fst (.pair (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero)))))
          (.snd (.snd (.fst (.var .zero)))))) hIdeal
        (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
          rw [env1_eta ρ]; exact ⟨hp.1.1, hp.1.2.1⟩))
      (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h, trivial⟩) le_rfl
  let sIdealR : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) (realHybIface ℓ Pt C encT) Γ' (CryptoGames.FSAEAD.Costed.bt .ct) :=
    fun a => Comp.sample (I := realHybIface ℓ Pt C encT) (Sum.inl (Sum.inr ())) a
  have hBody := encIdxBody_hyb_ok (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf))
    h1w hmSlot1 (fun _ => True) (fun _ => True) (fun _ h => h) sIdealR (fun x => sIdealR (.fst x)) hId hEnc hAeadE
  refine ⟨Bideal + BaeadE, ⟨Nat.add_le_add hBideal_le hBaeadE_le⟩,
    SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) (by omega)⟩

theorem encIdxBody_slot_substOK_le
    {capK u mSlot uMax qR j Bbool Bs128 Bs256 : ℕ} (nf : Bool)
    (hu : u ≤ uMax) (hmSlot1 : Fits w (mSlot + 1))
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    let I₀ := CryptoGames.OTCCA.Costed.otccaIface
      (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .msg)
      (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    let sIdeal : ∀ {Γ'}, Expr _ Γ' _ → Comp _ (I₀.withSamp _) Γ' _ := fun a =>
      Comp.sample (I := I₀.withSamp _) (Sum.inl ()) a
    let sEnc : ∀ {Γ'},
        Expr _ Γ' (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .msg)) →
        Comp _ (I₀.withSamp _) Γ' (CryptoGames.FSAEAD.Costed.bt .ct) := fun iam =>
      .bind (Comp.query (I := I₀.withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
        (.caseOpt (.var .zero) (sIdeal (.fst (exprWk1 iam))) (.ret (.var .zero)))
    ∃ Benc : ℕ, ShieldLe Benc (encIdxSlotBudget (idOf := idOf) (w := w) capK uMax qR Bs128 Bs256 opW) ∧
      SlotHybCallOK (idOf := idOf) Af Wdf
        (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4))
        (dom := .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
          CryptoGames.FSAEAD.Thm5.Costed.hsTy)
        (fun (d : (Ty.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)).denote) s =>
          (d.1.1 ≤ maxWNat w ∧
           Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) d.1.2.1 ∧
           Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) d.1.2.2 ∧
           (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧
          (∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (s idx)))
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (Γ := []) ae G 1 1 mSlot sIdeal (some sEnc))
        (fun _ ct s' =>
          Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧
          (∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) (s' idx))) Benc := by
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  obtain ⟨Botcca, hBotcca_le, hOtcca⟩ := slotOtccaImpl_asym_sessOK_le
    (idOf := idOf) (capK := capK) (capQ := capK) le_rfl hBK hBK opW hHK hHK hS
  obtain ⟨Bideal, hBideal_le, hIdeal⟩ := sampleIdealComp_sessOK_le hBK opW hHK hS
  obtain ⟨BaeadE, hBaeadE_le, hAeadE⟩ := aeadREncExpr_sessOK_le
    (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf) (idOf := idOf) hBK opW hHK
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  let J := slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl
  let TblInv (v : ℕ) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) : Prop :=
    ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK v (maxWNat w) (tbl idx)
  have hTblMono : ∀ s, TblInv u s → TblInv (u + 1) s :=
    fun _ h idx => SaltSlotInv.mono le_rfl (Nat.le_succ u) le_rfl (h idx)
  let DomSrc : HybSrcTy ℓ Pt :=
    .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
      CryptoGames.FSAEAD.Thm5.Costed.hsTy
  let PDom : Env [.prod (.prod .nat (.prod fig8PubAdT PlainT)) (HybHsAtomTy ℓ Pt)] →
      (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop :=
    fun ρ s =>
      ((envHd ρ).1.1 ≤ maxWNat w ∧
       Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capK (maxWNat w)) (envHd ρ).1.2.1 ∧
       Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).1.2.2 ∧
       (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧
      TblInv u s
  have hIdS : SlotHybOK (idOf := idOf) (Γ := [DomSrc]) Af Wdf qImpl PDom
      (Comp.sample (I := slotHybIface ℓ Pt C encT) (Sum.inl ())
        (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero))))))
      (fun _ ct s' => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ TblInv (u + 1) s') Bideal :=
    hybSampIdeal_slot_hybOK (Γ := [DomSrc]) (P := PDom) (Pextra := TblInv (u + 1)) _ hIdeal
      (fun ρ s hp => by rw [env1_eta ρ]; exact ⟨⟨hp.1.1, hp.1.2.1⟩, hTblMono _ hp.2⟩) rfl
  have hQEnc : SlotHybOK (idOf := idOf) (Γ := [DomSrc]) Af Wdf qImpl PDom
      (Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc
        (.pair (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero)))))
          (.snd (.snd (.fst (.var .zero))))))
      (fun _ optCt s' => Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) optCt ∧ TblInv (u + 1) s')
      (Botcca .enc) := by
    refine hybOtccaEnc_slot_hybOK (Γ := [DomSrc]) (P := PDom) (qImpl := qImpl)
      (DomP := fun x s => slotOtccaAsymDomSat (ℓ := ℓ) (Pt := Pt) capK capK (maxWNat w) .enc x ∧ TblInv u s)
      (CodQ := fun optCt s' => Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) optCt ∧ TblInv (u + 1) s')
      _ ((hOtcca .enc nf u hu).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl) rfl ?_
    intro ρ s hp; rw [env1_eta ρ]; exact ⟨⟨⟨hp.1.1, hp.1.2.1⟩, hp.1.2.2.1⟩, hp.2⟩
  have hSEnc : SlotHybOK (idOf := idOf) (Γ := [DomSrc]) Af Wdf qImpl PDom
      (.bind (Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc
          (.pair (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero)))))
            (.snd (.snd (.fst (.var .zero))))))
        (.caseOpt (.var .zero)
          (Comp.sample (I := slotHybIface ℓ Pt C encT) (Sum.inl ())
            (.fst (exprWk1 (.pair (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero)))))
              (.snd (.snd (.fst (.var .zero))))))))
          (.ret (.var .zero))))
      (fun _ ct s' => Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capK) ct ∧ TblInv (u + 1) s')
      (Botcca .enc + Bideal) := by
    refine J.conseq (B := Botcca .enc + max Bideal 0) (J.bind hQEnc ?_)
      (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega)
    refine J.caseOpt_pure (.var .zero) rfl (Nat.two_pow_pos w) ?_ ?_
    · refine hybSampIdeal_slot_hybOK (Pextra := TblInv (u + 1)) _ hIdeal ?_ rfl
      intro ρ s hp
      rcases hp.1.1 with ⟨_, hP⟩
      rw [env2_eta ρ]
      exact ⟨⟨hP.1.1, hP.1.2.1⟩, hp.1.2.2⟩
    · refine J.ret_pure (.var .zero) rfl (Nat.two_pow_pos w) ?_
      intro ρ s hp
      rcases ρ with _ | ⟨ct, _ | ⟨oct, _ | ⟨d, _ | _⟩⟩⟩
      have hsat : Sat (aEnc ℓ Pt) (.opt wireSaltCtT) (wireSaltCtShp capK) oct := hp.1.2.1
      have hev : oct = some ct := hp.2
      rw [hev] at hsat
      exact ⟨hsat, hp.1.2.2⟩
  let sIdealS : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ' (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) Γ' (CryptoGames.FSAEAD.Costed.bt .ct) :=
    fun a => Comp.sample (I := slotHybIface ℓ Pt C encT) (Sum.inl ()) a
  let sEncS : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
      (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) Γ' (CryptoGames.FSAEAD.Costed.bt .ct) :=
    fun iam => .bind (Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
      (.caseOpt (.var .zero) (sIdealS (.fst (exprWk1 iam))) (.ret (.var .zero)))
  have hBody := encIdxBody_hyb_ok J h1w hmSlot1 (TblInv u) (TblInv (u + 1)) hTblMono sIdealS sEncS hIdS hSEnc hAeadE
  refine ⟨Botcca .enc + Bideal + BaeadE,
    ⟨Nat.add_le_add (Nat.add_le_add (hBotcca_le .enc) hBideal_le) hBaeadE_le⟩,
    fun Δ => (hBody Δ).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

/-- Unified `real`/`slot` `HybJudge` certificate for `decIdxBody`. -/
private theorem decIdxBody_hyb_ok
    {ι_src : Type} {W_src : OracleSpec.{0, 0} ι_src}
    {I_src : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W_src}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      I_src St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {capK capQ mSlot BsDec BaeadD : ℕ}
    (h1w : Fits w 1) (hmSlot1 : Fits w (mSlot + 1))
    (StIn StOut : St → Prop) (hStMono : ∀ s, StIn s → StOut s)
    (sDec : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) I_src Γ' (.opt (CryptoGames.FSAEAD.Costed.bt .msg)))
    (hSDec : OK
      (Γ := [.prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .ct))))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy])
      (fun (ρ : Env [.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)]) s =>
        ((Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) (envHd ρ).1.1 ∧
          (envHd ρ).1.2.1 ≤ maxWNat w ∧
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).1.2.2.1 ∧
          Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).1.2.2.2 ∧
          (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧
          StIn s))
      (sDec (.pair (.pair (.fst (.snd (.fst (.var .zero)))) (.fst (.snd (.snd (.fst (.var .zero))))))
        (.snd (.snd (.snd (.fst (.var .zero)))))))
      (fun _ op s' => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op ∧ StOut s') BsDec)
    (hAeadD : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod BV256 (.prod slotAdT wireSaltCtT)] =>
        Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) slotAdT (slotAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).2.2)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (aeadRDecExpr ℓ Pt C encT idOf)))
      (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op) BaeadD) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    CallBodyOK
      (dom := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .ct))))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy)
      (fun (d : (Ty.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)).denote) s =>
        (Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 ∧
         d.1.2.1 ≤ maxWNat w ∧
         Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.2.2.1 ∧
         Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) d.1.2.2.2 ∧
         (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧ StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (Γ := []) ae G 1 1 mSlot (some sDec))
      (fun _ op s' => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op ∧ StOut s')
      (max BsDec BaeadD) := by
  intro ae G
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let DomSrc : HybSrcTy ℓ Pt :=
    .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .ct))))
      CryptoGames.FSAEAD.Thm5.Costed.hsTy
  let DomAtom : Ty (atomicSig ℓ Pt) :=
    .prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)
  let PDom : DomAtom.denote → Prop := fun d =>
    Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 ∧
    d.1.2.1 ≤ maxWNat w ∧
    Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.2.2.1 ∧
    Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) d.1.2.2.2 ∧
    (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)
  let aeadDecArgSrc : Expr (HybSrcOps ℓ Pt C encT idOf)
      [CryptoGames.FSAEAD.Costed.bt .rs, DomSrc]
      (.prod (CryptoGames.FSAEAD.Costed.bt .rs)
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct))) :=
    .pair (.var .zero)
      (.pair (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
          (.fst (.snd (.snd (.fst (.var (.succ .zero)))))))
        (.snd (.snd (.snd (.fst (.var (.succ .zero)))))))
  have hRealArmE : HybExprOK (idOf := idOf) (Γ := [DomSrc]) Af Wdf (fun ρ : Env [DomAtom] => PDom (envHd ρ))
      (.caseOpt (.tget (CryptoGames.FSAEAD.Thm5.Costed.hsKeysT (.snd (.var .zero)))
          (.sub (.fst (.snd (.fst (.var .zero)))) (.nat 1)))
        .none (CryptoGames.FSAEAD.Thm5.Costed.aeadDecE ae G 1 1 aeadDecArgSrc))
      (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op) BaeadD := by
    dsimp only [HybExprOK]
    refine (SessOK.liftReE_caseOpt
      (Qe := fun (ρ : Env [DomAtom]) ok => (envHd ρ).2.2.2.1.2 ((envHd ρ).1.2.1 - 1) = ok)
      (Q := fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op)
      _ .none _
      (SessOK.liftRe_ret_pure _ rfl h1w fun ρ _ _ => by rw [env1_eta ρ]; rfl)
      (SessOK.liftRe_ret_pure (.none : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [DomAtom] (.opt PlainT))
        rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      (SessOK.liftPureOp M (Γ := [CryptoGames.FSAEAD.Costed.bt .rs, DomSrc]) (.inr .dec) aeadDecArgSrc hAeadD
        (SessOK.liftRe_ret_pure (liftFsExpr (compilePureExpr M aeadDecArgSrc)) rfl (Nat.two_pow_pos w)
          fun ρ hp _ => by
            have hmk := hp.1.2.2.2.2 _ _ hp.2
            rw [env2_eta ρ]
            exact ⟨hmk, ⟨hp.1.2.1, hp.1.2.2.1⟩, hp.1.2.2.2.1⟩)
        (fun _ _ y _ _ hy => hy) (Nat.zero_add BaeadD).le)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine J.toCallBodyOK (J.conseq (B := max (max 0 (max BsDec BaeadD)) 0)
    ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega))
  refine J.caseOpt_pure (.fst (.fst (.var .zero))) rfl (Nat.two_pow_pos w) ?_ ?_
  · refine J.ite_pure _ ?_ (Nat.two_pow_pos w)
      (J.ret_pure .none rfl (Nat.two_pow_pos w) fun _ _ hp => ⟨trivial, hStMono _ hp.1.1.2⟩) ?_
    · rfl
    refine J.ite_noOps _ ?_ ?_
      (J.conseq hSDec (fun _ _ h => h.1.1.1) (fun _ _ _ _ _ h => h) le_rfl) ?_
    · rfl
    · intro ρ _ _ _
      exact ⟨⟨trivial, ⟨lt_of_le_of_lt (Nat.le_succ mSlot) hmSlot1, h1w, hmSlot1⟩⟩,
        RouterQuerySessOKAsym.exprFitsW_of_pureBoundE _
          (pureBoundE_liftFsExpr_compilePureExpr M _ rfl) (Nat.two_pow_pos w) ρ⟩
    exact J.ret_expr _ hRealArmE (fun _ _ h => h.1.1.1.1) (fun _ _ _ h hq => ⟨hq, hStMono _ h.1.1.1.2⟩)
  · exact J.ret_pure (.some (.var .zero)) rfl (Nat.two_pow_pos w) fun ρ s hp => by
      rcases ρ with _ | ⟨m, _ | ⟨d, _ | _⟩⟩
      have hsat : Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 := hp.1.1.1
      have hev : d.1.1 = some m := hp.2
      rw [hev] at hsat
      exact ⟨hsat, hStMono _ hp.1.2⟩

theorem decIdxBody_of_kd_real_sessOK_le {capK capQ mSlot uMax qR j Bkd : ℕ}
    (hKQ : capK ≤ capQ) (hmSlot1 : Fits w (mSlot + 1))
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHQ : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capQ (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hKd : AeadKDecSessOK idOf (fsaeadHeaderIface ℓ Pt) hw0 Af Wdf capK capQ Bkd) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    ∃ Bdec : ℕ, ShieldLe Bdec (aeadRDecOfKdBudget (w := w) capQ Bkd opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT)))
            (HybHsAtomTy ℓ Pt)] =>
          Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) (envHd ρ).1.1 ∧
          (envHd ρ).1.2.1 ≤ maxWNat w ∧
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).1.2.2.1 ∧
          Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).1.2.2.2 ∧
          (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (liftFsCoinComp (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
            (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (Γ := []) ae G 1 1
              mSlot (some (fun _ => .ret .none))))))
        (fun _ op => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op) Bdec := by
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  obtain ⟨BaeadD, hBaeadD_le, hAeadD⟩ := SessOK.shieldB
    (aeadRDecExpr_of_kd_sessOK (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf)
      (idOf := idOf) hKQ hBK hBQ opW hHQ hKd)
  let J := realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf)
  have hBody := decIdxBody_hyb_ok J h1w hmSlot1 (fun _ => True) (fun _ => True) (fun _ h => h)
    (fun _ => .ret .none)
    (J.ret_pure .none rfl (Nat.two_pow_pos w) fun _ _ _ => ⟨trivial, trivial⟩) hAeadD
  refine ⟨BaeadD, hBaeadD_le,
    SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) (by omega)⟩

theorem decIdxBody_of_kd_slot_substOK_le
    {capK capQ u mSlot uMax qR j Bbool Bs128 Bs256 Bkd : ℕ} (nf : Bool)
    (hKQ : capK ≤ capQ) (hu : u ≤ uMax) (hmSlot1 : Fits w (mSlot + 1))
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (hBQ : FsMultiRouterBudget w capQ uMax ℓ qR j)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hHK : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capK (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hHQ : (RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) capQ (maxWNat w) opW).Sound
      (fsaeadHeaderIface ℓ Pt) hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (hKd : AeadKDecSessOK idOf (fsaeadHeaderIface ℓ Pt) hw0 Af Wdf capK capQ Bkd) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    let I₀ := CryptoGames.OTCCA.Costed.otccaIface
      (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .msg)
      (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    let sDec : ∀ {Γ'},
        Expr _ Γ' (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .ct)) →
        Comp _ (I₀.withSamp _) Γ' (.opt (CryptoGames.FSAEAD.Costed.bt .msg)) := fun iae =>
      Comp.query (I := I₀.withSamp _) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
    ∃ Bdec : ℕ, ShieldLe Bdec (decIdxSlotOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW) ∧
      SlotHybCallOK (idOf := idOf) Af Wdf
        (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4))
        (dom := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
          (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .ct))))
          CryptoGames.FSAEAD.Thm5.Costed.hsTy)
        (fun (d : (Ty.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)).denote) s =>
          (Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 ∧
           d.1.2.1 ≤ maxWNat w ∧
           Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.2.2.1 ∧
           Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) d.1.2.2.2 ∧
           (∀ idx mk, d.2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧
          (∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK u (maxWNat w) (s idx)))
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (Γ := []) ae G 1 1 mSlot (some sDec))
        (fun _ op s' =>
          Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op ∧
          (∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) (s' idx))) Bdec := by
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  obtain ⟨Botcca, hBotcca_le, hOtcca⟩ := slotOtccaImpl_of_kd_sessOK_le
    (idOf := idOf) (capK := capK) (capQ := capQ) hKQ hBK hBQ opW hHK hHQ hS hKd
  obtain ⟨BaeadD, hBaeadD_le, hAeadD⟩ := SessOK.shieldB
    (aeadRDecExpr_of_kd_sessOK (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf)
      (idOf := idOf) hKQ hBK hBQ opW hHQ hKd)
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  let J := slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl
  let TblInv (v : ℕ) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) : Prop :=
    ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK v (maxWNat w) (tbl idx)
  have hTblMono : ∀ s, TblInv u s → TblInv (u + 1) s :=
    fun _ h idx => SaltSlotInv.mono le_rfl (Nat.le_succ u) le_rfl (h idx)
  let DomSrc : HybSrcTy ℓ Pt :=
    .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .ct))))
      CryptoGames.FSAEAD.Thm5.Costed.hsTy
  let PDom : Env [.prod (.prod (.opt PlainT) (.prod .nat (.prod fig8PubAdT wireSaltCtT))) (HybHsAtomTy ℓ Pt)] →
      (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote → Prop :=
    fun ρ s =>
      (Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) (envHd ρ).1.1 ∧
       (envHd ρ).1.2.1 ≤ maxWNat w ∧
       Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).1.2.2.1 ∧
       Sat (aEnc ℓ Pt) wireSaltCtT (wireSaltCtShp capQ) (envHd ρ).1.2.2.2 ∧
       (∀ idx mk, (envHd ρ).2.2.2.1.2 idx = some mk → Sat (aEnc ℓ Pt) BV256 (capK + 2, capK) mk)) ∧
      TblInv u s
  have hSDec : SlotHybOK (idOf := idOf) (Γ := [DomSrc]) Af Wdf qImpl PDom
      (Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.dec
        (.pair (.pair (.fst (.snd (.fst (.var .zero)))) (.fst (.snd (.snd (.fst (.var .zero))))))
          (.snd (.snd (.snd (.fst (.var .zero)))))))
      (fun _ op s' => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op ∧ TblInv (u + 1) s') (Botcca .dec) := by
    refine hybOtccaDec_slot_hybOK (Γ := [DomSrc]) (P := PDom) (qImpl := qImpl)
      (DomP := fun x s => slotOtccaAsymDomSat (ℓ := ℓ) (Pt := Pt) capK capQ (maxWNat w) .dec x ∧ TblInv u s)
      (CodQ := fun op s' => Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) op ∧ TblInv (u + 1) s')
      _ ((hOtcca .dec nf u hu).conseq (fun _ h => h) (fun _ _ _ h => h) le_rfl) rfl ?_
    intro ρ s hp; rw [env1_eta ρ]; exact ⟨⟨⟨hp.1.2.1, hp.1.2.2.1⟩, hp.1.2.2.2.1⟩, hp.2⟩
  have hBody := decIdxBody_hyb_ok J h1w hmSlot1 (TblInv u) (TblInv (u + 1)) hTblMono
    (fun iae => Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.dec iae)
    hSDec hAeadD
  refine ⟨max (Botcca .dec) BaeadD,
    ⟨Nat.max_le.mpr ⟨(hBotcca_le .dec).trans (Nat.le_max_left _ _),
      hBaeadD_le.out.trans (Nat.le_max_right _ _)⟩⟩, hBody⟩

end

end HybMonadicSubroutines

end Computational.Proofs.WordRAM.Session.RouterQuerySessOKEncDec
