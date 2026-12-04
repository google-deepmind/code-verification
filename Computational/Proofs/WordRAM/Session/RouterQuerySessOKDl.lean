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
import Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge

public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKEncDec  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKReceive  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKTrCh  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates

/-!
# SR-10 Router Query Certificates — `RouterQuerySessOKDl`

**Not trusted.** §3B 1-Stage `realDlStep`, `slotDlStep`, `realIjStep`, & `slotIjStep`
(Asymmetric `(capK, capQ)`), unified over `AutoSessRestHybJudge.HybJudge`.
-/

public section

set_option autoImplicit false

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
open ReductionDsl (Comp Env Expr Iface Ops PlainT Sig Ty Var atomicFig8Ops atomicFsOps
  atomicSessionOps atomicSig fig8PubAdT fsRrT fsaeadHeaderIface lctT unifSamplers)

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOKDl

open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy multiMacroBundle
  prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compilePureExpr mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadRDecExpr aeadREncExpr chainGenExpr
  clampedProtoSignalCodec eqPlainExpr sampleIdealComp)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (hybSessStTy liftFsExpr renId1
  saltSlotStAtomTy slotOtccaImpl slotSessStTy)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessRestHybJudge (HybExprOK HybJudge
  realHybJudge slotHybIface slotHybJudge)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReExprSOK (aWorkL)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget HybSessInv
  RouterHooks SaltSlotInv SlotSessInv eqPlainExpr_sessOK fig8PubAdShp hybRecShp maxWNat
  wireSaltCtShp SessOK.liftReE_letE SessOK.liftReE_renameM)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (BaseSampBounds SessOK.liftPureOp
  SessOK.liftReE_and SessOK.liftReE_iteU SessOK.liftReE_not liftFsExpr_renameM)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (AeadKDecSessOK HybHsAtomTy
  HybRecAtomTy SessOK.liftRe_ret_pure SessOK.shieldB ShieldLe anyInTransitAsymBudget
  anyInTransitBody_asym_sessOK findInTransitAsymBudget findInTransitBody_asym_sessOK hybHsShp
  removeFromTransitBody_sessOK sat_hybHsShp_of_inv)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst (SessOK.liftCallE
  compilePureExpr_renameM_eq)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen (HybSessInv.mono HybSrcOps
  HybSrcTy SessOK.liftRe_ret_noOps env_cons_eta multiMacroBundle_noMLoops)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKEncDec (env1_eta env2_eta env3_eta
  env4_eta)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKReceive (receiveBody_of_kd_real_sessOK_le
  receiveBody_of_kd_slot_substOK_le receiveRealOfKdBudget receiveSlotOfKdBudget)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKTrCh (hybSessInv_of_flags_recvIdx
  liftRealHybStep_call0 liftSlotHybStep_call0)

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

/-! #### 3. `realDlStep`, `slotDlStep`, `realIjStep`, & `slotIjStep` (Asymmetric `(capK, capQ)`) -/

/-- Closed `0 * capQ` budget for `eqPlainExpr` (`PlainT × PlainT → Bool`) at `capK`. -/
@[expose] def eqPlainBudget (capK : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  aWorkL w (RouterHooks capK (maxWNat w) opW)
    (.cons ((capK + 2, capK), (capK + 2, capK)) .nil)
    (liftFsExpr (eqPlainExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))

/-- Closed `Bkd`-parameterized budget for `realDlStep`. -/
@[expose] def realDlStepOfKdBudget (capK capQ uMax qR Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  findInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW +
    receiveRealOfKdBudget (w := w) capK capQ Bs256 Bkd opW +
    eqPlainBudget (w := w) capK opW

/-- Closed `Bkd`-parameterized budget for `slotDlStep`. -/
@[expose] def slotDlStepOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  findInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW +
    receiveSlotOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW +
    eqPlainBudget (w := w) capK opW

/-- Closed `Bkd`-parameterized budget for `realIjStep`. -/
@[expose] def realIjStepOfKdBudget (capK capQ uMax qR Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  anyInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW +
    receiveRealOfKdBudget (w := w) capK capQ Bs256 Bkd opW

/-- Closed `Bkd`-parameterized budget for `slotIjStep`. -/
@[expose] def slotIjStepOfKdBudget (capK capQ uMax qR Bs128 Bs256 Bkd : ℕ)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) : ℕ :=
  anyInTransitAsymBudget (idOf := idOf) (w := w) capK capQ uMax qR opW +
    receiveSlotOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW

private theorem liftCallE_dep
    {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec.{0, 0} ι₁}
    {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂)
    {Γ : List (Ty S₁)} {dom cod : Ty S₁}
    (arg : Expr O₁ Γ dom) (body : Expr O₁ (dom :: Γ) cod) (body0 : Expr O₁ [dom] cod)
    (hbody : body = body0.renameM renId1)
    {P : Env (mapPureCtx M.baseTy Γ) → Prop}
    {Qa : Env (mapPureCtx M.baseTy Γ) → (mapTy M.baseTy dom).denote → Prop}
    {Pm : Env [mapTy M.baseTy dom] → Prop}
    {Qm : Env [mapTy M.baseTy dom] → (mapTy M.baseTy cod).denote → Prop}
    {Q : Env (mapPureCtx M.baseTy Γ) → (mapTy M.baseTy cod).denote → Prop}
    {Ba Bm B : ℕ}
    (hm : SessOK w (aEnc ℓ Pt) Af Wdf Pm
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (compilePureExpr M body0)))
      Qm Bm)
    (ha : SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (compilePureExpr M arg)))
      Qa Ba)
    (hpre : ∀ ρ x, P ρ → Qa ρ x → Pm (.cons x .nil))
    (hpost : ∀ ρ x y, P ρ → Qa ρ x → Qm (.cons x .nil) y → Q ρ y)
    (hB : Ba + Bm ≤ B) :
    SessOK w (aEnc ℓ Pt) Af Wdf P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (compilePureExpr M (.letE arg body))))
      Q B := by
  have heq : liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureExpr M (.letE arg body)) =
      .letE (liftFsExpr (compilePureExpr M arg))
        ((liftFsExpr (compilePureExpr M body0)).renameM renId1) := by
    subst hbody
    change Expr.letE _ (liftFsExpr (compilePureExpr M (body0.renameM renId1))) = _
    rw [compilePureExpr_renameM_eq M renId1 renId1
      (fun _ v => by cases v with | zero => rfl | succ w => cases w) body0,
      liftFsExpr_renameM]
  rw [heq]
  exact (SessOK.liftReE_letE _ _ ha
    (SessOK.liftReE_renameM _ hm
      (fun ρ' hp hρ' => by
        have hfit0 : ValFitsW w (aEnc ℓ Pt) (mapTy M.baseTy dom) (envHd ρ') := by
          rw [env_cons_eta ρ'] at hρ'; exact hρ'.1
        exact ⟨.cons (envHd ρ') .nil, hpre (envTl ρ') (envHd ρ') hp.1 hp.2, ⟨hfit0, trivial⟩,
          (fun _ v => by cases v with | zero => rw [env_cons_eta ρ']; rfl | succ w0 => cases w0),
          fun y hy => hpost (envTl ρ') (envHd ρ') y hp.1 hp.2 hy⟩))).conseq
    (fun _ h => h) (fun _ _ _ h => h) hB

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sat_dl_outOpt_eval {lim capK : ℕ}
    {O : Ops (atomicSig ℓ Pt)} {Δ : List (Ty (atomicSig ℓ Pt))}
    (ei : Expr O Δ .nat) (eb : Expr O Δ .bool) (em : Expr O Δ PlainT) (ρ : Env Δ)
    (hi : ei.eval ρ ≤ lim)
    (hm : Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (em.eval ρ)) :
    Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), (lim, (capK + 2, capK)))
      ((Expr.some (.inr (.pair ei (.ite eb .none (.some em))))).eval ρ) := by
  dsimp only [Expr.eval]; refine ⟨hi, ?_⟩
  cases eb.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte, Sat]
  exact hm

private abbrev DlDomSrc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] : HybSrcTy ℓ Pt :=
  .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))
    CryptoGames.FSAEAD.Thm5.Costed.stTy

private abbrev DlOutRcvSrc (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] : HybSrcTy ℓ Pt :=
  .prod (.opt (.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg)))
    CryptoGames.FSAEAD.Thm5.Costed.stTy

section
attribute [local irreducible] aeadREncExpr aeadRDecExpr eqPlainExpr chainGenExpr sampleIdealComp
  slotOtccaImpl

/-- Shared `HybExprOK` for `metaUpd` (`hsB, hsLastSent, hsCorrAt, maxNatE (hsRecvIdx st') i'`),
parameterized by trailing context `Γ_rest` so both `deliverBody` and `injectBody` reuse it once. -/
private theorem metaSome_hybExprOK {lim : ℕ} {Γ_rest : List (HybSrcTy ℓ Pt)}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt))
      (.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg) :: DlOutRcvSrc ℓ Pt :: Γ_rest)) → Prop}
    (h1w : Fits w 1) (hlim1Fit : Fits w (lim + 1))
    (hhi' : ∀ ρ, P ρ → (envHd ρ).1 ≤ lim)
    (hhr' : ∀ ρ, P ρ → (envHd (envTl ρ)).2.1.1.1.2.2 ≤ lim) :
    let i' : Expr (HybSrcOps ℓ Pt C encT idOf)
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg) :: DlOutRcvSrc ℓ Pt :: Γ_rest) .nat :=
      .fst (.var .zero)
    let st' : Expr (HybSrcOps ℓ Pt C encT idOf)
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg) :: DlOutRcvSrc ℓ Pt :: Γ_rest)
        CryptoGames.FSAEAD.Thm5.Costed.hsTy :=
      .fst (.snd (.var (.succ .zero)))
    HybExprOK (idOf := idOf) Af Wdf P
      (.pair (.pair (CryptoGames.FSAEAD.Thm5.Costed.hsB st') (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent st'))
        (.pair (CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt st')
          (CryptoGames.FSAEAD.Thm5.Costed.maxNatE (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx st') i')))
      (fun ρ m =>
        m.1 = (envHd (envTl ρ)).2.1.1.1.1 ∧
        m.2.1 = (envHd (envTl ρ)).2.1.1.1.2.1 ∧
        m.2.2 ≤ lim) 0 := by
  have hMax : HybExprOK (idOf := idOf) Af Wdf P
      (CryptoGames.FSAEAD.Thm5.Costed.maxNatE
        (Γ := .prod .nat (CryptoGames.FSAEAD.Costed.bt .msg) :: DlOutRcvSrc ℓ Pt :: Γ_rest)
        (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx (.fst (.snd (.var (.succ .zero)))))
        (.fst (.var .zero)))
      (fun _ n => n ≤ lim) 0 := by
    apply SessOK.liftRe_ret_noOps
    · rfl
    · intro ρ hp _
      have hi1Fit : (envHd ρ).1 + 1 < 2 ^ w := lt_of_le_of_lt (Nat.add_le_add_right (hhi' ρ hp) 1) hlim1Fit
      rcases ρ with _ | ⟨_, _ | ⟨_, rest⟩⟩
      refine ⟨⟨trivial, ⟨trivial, h1w, hi1Fit⟩⟩, ?_⟩; split_ifs <;> exact trivial
    · intro ρ hp _
      have hi' := hhi' ρ hp; have hr' := hhr' ρ hp
      rcases ρ with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
      dsimp only [envTl, envHd] at hi' hr'
      change (if _ = true then x0.1 else x1.2.1.1.1.2.2) ≤ lim
      split_ifs <;> assumption
  let Δ := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt))
    (.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg) :: DlOutRcvSrc ℓ Pt :: Γ_rest)
  exact (SessOK.liftReE_pair _ _
    (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (Q := fun (ρ : Env Δ) m1 => m1 = (envHd (envTl ρ)).2.1.1.1.1)
      (fun ρ _ _ => by dsimp only [Δ] at ρ; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl))
    ((SessOK.liftReE_pair _ _
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (Q := fun (ρ : Env Δ) c => c = (envHd (envTl ρ)).2.1.1.1.2.1)
        (fun ρ _ _ => by dsimp only [Δ] at ρ; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl))
      hMax).conseq (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero 0).le)).conseq
    (B' := 0) (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2⟩) (Nat.add_zero 0).le

/-- Shared `HybExprOK` for `deliverBody`'s `optRes = none` return expression. -/
private theorem dlNone_hybExprOK {capK u : ℕ}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt))
      [DlOutRcvSrc ℓ Pt, CryptoGames.FSAEAD.Thm5.Costed.recTy, DlDomSrc ℓ Pt]) → Prop}
    (h2w : Fits w 2) (hMfjFit : Fits w maxForwardJumps)
    (hMfj2Fit : u * (maxForwardJumps + 1) + maxForwardJumps + 2 < 2 ^ w)
    (hr : ∀ ρ, P ρ → (envHd (envTl (envTl ρ))).2.1.1.1.2.2 ≤ u * (maxForwardJumps + 1))
    (hinv : ∀ ρ, P ρ → HybSessInv capK (u + 1) (maxWNat w) (envHd ρ).2) :
    let st' := Expr.fst (.snd (.var (.zero : Var [DlOutRcvSrc ℓ Pt, CryptoGames.FSAEAD.Thm5.Costed.recTy, DlDomSrc ℓ Pt] _)))
    let rIdx := CryptoGames.FSAEAD.Thm5.Costed.recIdx (.var (.succ .zero))
    let st := Expr.fst (.snd (.var (.succ (.succ .zero))))
    let mustBe := Expr.and (.not (CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE st rIdx))
      (.lt rIdx (.add (.add (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx st) (.nat maxForwardJumps)) (.nat 2)))
    let hsNone := CryptoGames.FSAEAD.Thm5.Costed.mkHS
      (CryptoGames.FSAEAD.Thm5.Costed.hsB st') (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt st') (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsEnded st')
      (CryptoGames.FSAEAD.Thm5.Costed.orE (CryptoGames.FSAEAD.Thm5.Costed.hsWin st') mustBe)
      (CryptoGames.FSAEAD.Thm5.Costed.hsLf st') (CryptoGames.FSAEAD.Thm5.Costed.hsInTransit st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsChalls st') (CryptoGames.FSAEAD.Thm5.Costed.hsNKeys st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsKeysT st') (CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsSkipped st')
    HybExprOK (idOf := idOf) Af Wdf
      (t := .prod (.opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) P
      (.pair (.some (.inl .unit)) (.pair hsNone (.snd (.snd (.var .zero)))))
      (fun _ rs =>
        Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
        HybSessInv capK (u + 1) (maxWNat w) rs.2) 0 := by
  let Δ3 := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt))
    [DlOutRcvSrc ℓ Pt, CryptoGames.FSAEAD.Thm5.Costed.recTy, DlDomSrc ℓ Pt]
  have hMustNone : HybExprOK (idOf := idOf) Af Wdf P
      (CryptoGames.FSAEAD.Thm5.Costed.orE
        (Γ := [DlOutRcvSrc ℓ Pt, CryptoGames.FSAEAD.Thm5.Costed.recTy, DlDomSrc ℓ Pt])
        (CryptoGames.FSAEAD.Thm5.Costed.hsWin (.fst (.snd (.var .zero))))
        (.and (.not (CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE
            (.fst (.snd (.var (.succ (.succ .zero)))))
            (CryptoGames.FSAEAD.Thm5.Costed.recIdx (.var (.succ .zero)))))
          (.lt (CryptoGames.FSAEAD.Thm5.Costed.recIdx (.var (.succ .zero)))
            (.add (.add (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx
                (.fst (.snd (.var (.succ (.succ .zero)))))) (.nat maxForwardJumps)) (.nat 2)))))
      (fun _ _ => True) 0 :=
    (SessOK.liftReE_iteU (Qc := fun _ _ => True) (Q := fun _ _ => True) _ _ _
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      ((SessOK.liftReE_and (Qa := fun _ _ => True) (Qb := fun _ _ => True) _ _
        (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
        (SessOK.liftRe_ret_noOps (P := P) (Q := fun _ _ => True) rfl
          (fun (ρ : Env Δ3) hp _ => by
            have hfit2 : (envHd (envTl (envTl ρ))).2.1.1.1.2.2 + maxForwardJumps + 2 < 2 ^ w :=
              lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (hr ρ hp) maxForwardJumps) 2) hMfj2Fit
            have hfit1 : (envHd (envTl (envTl ρ))).2.1.1.1.2.2 + maxForwardJumps < 2 ^ w :=
              lt_of_le_of_lt (Nat.le_add_right _ 2) hfit2
            dsimp only [Δ3] at ρ; rw [env3_eta ρ]; exact ⟨trivial, ⟨⟨trivial, hMfjFit, hfit1⟩, h2w, hfit2⟩⟩)
          fun _ _ _ => trivial)).conseq
        (B' := 0) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero 0).le)).conseq
      (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hHsNone : HybExprOK (idOf := idOf) Af Wdf P
      (let st' := Expr.fst (.snd (.var (.zero : Var [DlOutRcvSrc ℓ Pt, CryptoGames.FSAEAD.Thm5.Costed.recTy, DlDomSrc ℓ Pt] _)))
       let rIdx := CryptoGames.FSAEAD.Thm5.Costed.recIdx (.var (.succ .zero))
       let st := Expr.fst (.snd (.var (.succ (.succ .zero))))
       let mustBe := Expr.and (.not (CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE st rIdx))
         (.lt rIdx (.add (.add (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx st) (.nat maxForwardJumps)) (.nat 2)))
       CryptoGames.FSAEAD.Thm5.Costed.mkHS
         (CryptoGames.FSAEAD.Thm5.Costed.hsB st') (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent st')
         (CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt st') (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx st')
         (CryptoGames.FSAEAD.Thm5.Costed.hsEnded st')
         (CryptoGames.FSAEAD.Thm5.Costed.orE (CryptoGames.FSAEAD.Thm5.Costed.hsWin st') mustBe)
         (CryptoGames.FSAEAD.Thm5.Costed.hsLf st') (CryptoGames.FSAEAD.Thm5.Costed.hsInTransit st')
         (CryptoGames.FSAEAD.Thm5.Costed.hsChalls st') (CryptoGames.FSAEAD.Thm5.Costed.hsNKeys st')
         (CryptoGames.FSAEAD.Thm5.Costed.hsKeysT st') (CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey st')
         (CryptoGames.FSAEAD.Thm5.Costed.hsSkipped st'))
      (fun ρ hs' => HybSessInv capK (u + 1) (maxWNat w) (hs', (envHd ρ).2.2)) 0 :=
    (SessOK.liftReE_pair _ _
      ((SessOK.liftReE_pair _ _
        (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
          (Q := fun (ρ : Env Δ3) m => m = (envHd ρ).2.1.1.1) (fun ρ _ _ => by rw [env3_eta ρ]; rfl))
        ((SessOK.liftReE_pair _ _
          (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)
          ((SessOK.liftReE_pair _ _ hMustNone
            (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)).conseq
            (B' := 0) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero 0).le)).conseq
          (B' := 0) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero 0).le)).conseq
        (B' := 0) (fun _ h => h) (fun _ _ _ h => h.1) (Nat.add_zero 0).le)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (Q := fun (ρ : Env Δ3) r => r = (envHd ρ).2.1.2) (fun ρ _ _ => by rw [env3_eta ρ]; rfl))).conseq
      (B' := 0) (fun _ h => h)
      (fun ρ p hp hpq => by
        have hinv' := hinv ρ hp
        rcases p with ⟨⟨m0, ⟨en0, wn0, lf0⟩⟩, rest0⟩
        rcases hpq with ⟨rfl, rfl⟩
        exact hybSessInv_of_flags_recvIdx hinv' hinv'.2.2.1)
      (Nat.add_zero 0).le
  exact (SessOK.liftReE_pair _ _
    (SessOK.liftRe_ret_pure (t := .opt (fsRrT PlainT)) (.some (.inl .unit)) rfl (Nat.two_pow_pos w)
      (Q := fun _ y => Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) y)
      fun _ _ _ => by dsimp only [Expr.eval, Sat])
    ((SessOK.liftReE_pair _ _ hHsNone
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (Q := fun (ρ : Env Δ3) sl => sl = (envHd ρ).2.2) (fun ρ _ _ => by dsimp only [Δ3] at ρ; rw [env3_eta ρ]; rfl))).conseq
      (B' := 0) (fun _ h => h)
      (Q' := fun _ (s'' : (hybSessStTy ℓ Pt).denote) => HybSessInv capK (u + 1) (maxWNat w) s'')
      (fun _ p _ hpq => by rcases p with ⟨_, _⟩; rcases hpq with ⟨h1, rfl⟩; exact h1)
      (Nat.add_zero 0).le)).conseq
    (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero 0).le

/-- Shared `HybExprOK` for `deliverBody`'s `optRes = some (i', m')` return expression. -/
private theorem dlSome_hybExprOK {capK u qR BeqM : ℕ}
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt))
      [.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg), DlOutRcvSrc ℓ Pt,
       CryptoGames.FSAEAD.Thm5.Costed.recTy, DlDomSrc ℓ Pt]) → Prop}
    (hqSimFit : Fits w (2 * qR + 4))
    (h1w : Fits w 1) (h2w : Fits w 2) (hMfjFit : Fits w maxForwardJumps)
    (hMfj2Fit : u * (maxForwardJumps + 1) + maxForwardJumps + 2 < 2 ^ w)
    (hlim1Fit : Fits w ((u + 1) * (maxForwardJumps + 1) + 1))
    (hr : ∀ ρ, P ρ → (envHd (envTl (envTl (envTl ρ)))).2.1.1.1.2.2 ≤ u * (maxForwardJumps + 1))
    (hrm : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd (envTl (envTl ρ))).2.2.1)
    (hpm : ∀ ρ, P ρ → (envHd ρ).1 ≤ (u + 1) * (maxForwardJumps + 1) ∧ Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2)
    (hinv : ∀ ρ, P ρ → HybSessInv capK (u + 1) (maxWNat w) (envHd (envTl ρ)).2)
    (hEqM0 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod PlainT PlainT] =>
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).opMacro (.inr .eqM))))
      (fun _ _ => True) BeqM)
    (hRem0 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun _ : Env [.prod (HybHsAtomTy ℓ Pt) .nat] => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody (Γ := []) (2 * qR + 4)))))
      (fun ρ0 hs' => ∀ sl,
        HybSessInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) ((envHd ρ0).1, sl) →
        HybSessInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) (hs', sl)) 0) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    let qSim := 2 * qR + 4
    let Γ4 := [.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg), DlOutRcvSrc ℓ Pt,
      CryptoGames.FSAEAD.Thm5.Costed.recTy, DlDomSrc ℓ Pt]
    let i' : Expr (HybSrcOps ℓ Pt C encT idOf) Γ4 .nat := .fst (.var .zero)
    let m' : Expr (HybSrcOps ℓ Pt C encT idOf) Γ4 (CryptoGames.FSAEAD.Costed.bt .msg) := .snd (.var .zero)
    let st' : Expr (HybSrcOps ℓ Pt C encT idOf) Γ4 CryptoGames.FSAEAD.Thm5.Costed.hsTy := .fst (.snd (.var (.succ .zero)))
    let rIdx : Expr (HybSrcOps ℓ Pt C encT idOf) Γ4 .nat := CryptoGames.FSAEAD.Thm5.Costed.recIdx (.var (.succ (.succ .zero)))
    let st : Expr (HybSrcOps ℓ Pt C encT idOf) Γ4 CryptoGames.FSAEAD.Thm5.Costed.hsTy := .fst (.snd (.var (.succ (.succ (.succ .zero)))))
    let mustBe := Expr.and (.not (CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE st rIdx))
      (.lt rIdx (.add (.add (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx st) (.nat maxForwardJumps)) (.nat 2)))
    let eqMArg := Expr.pair m' (CryptoGames.FSAEAD.Thm5.Costed.recMsg (.var (.succ (.succ .zero))))
    let incorr := Expr.and mustBe
      (CryptoGames.FSAEAD.Thm5.Costed.orE (.not (.eqN i' rIdx)) (.not (CryptoGames.FSAEAD.Thm5.Costed.eqME ae G 1 1 eqMArg)))
    let outOpt : Expr (HybSrcOps ℓ Pt C encT idOf) Γ4
        (.opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg))) :=
      Expr.some (.inr (.pair i'
        (.ite (CryptoGames.FSAEAD.Thm5.Costed.callE (.pair st rIdx) (CryptoGames.FSAEAD.Thm5.Costed.challsContainsBody qSim))
          .none (.some m'))))
    let stUpd := CryptoGames.FSAEAD.Thm5.Costed.mkHS
      (CryptoGames.FSAEAD.Thm5.Costed.hsB st') (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt st') (CryptoGames.FSAEAD.Thm5.Costed.maxNatE (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx st') i')
      (CryptoGames.FSAEAD.Thm5.Costed.hsEnded st') (CryptoGames.FSAEAD.Thm5.Costed.orE (CryptoGames.FSAEAD.Thm5.Costed.hsWin st') incorr)
      (CryptoGames.FSAEAD.Thm5.Costed.hsLf st') (CryptoGames.FSAEAD.Thm5.Costed.hsInTransit st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsChalls st') (CryptoGames.FSAEAD.Thm5.Costed.hsNKeys st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsKeysT st') (CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsSkipped st')
    HybExprOK (idOf := idOf) Af Wdf P
      (.pair outOpt (.pair (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitE qSim stUpd rIdx) (.snd (.snd (.var (.succ .zero))))))
      (fun _ rs =>
        Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
        HybSessInv capK (u + 1) (maxWNat w) rs.2) BeqM := by
  intro ae G qSim Γ4 i' m' st' rIdx st mustBe eqMArg incorr outOpt stUpd
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let Δ4 := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ4
  have hLhs : HybExprOK (idOf := idOf) Af Wdf P outOpt
      (fun _ y => Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) y) 0 :=
    SessOK.liftRe_ret_noOps (P := P) rfl
      (fun ρ _ _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩
        refine ⟨trivial, ⟨⟨trivial, trivial⟩, hqSimFit, trivial, fun _ _ => ⟨trivial, trivial⟩⟩, ?_⟩
        split_ifs <;> exact trivial)
      (fun ρ hp _ => sat_dl_outOpt_eval (.fst (.var .zero)) _ (.snd (.var .zero)) ρ
        (by have h := (hpm ρ hp).1; rcases ρ with _ | ⟨_, _⟩; exact h)
        (by have h := (hpm ρ hp).2; rcases ρ with _ | ⟨_, _⟩; exact h))
  have hMeta := metaSome_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf)
    (Γ_rest := [CryptoGames.FSAEAD.Thm5.Costed.recTy, DlDomSrc ℓ Pt]) (P := P) h1w hlim1Fit
    (fun ρ hp => (hpm ρ hp).1) (fun ρ hp => (hinv ρ hp).2.2.1)
  have hEqM : HybExprOK (idOf := idOf) Af Wdf P (CryptoGames.FSAEAD.Thm5.Costed.eqME ae G 1 1 eqMArg) (fun _ _ => True) BeqM :=
    SessOK.liftPureOp M (Γ := Γ4) (.inr .eqM) eqMArg hEqM0
      (SessOK.liftRe_ret_pure (liftFsExpr (compilePureExpr M eqMArg)) rfl (Nat.two_pow_pos w)
        fun ρ hp _ => by have h1 := (hpm ρ hp).2; have h2 := hrm ρ hp; rw [env4_eta ρ]; exact ⟨h1, h2⟩)
      (fun _ _ _ _ _ _ => trivial) (Nat.zero_add BeqM).le
  have hMust : HybExprOK (idOf := idOf) Af Wdf P mustBe (fun _ _ => True) 0 :=
    (SessOK.liftReE_and (Qa := fun _ _ => True) (Qb := fun _ _ => True) _ _
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      (SessOK.liftRe_ret_noOps (P := P) (Q := fun _ _ => True) rfl
        (fun (ρ : Env Δ4) hp _ => by
          have hfit2 : (envHd (envTl (envTl (envTl ρ)))).2.1.1.1.2.2 + maxForwardJumps + 2 < 2 ^ w :=
            lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right (hr ρ hp) maxForwardJumps) 2) hMfj2Fit
          have hfit1 : (envHd (envTl (envTl (envTl ρ)))).2.1.1.1.2.2 + maxForwardJumps < 2 ^ w :=
            lt_of_le_of_lt (Nat.le_add_right _ 2) hfit2
          dsimp only [Δ4] at ρ; rw [env4_eta ρ]; exact ⟨trivial, ⟨⟨trivial, hMfjFit, hfit1⟩, h2w, hfit2⟩⟩)
        fun _ _ _ => trivial)).conseq
      (B' := 0) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero 0).le
  have hWin : HybExprOK (idOf := idOf) Af Wdf P
      (CryptoGames.FSAEAD.Thm5.Costed.orE (CryptoGames.FSAEAD.Thm5.Costed.hsWin st') incorr) (fun _ _ => True) BeqM :=
    (SessOK.liftReE_iteU (Qc := fun _ _ => True) (Q := fun _ _ => True) _ _ _
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      ((SessOK.liftReE_and (Qa := fun _ _ => True) (Qb := fun _ _ => True) _ _ hMust
        ((SessOK.liftReE_iteU (Qc := fun _ _ => True) (Q := fun _ _ => True) _ _ _
          (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
          (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
          ((SessOK.liftReE_not _ hEqM).conseq (B' := BeqM) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)).conseq
          (B' := BeqM) (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq
        (B' := BeqM) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add BeqM).le)).conseq
      (B' := BeqM) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hStUpd : HybExprOK (idOf := idOf) Af Wdf P stUpd
      (fun ρ hsUpd => HybSessInv capK (u + 1) (maxWNat w) (hsUpd, (envHd (envTl ρ)).2.2)) BeqM :=
    (SessOK.liftReE_pair _ _
      ((SessOK.liftReE_pair _ _ hMeta
        ((SessOK.liftReE_pair _ _
          (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)
          ((SessOK.liftReE_pair _ _ hWin
            (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)).conseq
            (B' := BeqM) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.add_zero BeqM).le)).conseq
          (B' := BeqM) (fun _ h => h) (fun _ _ _ _ => trivial) (Nat.zero_add BeqM).le)).conseq
        (B' := BeqM) (fun _ h => h) (fun _ _ _ h => h.1) (Nat.zero_add BeqM).le)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (Q := fun (ρ : Env Δ4) r => r = (envHd (envTl ρ)).2.1.2) (fun ρ _ _ => by rw [env4_eta ρ]; rfl))).conseq
      (B' := BeqM) (fun _ h => h)
      (fun ρ p hp hpq => by
        rcases p with ⟨⟨⟨m1, m21, m22⟩, ⟨en0, wn0, lf0⟩⟩, rest0⟩
        rcases hpq with ⟨⟨rfl, rfl, hm22⟩, rfl⟩
        exact hybSessInv_of_flags_recvIdx (hinv ρ hp) hm22)
      (Nat.add_zero BeqM).le
  have hRem : HybExprOK (idOf := idOf) Af Wdf P (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitE qSim stUpd rIdx)
      (fun ρ hs'' => HybSessInv capK (u + 1) (maxWNat w) (hs'', (envHd (envTl ρ)).2.2)) BeqM :=
    liftCallE_dep M (Γ := Γ4) (.pair stUpd rIdx)
      (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody qSim)
      (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody (Γ := []) qSim) rfl hRem0
      ((SessOK.liftReE_pair _ _ hStUpd
        (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)).conseq
        (B' := BeqM) (fun _ h => h)
        (Q' := fun (ρ : Env Δ4) (x : (HybHsAtomTy ℓ Pt).denote × ℕ) => HybSessInv capK (u + 1) (maxWNat w) (x.1, (envHd (envTl ρ)).2.2))
        (fun _ _ _ hpq => hpq.1) (Nat.add_zero BeqM).le)
      (fun _ _ _ _ => trivial) (fun ρ _ _ _ hqa hqm => hqm ((envHd (envTl ρ)).2.2) hqa) (Nat.add_zero BeqM).le
  exact (SessOK.liftReE_pair _ _ hLhs
    ((SessOK.liftReE_pair _ _ hRem
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (Q := fun (ρ : Env Δ4) sl => sl = (envHd (envTl ρ)).2.2) (fun ρ _ _ => by rw [env4_eta ρ]; rfl))).conseq
      (B' := BeqM) (fun _ h => h)
      (Q' := fun _ (s'' : (hybSessStTy ℓ Pt).denote) => HybSessInv capK (u + 1) (maxWNat w) s'')
      (fun _ p _ hpq => by rcases p with ⟨_, _⟩; rcases hpq with ⟨h1, rfl⟩; exact h1)
      (Nat.add_zero BeqM).le)).conseq
    (B' := BeqM) (fun _ h => h) (fun _ _ _ h => h) (Nat.zero_add BeqM).le

/-- Shared `HybExprOK` for `injectBody`'s `optRes = some (i', m')` return expression. -/
private theorem ijSome_hybExprOK {capK u qR : ℕ} (la : Bool)
    {P : Env (mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt))
      [.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg), DlOutRcvSrc ℓ Pt, DlDomSrc ℓ Pt]) → Prop}
    (h1w : Fits w 1) (hlim1Fit : Fits w ((u + 1) * (maxForwardJumps + 1) + 1))
    (hpm : ∀ ρ, P ρ → (envHd ρ).1 ≤ (u + 1) * (maxForwardJumps + 1) ∧ Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2)
    (hinv : ∀ ρ, P ρ → HybSessInv capK (u + 1) (maxWNat w) (envHd (envTl ρ)).2)
    (hRem0 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun _ : Env [.prod (HybHsAtomTy ℓ Pt) .nat] => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody (Γ := []) (2 * qR + 4)))))
      (fun ρ0 hs' => ∀ sl,
        HybSessInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) ((envHd ρ0).1, sl) →
        HybSessInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) (hs', sl)) 0) :
    let qSim := 2 * qR + 4
    let Γ3 := [.prod .nat (CryptoGames.FSAEAD.Costed.bt .msg), DlOutRcvSrc ℓ Pt, DlDomSrc ℓ Pt]
    let i' : Expr (HybSrcOps ℓ Pt C encT idOf) Γ3 .nat := .fst (.var .zero)
    let st' : Expr (HybSrcOps ℓ Pt C encT idOf) Γ3 CryptoGames.FSAEAD.Thm5.Costed.hsTy := .fst (.snd (.var (.succ .zero)))
    let st : Expr (HybSrcOps ℓ Pt C encT idOf) Γ3 CryptoGames.FSAEAD.Thm5.Costed.hsTy := .fst (.snd (.var (.succ (.succ .zero))))
    let forged := Expr.not (CryptoGames.FSAEAD.Thm5.Costed.isCompromisedE st i')
    let lfNow := Expr.and forged (.lt (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent st) i')
    let stUpd := CryptoGames.FSAEAD.Thm5.Costed.mkHS
      (CryptoGames.FSAEAD.Thm5.Costed.hsB st') (CryptoGames.FSAEAD.Thm5.Costed.hsLastSent st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsCorrAt st') (CryptoGames.FSAEAD.Thm5.Costed.maxNatE (CryptoGames.FSAEAD.Thm5.Costed.hsRecvIdx st') i')
      (CryptoGames.FSAEAD.Thm5.Costed.orE (CryptoGames.FSAEAD.Thm5.Costed.hsEnded st') (.and (.bool la) lfNow))
      (CryptoGames.FSAEAD.Thm5.Costed.orE (CryptoGames.FSAEAD.Thm5.Costed.hsWin st') forged)
      (CryptoGames.FSAEAD.Thm5.Costed.orE (CryptoGames.FSAEAD.Thm5.Costed.hsLf st') lfNow)
      (CryptoGames.FSAEAD.Thm5.Costed.hsInTransit st') (CryptoGames.FSAEAD.Thm5.Costed.hsChalls st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsNKeys st') (CryptoGames.FSAEAD.Thm5.Costed.hsKeysT st')
      (CryptoGames.FSAEAD.Thm5.Costed.hsCorrKey st') (CryptoGames.FSAEAD.Thm5.Costed.hsSkipped st')
    HybExprOK (idOf := idOf) Af Wdf
      (t := .prod (.opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.stTy) P
      (.pair (.some (.inr (.pair i' (.some (.snd (.var .zero))))))
        (.pair (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitE qSim stUpd i') (.snd (.snd (.var (.succ .zero))))))
      (fun _ rs =>
        Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
        HybSessInv capK (u + 1) (maxWNat w) rs.2) 0 := by
  intro qSim Γ3 i' st' st forged lfNow stUpd
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let Δ3 := mapPureCtx (hybBaseTy (ℓ := ℓ) (Pt := Pt)) Γ3
  have hMeta := metaSome_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf)
    (Γ_rest := [DlDomSrc ℓ Pt]) (P := P) h1w hlim1Fit
    (fun ρ hp => (hpm ρ hp).1) (fun ρ hp => (hinv ρ hp).2.2.1)
  have hStUpd : HybExprOK (idOf := idOf) Af Wdf P stUpd
      (fun ρ hsUpd => HybSessInv capK (u + 1) (maxWNat w) (hsUpd, (envHd (envTl ρ)).2.2)) 0 :=
    (SessOK.liftReE_pair _ _
      ((SessOK.liftReE_pair _ _ hMeta
        (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)).conseq
        (B' := 0) (fun _ h => h) (fun _ _ _ h => h.1) (Nat.add_zero 0).le)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (Q := fun (ρ : Env Δ3) r => r = (envHd (envTl ρ)).2.1.2) (fun ρ _ _ => by rw [env3_eta ρ]; rfl))).conseq
      (B' := 0) (fun _ h => h)
      (fun ρ p hp hpq => by
        rcases p with ⟨⟨⟨m1, m21, m22⟩, ⟨en0, wn0, lf0⟩⟩, rest0⟩
        rcases hpq with ⟨⟨rfl, rfl, hm22⟩, rfl⟩
        exact hybSessInv_of_flags_recvIdx (hinv ρ hp) hm22)
      (Nat.add_zero 0).le
  have hRem : HybExprOK (idOf := idOf) Af Wdf P (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitE qSim stUpd i')
      (fun ρ hs'' => HybSessInv capK (u + 1) (maxWNat w) (hs'', (envHd (envTl ρ)).2.2)) 0 :=
    liftCallE_dep M (Γ := Γ3) (.pair stUpd i')
      (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody qSim)
      (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody (Γ := []) qSim) rfl hRem0
      ((SessOK.liftReE_pair _ _ hStUpd
        (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) (Q := fun _ _ => True) fun _ _ _ => trivial)).conseq
        (B' := 0) (fun _ h => h)
        (Q' := fun (ρ : Env Δ3) (x : (HybHsAtomTy ℓ Pt).denote × ℕ) => HybSessInv capK (u + 1) (maxWNat w) (x.1, (envHd (envTl ρ)).2.2))
        (fun _ _ _ hpq => hpq.1) (Nat.add_zero 0).le)
      (fun _ _ _ _ => trivial) (fun ρ _ _ _ hqa hqm => hqm ((envHd (envTl ρ)).2.2) hqa) (Nat.add_zero 0).le
  exact (SessOK.liftReE_pair _ _
    (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
      (Q := fun _ y => Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) y)
      fun ρ hp _ => by have h := hpm ρ hp; rw [env3_eta ρ]; exact ⟨h.1, h.2⟩)
    ((SessOK.liftReE_pair _ _ hRem
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
        (Q := fun (ρ : Env Δ3) sl => sl = (envHd (envTl ρ)).2.2) (fun ρ _ _ => by rw [env3_eta ρ]; rfl))).conseq
      (B' := 0) (fun _ h => h)
      (Q' := fun _ (s'' : (hybSessStTy ℓ Pt).denote) => HybSessInv capK (u + 1) (maxWNat w) s'')
      (fun _ p _ hpq => by rcases p with ⟨_, _⟩; rcases hpq with ⟨h1, rfl⟩; exact h1)
      (Nat.add_zero 0).le)).conseq
    (B' := 0) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero 0).le

/-- Unified `real`/`slot` `HybJudge` certificate for `deliverBody`. -/
private theorem deliverBody_hyb_ok
    {ι₀ : Type} {W₀ : OracleSpec.{0, 0} ι₀}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W₀}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {capK capQ u uMax qR jPos mSlot Bfind Brcv BeqM : ℕ} (la : Bool)
    (hu : u ≤ uMax) (huMax : uMax ≤ maxWNat w) (hqSimFit : Fits w (2 * qR + 4))
    (h1w : Fits w 1) (h2w : Fits w 2) (hMfjFit : Fits w maxForwardJumps)
    (hMfj2Fit : u * (maxForwardJumps + 1) + maxForwardJumps + 2 < 2 ^ w)
    (hlim1Fit : Fits w ((u + 1) * (maxForwardJumps + 1) + 1))
    (StIn StOut : St → Prop) (hStMono : ∀ s, StIn s → StOut s)
    (sDec : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct)) →
      Comp (HybSrcOps ℓ Pt C encT idOf)
        (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        Γ' (.opt (CryptoGames.FSAEAD.Costed.bt .msg)))
    (hNlRcv : NoLoop (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la (some sDec)))
    (hRcvRen : CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀)
        (Γ := [CryptoGames.FSAEAD.Thm5.Costed.recTy, DlDomSrc ℓ Pt])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la (some sDec) =
      (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la (some sDec)).renameM renId1)
    (hFind0 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] =>
        Sat (aEnc ℓ Pt) (HybHsAtomTy ℓ Pt) (hybHsShp capK uMax (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) (envHd ρ).2.2)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.FSAEAD.Thm5.Costed.findInTransitBody (Γ := [])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (2 * qR + 4)))))
      (fun _ o => Sat (aEnc ℓ Pt) (.opt (HybRecAtomTy ℓ Pt)) (hybRecShp capK (maxWNat w)) o) Bfind)
    (hRcv : CallBodyOK
      (dom := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
        CryptoGames.FSAEAD.Thm5.Costed.stTy)
      (fun (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) s =>
        (Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 ∧
         Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.2.1 ∧
         Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2.2 ∧
         HybSessInv capK u (maxWNat w) d.2) ∧ StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la (some sDec))
      (fun d rs s' =>
        ((∀ i' m', rs.1 = some (i', m') →
            i' = d.1.2.2.1 ∧ i' ≤ (u + 1) * (maxForwardJumps + 1) ∧ Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) m') ∧
         rs.2.1.1 = d.2.1.1 ∧ rs.2.1.2.1 = d.2.1.2.1 ∧
         HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s') Brcv)
    (hEqM0 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod PlainT PlainT] =>
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).opMacro (.inr .eqM))))
      (fun _ _ => True) BeqM)
    (hRem0 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun _ : Env [.prod (HybHsAtomTy ℓ Pt) .nat] => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody (Γ := []) (2 * qR + 4)))))
      (fun ρ0 hs' => ∀ sl,
        HybSessInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) ((envHd ρ0).1, sl) →
        HybSessInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) (hs', sl)) 0) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    CallBodyOK (dom := DlDomSrc ℓ Pt)
      (fun (d : (Ty.prod (.prod fig8PubAdT lctT) (hybSessStTy ℓ Pt)).denote) s =>
        (Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.1 ∧
         Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2 ∧
         HybSessInv capK u (maxWNat w) d.2) ∧ StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) (Γ := []) ae G 1 1
        maxForwardJumps (2 * qR + 4) jPos mSlot la (some sDec))
      (fun _ rs s' =>
        (Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
         HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s')
      (Bfind + Brcv + BeqM) := by
  intro ae G
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let lim := (u + 1) * (maxForwardJumps + 1)
  let DomAtom : Ty (atomicSig ℓ Pt) := .prod (.prod fig8PubAdT lctT) (hybSessStTy ℓ Pt)
  let PDom : DomAtom.denote → Prop := fun d =>
    Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.1 ∧
    Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2 ∧
    HybSessInv capK u (maxWNat w) d.2
  let QOut : Env [DomAtom] → (Ty.prod (.opt (fsRrT PlainT)) (hybSessStTy ℓ Pt)).denote → St → Prop :=
    fun _ rs s' =>
      (Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), (lim, (capK + 2, capK))) rs.1 ∧
       HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s'
  have hRetNone : ∀ {P' : Env [DomAtom] → St → Prop}, (∀ ρ s, P' ρ s → PDom (envHd ρ) ∧ StIn s) →
      OK (Γ := [DlDomSrc ℓ Pt]) P'
        (.ret (.pair (.none : Expr (HybSrcOps ℓ Pt C encT idOf) [DlDomSrc ℓ Pt]
          (.opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg)))) (.snd (.var .zero))))
        QOut 0 := fun hP' => by
    refine J.ret_pure _ ?_ (Nat.two_pow_pos w) ?_
    · rfl
    · intro ρ s hp; obtain ⟨h0, hs⟩ := hP' ρ s hp; rw [env1_eta ρ]
      exact ⟨⟨trivial, HybSessInv.mono (Nat.le_succ u) h0.2.2⟩, hStMono _ hs⟩
  refine J.toCallBodyOK (J.conseq
    (B := max 0 (Bfind + max 0 (Brcv + max 0 BeqM)))
    ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega))
  refine J.ite_pure _ ?_ (Nat.two_pow_pos w) (hRetNone fun _ _ h => h.1) ?_
  · rfl
  · have hFindE : HybExprOK (idOf := idOf) Af Wdf (Γ := [DlDomSrc ℓ Pt]) (fun ρ => PDom (envHd ρ))
        (CryptoGames.FSAEAD.Thm5.Costed.findInTransitE ae G 1 1 (2 * qR + 4)
          (.fst (.snd (.var .zero))) (.fst (.var .zero)))
        (fun _ o => Sat (aEnc ℓ Pt) (.opt (HybRecAtomTy ℓ Pt)) (hybRecShp capK (maxWNat w)) o) Bfind :=
      SessOK.liftCallE M (Γ := [DlDomSrc ℓ Pt])
        (P := fun ρ : Env [DomAtom] => PDom (envHd ρ))
        (.pair (.fst (.snd (.var .zero))) (.fst (.var .zero)))
        (CryptoGames.FSAEAD.Thm5.Costed.findInTransitBody ae G 1 1 (2 * qR + 4))
        (CryptoGames.FSAEAD.Thm5.Costed.findInTransitBody (Γ := []) ae G 1 1 (2 * qR + 4))
        rfl hFind0
        (SessOK.liftRe_ret_pure (P := fun ρ : Env [DomAtom] => PDom (envHd ρ))
          (liftFsExpr (compilePureExpr M (.pair (.fst (.snd (.var (.zero : Var [DlDomSrc ℓ Pt] _)))) (.fst (.var .zero)))))
          rfl (Nat.two_pow_pos w) fun ρ hp _ => by
          rw [env1_eta ρ]
          exact ⟨sat_hybHsShp_of_inv hu huMax hp.2.2, hp.1, hp.2.1⟩)
        (fun _ _ _ _ _ h => h) (Nat.zero_add Bfind).le
    refine J.caseOpt _ hFindE (fun _ _ hp => hp.1.1) (hRetNone fun _ _ h => h.1.1) ?_
    refine J.bind (Γ := [CryptoGames.FSAEAD.Thm5.Costed.recTy, DlDomSrc ℓ Pt]) (a := DlOutRcvSrc ℓ Pt)
      (Q1 := fun _ rs s' =>
        ((∀ i' m', rs.1 = some (i', m') → i' ≤ lim ∧ Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) m') ∧
         HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s') ?_ ?_
    · refine J.callC_pure _ _ _ hRcvRen hNlRcv ?_ (Nat.two_pow_pos w) hRcv ?_ ?_
      · rfl
      · intro ρ s hp
        have hrMsg : Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2.2.1 := hp.2.2.2.1
        rw [env2_eta ρ]
        exact ⟨⟨hrMsg, hp.1.1.1.1, hp.1.1.1.2.1, hp.1.1.1.2.2⟩, hp.1.1.2⟩
      · exact fun _ _ _ _ _ hq => ⟨⟨fun i' m' h => (hq.1.1 i' m' h).2, hq.1.2.2.2⟩, hq.2⟩
    · refine J.caseOpt_pure (.fst (.var .zero)) rfl (Nat.two_pow_pos w) ?_ ?_
      · refine J.ret_expr _
          (dlNone_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf)
            (P := fun ρ =>
              ((∃ s₀, (PDom (envHd (envTl (envTl ρ))) ∧ StIn s₀) ∧ True) ∧
                Sat (aEnc ℓ Pt) (HybRecAtomTy ℓ Pt) (hybRecShp capK (maxWNat w)) (envHd (envTl ρ))) ∧
              HybSessInv capK (u + 1) (maxWNat w) (envHd ρ).2)
            h2w hMfjFit hMfj2Fit
            (fun _ hp => let ⟨_, hP⟩ := hp.1.1; hP.1.1.2.2.2.2.1)
            (fun _ hp => hp.2))
          (fun _ _ hp => by
            rcases hp.1.1 with ⟨s₀, hR⟩
            exact ⟨⟨⟨s₀, hR.1.1, trivial⟩, hR.2⟩, hp.1.2.1.2⟩)
          (fun _ _ _ hp hq => ⟨hq, hp.1.2.2⟩)
      · refine J.ret_expr _
          (dlSome_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf)
            (P := fun ρ =>
              ((∃ s₀, (PDom (envHd (envTl (envTl (envTl ρ)))) ∧ StIn s₀) ∧ True) ∧
                Sat (aEnc ℓ Pt) (HybRecAtomTy ℓ Pt) (hybRecShp capK (maxWNat w)) (envHd (envTl (envTl ρ)))) ∧
              ((envHd ρ).1 ≤ lim ∧ Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2) ∧
              HybSessInv capK (u + 1) (maxWNat w) (envHd (envTl ρ)).2)
            hqSimFit h1w h2w hMfjFit hMfj2Fit hlim1Fit
            (fun _ hp => let ⟨_, hP⟩ := hp.1.1; hP.1.1.2.2.2.2.1)
            (fun _ hp => hp.1.2.2.2.1)
            (fun _ hp => hp.2.1)
            (fun _ hp => hp.2.2) hEqM0 hRem0)
          (fun ρ _ hp => by
            rcases ρ with _ | ⟨⟨i', m'⟩, _ | ⟨rs, _ | ⟨r, _ | ⟨d, _ | _⟩⟩⟩⟩
            rcases hp.1.1 with ⟨s₀, hR⟩
            exact ⟨⟨⟨s₀, hR.1.1, trivial⟩, hR.2⟩, hp.1.2.1.1 i' m' hp.2, hp.1.2.1.2⟩)
          (fun _ _ _ hp hq => ⟨hq, hp.1.2.2⟩)

/-- Unified `real`/`slot` `HybJudge` certificate for `injectBody`. -/
private theorem injectBody_hyb_ok
    {ι₀ : Type} {W₀ : OracleSpec.{0, 0} ι₀}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) W₀}
    {St : Type} {OK CallBodyOK NoLoop}
    (J : HybJudge (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (idOf := idOf)
      (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      St (HybExprOK (idOf := idOf) Af Wdf) OK CallBodyOK NoLoop)
    {capK capQ u uMax qR jPos mSlot Bany Brcv : ℕ} (la : Bool)
    (hu : u ≤ uMax) (huMax : uMax ≤ maxWNat w)
    (h1w : Fits w 1) (hlim1Fit : Fits w ((u + 1) * (maxForwardJumps + 1) + 1))
    (StIn StOut : St → Prop) (hStMono : ∀ s, StIn s → StOut s)
    (sDec : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct)) →
      Comp (HybSrcOps ℓ Pt C encT idOf)
        (I₀.withSamp (unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        Γ' (.opt (CryptoGames.FSAEAD.Costed.bt .msg)))
    (hNlRcv : NoLoop (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := [])
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la (some sDec)))
    (hRcvRen : CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := [DlDomSrc ℓ Pt])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la (some sDec) =
      (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la (some sDec)).renameM renId1)
    (hAny0 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun ρ : Env [.prod (HybHsAtomTy ℓ Pt) (.prod fig8PubAdT lctT)] =>
        Sat (aEnc ℓ Pt) (HybHsAtomTy ℓ Pt) (hybHsShp capK uMax (maxWNat w)) (envHd ρ).1 ∧
        Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).2.1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) (envHd ρ).2.2)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.FSAEAD.Thm5.Costed.anyInTransitBody (Γ := [])
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (2 * qR + 4)))))
      (fun _ _ => True) Bany)
    (hRcv : CallBodyOK
      (dom := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct))))
        CryptoGames.FSAEAD.Thm5.Costed.stTy)
      (fun (d : (Ty.prod (.prod (.opt PlainT) (.prod fig8PubAdT lctT)) (hybSessStTy ℓ Pt)).denote) s =>
        (Sat (aEnc ℓ Pt) (.opt PlainT) (capK + 2, capK) d.1.1 ∧
         Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.2.1 ∧
         Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2.2 ∧
         HybSessInv capK u (maxWNat w) d.2) ∧ StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := [])
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la (some sDec))
      (fun d rs s' =>
        ((∀ i' m', rs.1 = some (i', m') →
            i' = d.1.2.2.1 ∧ i' ≤ (u + 1) * (maxForwardJumps + 1) ∧ Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) m') ∧
         rs.2.1.1 = d.2.1.1 ∧ rs.2.1.2.1 = d.2.1.2.1 ∧
         HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s') Brcv)
    (hRem0 : SessOK w (aEnc ℓ Pt) Af Wdf
      (fun _ : Env [.prod (HybHsAtomTy ℓ Pt) .nat] => True)
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (liftFsExpr (compilePureExpr (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.FSAEAD.Thm5.Costed.removeFromTransitBody (Γ := []) (2 * qR + 4)))))
      (fun ρ0 hs' => ∀ sl,
        HybSessInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) ((envHd ρ0).1, sl) →
        HybSessInv (ℓ := ℓ) (Pt := Pt) capK (u + 1) (maxWNat w) (hs', sl)) 0) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    CallBodyOK (dom := DlDomSrc ℓ Pt)
      (fun (d : (Ty.prod (.prod fig8PubAdT lctT) (hybSessStTy ℓ Pt)).denote) s =>
        (Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.1 ∧
         Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2 ∧
         HybSessInv capK u (maxWNat w) d.2) ∧ StIn s)
      (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) (Γ := []) ae G 1 1
        maxForwardJumps (2 * qR + 4) jPos mSlot la (some sDec))
      (fun _ rs s' =>
        (Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
         HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s')
      (Bany + Brcv) := by
  intro ae G
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  let lim := (u + 1) * (maxForwardJumps + 1)
  let DomAtom : Ty (atomicSig ℓ Pt) := .prod (.prod fig8PubAdT lctT) (hybSessStTy ℓ Pt)
  let PDom : DomAtom.denote → Prop := fun d =>
    Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.1 ∧
    Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2 ∧
    HybSessInv capK u (maxWNat w) d.2
  have hGuardE : HybExprOK (idOf := idOf) Af Wdf (Γ := [DlDomSrc ℓ Pt]) (fun ρ => PDom (envHd ρ))
      (CryptoGames.FSAEAD.Thm5.Costed.orE (Γ := [DlDomSrc ℓ Pt])
        (CryptoGames.FSAEAD.Thm5.Costed.hsEnded (.fst (.snd (.var .zero))))
        (CryptoGames.FSAEAD.Thm5.Costed.anyInTransitE ae G 1 1 (2 * qR + 4)
          (.fst (.snd (.var .zero))) (.fst (.var .zero))))
      (fun _ _ => True) Bany :=
    (SessOK.liftReE_iteU (Qc := fun _ _ => True) (Q := fun _ _ => True) _ _ _
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
      (SessOK.liftCallE M (Γ := [DlDomSrc ℓ Pt])
        (P := fun ρ : Env [DomAtom] => PDom (envHd ρ))
        (.pair (.fst (.snd (.var .zero))) (.fst (.var .zero)))
        (CryptoGames.FSAEAD.Thm5.Costed.anyInTransitBody ae G 1 1 (2 * qR + 4))
        (CryptoGames.FSAEAD.Thm5.Costed.anyInTransitBody (Γ := []) ae G 1 1 (2 * qR + 4))
        rfl hAny0
        (SessOK.liftRe_ret_pure (P := fun ρ : Env [DomAtom] => PDom (envHd ρ))
          (liftFsExpr (compilePureExpr M (.pair (.fst (.snd (.var (.zero : Var [DlDomSrc ℓ Pt] _)))) (.fst (.var .zero)))))
          rfl (Nat.two_pow_pos w) fun ρ hp _ => by
          rw [env1_eta ρ]
          exact ⟨sat_hybHsShp_of_inv hu huMax hp.2.2, hp.1, hp.2.1⟩)
        (fun _ _ _ _ _ _ => trivial) (Nat.zero_add Bany).le)).conseq
      (B' := Bany) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  refine J.toCallBodyOK (J.conseq
    (B := Bany + max 0 (Brcv + max 0 0))
    ?_ (fun _ _ h => h) (fun _ _ _ _ _ h => h) (by omega))
  refine J.ite _ hGuardE (fun _ _ hp => hp.1) ?_ ?_
  · refine J.ret_pure _ ?_ (Nat.two_pow_pos w) ?_
    · rfl
    · intro ρ s hp; rw [env1_eta ρ]
      exact ⟨⟨trivial, HybSessInv.mono (Nat.le_succ u) hp.1.1.2.2⟩, hStMono _ hp.1.2⟩
  · refine J.bind (Γ := [DlDomSrc ℓ Pt]) (a := DlOutRcvSrc ℓ Pt)
      (Q1 := fun _ rs s' =>
        ((∀ i' m', rs.1 = some (i', m') → i' ≤ lim ∧ Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) m') ∧
         HybSessInv capK (u + 1) (maxWNat w) rs.2) ∧ StOut s') ?_ ?_
    · refine J.callC_pure _ _ _ hRcvRen hNlRcv ?_ (Nat.two_pow_pos w) hRcv ?_ ?_
      · rfl
      · intro ρ s hp; rw [env1_eta ρ]
        exact ⟨⟨trivial, hp.1.1.1, hp.1.1.2.1, hp.1.1.2.2⟩, hp.1.2⟩
      · exact fun _ _ _ _ _ hq => ⟨⟨fun i' m' h => (hq.1.1 i' m' h).2, hq.1.2.2.2⟩, hq.2⟩
    · refine J.caseOpt_pure (.fst (.var .zero)) rfl (Nat.two_pow_pos w) ?_ ?_
      · refine J.ret_pure _ ?_ (Nat.two_pow_pos w) ?_
        · rfl
        · intro ρ s hp; rw [env2_eta ρ]; exact ⟨⟨trivial, hp.1.2.1.2⟩, hp.1.2.2⟩
      · refine J.ret_expr _
          (ijSome_hybExprOK (idOf := idOf) (Af := Af) (Wdf := Wdf) la
            (P := fun ρ =>
              ((envHd ρ).1 ≤ lim ∧ Sat (aEnc ℓ Pt) PlainT (capK + 2, capK) (envHd ρ).2) ∧
              HybSessInv capK (u + 1) (maxWNat w) (envHd (envTl ρ)).2)
            h1w hlim1Fit (fun _ hp => hp.1) (fun _ hp => hp.2) hRem0)
          (fun ρ _ hp => by
            rcases ρ with _ | ⟨⟨i', m'⟩, _ | ⟨rs, _ | ⟨d, _ | _⟩⟩⟩
            exact ⟨hp.1.2.1.1 i' m' hp.2, hp.1.2.1.2⟩)
          (fun _ _ _ hp hq => ⟨hq, hp.1.2.2⟩)

theorem realDlStep_of_kd_sessOK_le
    {capK capQ u jPos mSlot uMax qR j Bbool Bs128 Bs256 Bkd : ℕ} (la : Bool)
    (hKQ : capK ≤ capQ) (hu : u ≤ uMax)
    (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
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
    ∃ Bdl : ℕ,
      ShieldLe Bdl (realDlStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs256 Bkd opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod fig8PubAdT lctT, hybSessStTy ℓ Pt] =>
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).1 ∧
          Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) (envHd ρ).2 ∧
          HybSessInv capK u (maxWNat w) (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realDlStep
            ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jPos mSlot la))
        (fun _ rs =>
          Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT))
            ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
          HybSessInv capK (u + 1) (maxWNat w) rs.2) Bdl := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have huMax : uMax ≤ maxWNat w := by
    unfold maxWNat; have : uMax + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega
  have h1w : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) hBK.fits_qSim)
  have h2w : Fits w 2 := lt_of_le_of_lt (by decide : 2 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) hBK.fits_qSim)
  have hMfjFit : Fits w maxForwardJumps := by
    have : maxForwardJumps + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _); show maxForwardJumps < 2 ^ w; omega
  have hMfj2Fit : u * (maxForwardJumps + 1) + maxForwardJumps + 2 < 2 ^ w := by
    have h1 : u * (maxForwardJumps + 1) ≤ uMax * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ hu
    have h2 : uMax * (maxForwardJumps + 1) + maxForwardJumps + 2 ≤ (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 := by rw [Nat.succ_mul]; omega
    exact lt_of_le_of_lt (by omega) hNatFit
  have hlim1Fit : Fits w ((u + 1) * (maxForwardJumps + 1) + 1) := by
    have : (u + 1) * (maxForwardJumps + 1) ≤ (uMax + 1) * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)
    show (u + 1) * (maxForwardJumps + 1) + 1 < 2 ^ w; omega
  obtain ⟨Bfind, hBfind_le, hFind0⟩ := SessOK.shieldB (findInTransitBody_asym_sessOK (idOf := idOf) hKQ hBQ opW hHQ)
  obtain ⟨Brcv, hBrcv_le, hRcv0⟩ := receiveBody_of_kd_real_sessOK_le (idOf := idOf) (capK := capK) (capQ := capQ) (u := u) (jPos := jPos) (mSlot := mSlot) la hKQ hu hjPos hmSlot1 hBK hBQ opW hHK hHQ hS hKd
  obtain ⟨BeqM, hBeqM_le, hEqM0⟩ := SessOK.shieldB (eqPlainExpr_sessOK (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf) hBK opW hHK)
  have hRem0 := removeFromTransitBody_sessOK (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) (capK := capK) (u := u + 1) hBK
  have hBody := deliverBody_hyb_ok (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf)) la
    hu huMax hBK.fits_qSim h1w h2w hMfjFit hMfj2Fit hlim1Fit (fun _ => True) (fun _ => True) (fun _ h => h)
    (fun _ => .ret .none) trivial rfl hFind0
    (SessOK.conseq hRcv0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl) hEqM0 hRem0
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  refine ⟨Bfind + Brcv + BeqM, ⟨Nat.add_le_add (Nat.add_le_add hBfind_le.out hBrcv_le.out) hBeqM_le.out⟩,
    liftRealHybStep_call0
      (qSrc := .prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))
      (rSrc := .opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg)))
      (CryptoGames.FSAEAD.Thm5.Costed.deliverBody ae G 1 1 maxForwardJumps (2 * qR + 4) jPos mSlot la (some (fun _ => .ret .none)))
      (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (Γ := []) ae G 1 1 maxForwardJumps (2 * qR + 4) jPos mSlot la (some (fun _ => .ret .none)))
      rfl
      (Pm := fun d => Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2 ∧ HybSessInv capK u (maxWNat w) d.2)
      (Qm := fun _ rs => Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
        HybSessInv capK (u + 1) (maxWNat w) rs.2)
      (SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) le_rfl)⟩

theorem slotDlStep_of_kd_sessOK_le
    {capK capQ u N uMax qR j Bbool Bs128 Bs256 Bkd : ℕ} (nf la : Bool)
    (hKQ : capK ≤ capQ) (hu : u ≤ uMax) (hN1 : Fits w (N + 1))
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
    ∃ Bdl : ℕ,
      ShieldLe Bdl (slotDlStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod fig8PubAdT lctT, slotSessStTy ℓ Pt] =>
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).1 ∧
          Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) (envHd ρ).2 ∧
          SlotSessInv capK u (maxWNat w) (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotDlStep
            ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N la))
        (fun _ rs =>
          Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT))
            ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
          SlotSessInv capK (u + 1) (maxWNat w) rs.2) Bdl := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have huMax : uMax ≤ maxWNat w := by
    unfold maxWNat; have : uMax + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega
  have h1w : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) hBK.fits_qSim)
  have h2w : Fits w 2 := lt_of_le_of_lt (by decide : 2 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) hBK.fits_qSim)
  have hMfjFit : Fits w maxForwardJumps := by
    have : maxForwardJumps + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _); show maxForwardJumps < 2 ^ w; omega
  have hMfj2Fit : u * (maxForwardJumps + 1) + maxForwardJumps + 2 < 2 ^ w := by
    have h1 : u * (maxForwardJumps + 1) ≤ uMax * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ hu
    have h2 : uMax * (maxForwardJumps + 1) + maxForwardJumps + 2 ≤ (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 := by rw [Nat.succ_mul]; omega
    exact lt_of_le_of_lt (by omega) hNatFit
  have hlim1Fit : Fits w ((u + 1) * (maxForwardJumps + 1) + 1) := by
    have : (u + 1) * (maxForwardJumps + 1) ≤ (uMax + 1) * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)
    show (u + 1) * (maxForwardJumps + 1) + 1 < 2 ^ w; omega
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  let TblInv (v : ℕ) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) : Prop :=
    ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK v (maxWNat w) (tbl idx)
  obtain ⟨Bfind, hBfind_le, hFind0⟩ := SessOK.shieldB (findInTransitBody_asym_sessOK (idOf := idOf) hKQ hBQ opW hHQ)
  obtain ⟨Brcv, hBrcv_le, hRcv0⟩ := receiveBody_of_kd_slot_substOK_le (idOf := idOf) (capK := capK) (capQ := capQ) (u := u) (jPos := N) (mSlot := N) nf la hKQ hu (lt_of_le_of_lt (Nat.le_succ N) hN1) hN1 hBK hBQ opW hHK hHQ hS hKd
  obtain ⟨BeqM, hBeqM_le, hEqM0⟩ := SessOK.shieldB (eqPlainExpr_sessOK (I := fsaeadHeaderIface ℓ Pt) (A := Af) (Wd := Wdf) hBK opW hHK)
  have hRem0 := removeFromTransitBody_sessOK (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) (capK := capK) (u := u + 1) hBK
  let sDecS : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
      (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) Γ' (.opt (CryptoGames.FSAEAD.Costed.bt .msg)) :=
    fun iae => Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
  have hBody := deliverBody_hyb_ok (slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl) la
    hu huMax hBK.fits_qSim h1w h2w hMfjFit hMfj2Fit hlim1Fit (TblInv u) (TblInv (u + 1))
    (fun _ h idx => SaltSlotInv.mono le_rfl (Nat.le_succ u) le_rfl (h idx)) sDecS
    (multiMacroBundle_noMLoops _ rfl) rfl hFind0 hRcv0 hEqM0 hRem0
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  refine ⟨Bfind + Brcv + BeqM, ⟨Nat.add_le_add (Nat.add_le_add hBfind_le.out hBrcv_le.out) hBeqM_le.out⟩,
    (liftSlotHybStep_call0 nf (2 * qR + 4)
      (CryptoGames.FSAEAD.Thm5.Costed.deliverBody ae G 1 1 maxForwardJumps (2 * qR + 4) N N la (some sDecS))
      (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (Γ := []) ae G 1 1 maxForwardJumps (2 * qR + 4) N N la (some sDecS))
      rfl (multiMacroBundle_noMLoops _ rfl)
      (Pm := fun dr =>
        (Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) dr.1.1.1 ∧
         Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) dr.1.1.2 ∧
         HybSessInv capK u (maxWNat w) dr.1.2) ∧ TblInv u dr.2)
      (Qm := fun _ r =>
        (Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) r.1.1 ∧
         HybSessInv capK (u + 1) (maxWNat w) r.1.2) ∧ TblInv (u + 1) r.2)
      (hBody _)).conseq
      (fun _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (fun _ _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩) le_rfl⟩

theorem realIjStep_of_kd_sessOK_le
    {capK capQ u jPos mSlot uMax qR j Bbool Bs128 Bs256 Bkd : ℕ} (la : Bool)
    (hKQ : capK ≤ capQ) (hu : u ≤ uMax)
    (hjPos : Fits w jPos) (hmSlot1 : Fits w (mSlot + 1))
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
    ∃ Bij : ℕ,
      ShieldLe Bij (realIjStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs256 Bkd opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod fig8PubAdT lctT, hybSessStTy ℓ Pt] =>
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).1 ∧
          Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) (envHd ρ).2 ∧
          HybSessInv capK u (maxWNat w) (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.realIjStep
            ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) jPos mSlot la))
        (fun _ rs =>
          Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT))
            ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
          HybSessInv capK (u + 1) (maxWNat w) rs.2) Bij := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have huMax : uMax ≤ maxWNat w := by
    unfold maxWNat; have : uMax + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega
  have h1w : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) hBK.fits_qSim)
  have hlim1Fit : Fits w ((u + 1) * (maxForwardJumps + 1) + 1) := by
    have : (u + 1) * (maxForwardJumps + 1) ≤ (uMax + 1) * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)
    show (u + 1) * (maxForwardJumps + 1) + 1 < 2 ^ w; omega
  obtain ⟨Bany, hBany_le, hAny0⟩ := SessOK.shieldB (anyInTransitBody_asym_sessOK (idOf := idOf) hKQ hBQ opW hHQ)
  obtain ⟨Brcv, hBrcv_le, hRcv0⟩ := receiveBody_of_kd_real_sessOK_le (idOf := idOf) (capK := capK) (capQ := capQ) (u := u) (jPos := jPos) (mSlot := mSlot) la hKQ hu hjPos hmSlot1 hBK hBQ opW hHK hHQ hS hKd
  have hRem0 := removeFromTransitBody_sessOK (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) (capK := capK) (u := u + 1) hBK
  have hBody := injectBody_hyb_ok (realHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf)) la
    hu huMax h1w hlim1Fit (fun _ => True) (fun _ => True) (fun _ h => h)
    (fun _ => .ret .none) trivial rfl hAny0
    (SessOK.conseq hRcv0 (fun _ h => h.1) (fun _ _ _ h => ⟨h, trivial⟩) le_rfl) hRem0
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  refine ⟨Bany + Brcv, ⟨Nat.add_le_add hBany_le.out hBrcv_le.out⟩,
    liftRealHybStep_call0
      (qSrc := .prod (CryptoGames.FSAEAD.Costed.bt .ad) (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ct)))
      (rSrc := .opt (CryptoGames.FSAEAD.Costed.rrTy (CryptoGames.FSAEAD.Costed.bt .msg)))
      (CryptoGames.FSAEAD.Thm5.Costed.injectBody ae G 1 1 maxForwardJumps (2 * qR + 4) jPos mSlot la (some (fun _ => .ret .none)))
      (CryptoGames.FSAEAD.Thm5.Costed.injectBody (Γ := []) ae G 1 1 maxForwardJumps (2 * qR + 4) jPos mSlot la (some (fun _ => .ret .none)))
      rfl
      (Pm := fun d => Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) d.1.1 ∧
        Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) d.1.2 ∧ HybSessInv capK u (maxWNat w) d.2)
      (Qm := fun _ rs => Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
        HybSessInv capK (u + 1) (maxWNat w) rs.2)
      (SessOK.conseq hBody (fun _ h => ⟨h, trivial⟩) (fun _ _ _ h => h.1) le_rfl)⟩

theorem slotIjStep_of_kd_sessOK_le
    {capK capQ u N uMax qR j Bbool Bs128 Bs256 Bkd : ℕ} (nf la : Bool)
    (hKQ : capK ≤ capQ) (hu : u ≤ uMax) (hN1 : Fits w (N + 1))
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
    ∃ Bij : ℕ,
      ShieldLe Bij (slotIjStepOfKdBudget (idOf := idOf) (w := w) capK capQ uMax qR Bs128 Bs256 Bkd opW) ∧
      SessOK w (aEnc ℓ Pt) Af Wdf
        (fun ρ : Env [.prod fig8PubAdT lctT, slotSessStTy ℓ Pt] =>
          Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) (envHd ρ).1 ∧
          Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) (envHd ρ).2 ∧
          SlotSessInv capK u (maxWNat w) (envHd (envTl ρ)))
        (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.slotIjStep
            ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4) N la))
        (fun _ rs =>
          Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT))
            ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) rs.1 ∧
          SlotSessInv capK (u + 1) (maxWNat w) rs.2) Bij := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have huMax : uMax ≤ maxWNat w := by
    unfold maxWNat; have : uMax + 1 ≤ (uMax + 1) * (maxForwardJumps + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _); omega
  have h1w : Fits w 1 := lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 _) hBK.fits_qSim)
  have hlim1Fit : Fits w ((u + 1) * (maxForwardJumps + 1) + 1) := by
    have : (u + 1) * (maxForwardJumps + 1) ≤ (uMax + 1) * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1)
    show (u + 1) * (maxForwardJumps + 1) + 1 < 2 ^ w; omega
  let qImpl := slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf (2 * qR + 4)
  let TblInv (v : ℕ) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) : Prop :=
    ∀ idx, SaltSlotInv (ℓ := ℓ) (Pt := Pt) capK v (maxWNat w) (tbl idx)
  obtain ⟨Bany, hBany_le, hAny0⟩ := SessOK.shieldB (anyInTransitBody_asym_sessOK (idOf := idOf) hKQ hBQ opW hHQ)
  obtain ⟨Brcv, hBrcv_le, hRcv0⟩ := receiveBody_of_kd_slot_substOK_le (idOf := idOf) (capK := capK) (capQ := capQ) (u := u) (jPos := N) (mSlot := N) nf la hKQ hu (lt_of_le_of_lt (Nat.le_succ N) hN1) hN1 hBK hBQ opW hHK hHQ hS hKd
  have hRem0 := removeFromTransitBody_sessOK (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) (Af := Af) (Wdf := Wdf) (idOf := idOf) (capK := capK) (u := u + 1) hBK
  let sDecS : ∀ {Γ'}, Expr (HybSrcOps ℓ Pt C encT idOf) Γ'
      (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .ct)) →
      Comp (HybSrcOps ℓ Pt C encT idOf) (slotHybIface ℓ Pt C encT) Γ' (.opt (CryptoGames.FSAEAD.Costed.bt .msg)) :=
    fun iae => Comp.query (I := slotHybIface ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
  have hBody := injectBody_hyb_ok (slotHybJudge (idOf := idOf) (Af := Af) (Wdf := Wdf) qImpl) la
    hu huMax h1w hlim1Fit (TblInv u) (TblInv (u + 1))
    (fun _ h idx => SaltSlotInv.mono le_rfl (Nat.le_succ u) le_rfl (h idx)) sDecS
    (multiMacroBundle_noMLoops _ rfl) rfl hAny0 hRcv0 hRem0
  let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
  let G := lChainPRG C.F
  refine ⟨Bany + Brcv, ⟨Nat.add_le_add hBany_le.out hBrcv_le.out⟩,
    (liftSlotHybStep_call0 nf (2 * qR + 4)
      (CryptoGames.FSAEAD.Thm5.Costed.injectBody ae G 1 1 maxForwardJumps (2 * qR + 4) N N la (some sDecS))
      (CryptoGames.FSAEAD.Thm5.Costed.injectBody (Γ := []) ae G 1 1 maxForwardJumps (2 * qR + 4) N N la (some sDecS))
      rfl (multiMacroBundle_noMLoops _ rfl)
      (Pm := fun dr =>
        (Sat (aEnc ℓ Pt) fig8PubAdT (fig8PubAdShp capQ (maxWNat w)) dr.1.1.1 ∧
         Sat (aEnc ℓ Pt) lctT (maxWNat w, wireSaltCtShp capQ) dr.1.1.2 ∧
         HybSessInv capK u (maxWNat w) dr.1.2) ∧ TblInv u dr.2)
      (Qm := fun _ r =>
        (Sat (aEnc ℓ Pt) (.opt (fsRrT PlainT)) ((), ((u + 1) * (maxForwardJumps + 1), (capK + 2, capK))) r.1.1 ∧
         HybSessInv capK (u + 1) (maxWNat w) r.1.2) ∧ TblInv (u + 1) r.2)
      (hBody _)).conseq
      (fun _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (fun _ _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩) le_rfl⟩

end

end HybMonadicSubroutines

end Computational.Proofs.WordRAM.Session.RouterQuerySessOKDl
