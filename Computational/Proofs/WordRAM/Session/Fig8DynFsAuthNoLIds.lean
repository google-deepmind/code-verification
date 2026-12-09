/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import noLIdsC, dynFig8RedFSAuthExt, dynBFsExt, dynBFsUExt, compileFsMultiAtomicExt, compileFsMultiDFAtomicExt, and routerQueryMacroExt appear in exported signatures

/-!
# `.lIds66`-Freeness (`noLIdsC = true`) for Multi-FS Router & Dynamic `#47` / `#56` / `#59` (`Fig8DynFsAuthNoLIds`)

**Not trusted.** Proves that `routerQueryMacroExt`, `compileFsMultiAtomicExt`,
`compileFsMultiDFAtomicExt`, and all three phases (`init`, `handle`, `finish`) of
`dynFig8RedFSAuthExt` (`#47`), `dynBFsExt` (`#56`), and `dynBFsUExt` (`#59`) satisfy
`noLIdsC = true` (zero `.lIds66` nodes; `slotSaltEncC` / `slotSaltDecC` only invoke `.inl _`
`OtccaOp`s, never `.inr (.inr .idsOf)`). Consequently:

* `ElimDynTransferEval.maxLIdsC_eq_zero_of_noLIds` gives `maxLIdsC = 0` on every phase, so
  `exactX_liftC_elimDynComp_le` adds **zero** `exprExtra` overhead (`+ 0`) on `#47`, `#56`, and
  `#59`;
* `DynIdBase.elimDynComp_cost_le_of_noLIds` gives `1×` step-cost nonincrease on every phase.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASort DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag prngSMCodec prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoVerification.E2E (Bytes)
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops OTCCATag Sig Ty UniformSamplerTag
  Var atomicBaseSamplers atomicFig8Ops atomicFsOps atomicSig coinOnlyBaseIface fsaeadHeaderIface
  slotOtccaTargetIface)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1
  compilePureComp compilePureExpr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters callAdaptR)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp envFst2 envId1
  envSwapFst2 exprWk1 fsaeadMultiAtomicIface liftEnv1 liftEnv2 liftEnvFold
  liftEnvFst liftEnvMk3 liftEnvPred2 realCrStep routerStTy
  slotCrStep substExpr substNoQueryComp substQueryComp substQueryRed toFsTag)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdOf dynExtOps dynPartyIdKeyE
  liftStaticC liftStaticE noLIdsC noLIdsE)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt bFsURawExt ckaDFToFig8AdaptersExt ckaToFig8AdaptersExt
  compileFsMultiAtomicExt compileFsMultiDFAtomicExt compilePureAuxRedLift dummyFsStage2AtomicProgExt
  dynBFsExt dynBFsUExt dynFig8RedFSAuthExt ensureSessInitExt fig8RedFSAuthRawExt
  hybOpMacroExt initHybSessStExprExt initRealSessCompExt initSlotSessCompExt liftBaseSampExt
  liftFsCoinCompExt liftFsExprExt liftFsSlotCompExt liftNoQuerySlotCompExt liftSlotHybStepExt
  multiMacroBundleExt prgZeroMacroBundleExt realChStepExt realCsStepExt realDlStepExt realIjStepExt
  realTrStepExt redFSAuthDFCasePaperMultiAtomicProgExt routerQueryMacroExt runLazyPubSessExt
  slotChStepExt slotCsStepExt slotDlStepExt slotIjStepExt slotOtccaImplExt slotSwMacroBundleExt
  slotTrStepExt swOpMacroExt)

namespace Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds

/-! ## §1. Generic Structural Preservation of `noLIdsE` / `noLIdsC` -/

theorem noLIdsE_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (dynExtOps O) Γ t),
      noLIdsE (e.renameM ξ) = noLIdsE e := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | op o _ ih => rcases o with _ | (_ | _) <;> simp only [Expr.renameM, noLIdsE, ih]
  | _ => simp only [Expr.renameM, noLIdsE, *]

theorem noLIdsC_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp (dynExtOps O) I Γ t),
      noLIdsC (c.renameM ξ) = noLIdsC c := by
  intro Γ Δ t ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, noLIdsC, noLIdsE_renameM, *]

private theorem noLIdsE_liftStaticE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      noLIdsE (liftStaticE e) = true := by
  intro Γ t e
  induction e <;> simp only [liftStaticE, noLIdsE, Bool.and_self, *]

private theorem noLIdsC_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      noLIdsC (liftStaticC c) = true := by
  intro Γ t c
  induction c <;> simp only [liftStaticC, noLIdsC, noLIdsE_liftStaticE, Bool.and_self, *]

private theorem exprOps_true {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps (fun _ => True) e := by
  intro Γ t e
  induction e <;> simp only [ExprOps, and_self, *]

private theorem compOps_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps (fun _ => True) c := by
  intro Γ t c
  induction c <;> simp only [CompOps, exprOps_true, and_self, *]

private theorem noLIdsE_compilePureExpr_of_ops {ℓ : ℕ} {Pt : Type} {S₁ : Sig} {O₁ : Ops S₁}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T} (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂)
    {P : O₁.Op → Prop} (hOp : ∀ o, P o → noLIdsE (M.opMacro o) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      ExprOps P e → noLIdsE (compilePureExpr M e) = true := by
  intro Γ t e h
  induction e with
  | op o _ ih =>
      simp only [compilePureExpr, Expr.wkTop1, noLIdsE, ih h.2, noLIdsE_renameM, hOp o h.1,
        Bool.and_self]
  | _ =>
      dsimp only [ExprOps] at h
      simp_all only [compilePureExpr, noLIdsE, Bool.and_self]

private theorem noLIdsC_compilePureComp_of_ops {ℓ : ℕ} {Pt : Type} {S₁ : Sig} {O₁ : Ops S₁}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T} (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂)
    {P : O₁.Op → Prop} (hOp : ∀ o, P o → noLIdsE (M.opMacro o) = true)
    (hSamp : ∀ s, noLIdsC (M.sampMacro s) = true)
    (hQ : ∀ g, noLIdsC (M.queryMacro g) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      CompOps P c → noLIdsC (compilePureComp M c) = true := by
  intro Γ t c h
  induction c with
  | ret e => exact noLIdsE_compilePureExpr_of_ops M hOp e h
  | sample s e =>
      simp only [compilePureComp, compWkTop1, noLIdsC, noLIdsE_compilePureExpr_of_ops M hOp e h,
        noLIdsC_renameM, hSamp s, Bool.and_self]
  | query g e =>
      simp only [compilePureComp, compWkTop1, noLIdsC, noLIdsE_compilePureExpr_of_ops M hOp e h,
        noLIdsC_renameM, hQ g, Bool.and_self]
  | _ =>
      dsimp only [CompOps] at h
      simp_all only [compilePureComp, noLIdsC, noLIdsE_compilePureExpr_of_ops M hOp, Bool.and_self]

/-! ## §2. `substExpr` / `substNoQueryComp` / `substQueryComp` / `substQueryRed` Preservation -/

section SubstPreservation

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}

private theorem noLIdsE_exprWk1 {a t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (dynExtOps O) Γ t) : noLIdsE (exprWk1 (a := a) e) = noLIdsE e :=
  noLIdsE_renameM _ e

private theorem noLIdsE_liftEnv1 {a : Ty (atomicSig ℓ Pt)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noLIdsE (liftEnv1 envMap v) = true
  | _, .zero => rfl
  | _, .succ w => by rw [liftEnv1, noLIdsE_exprWk1, h w]

private theorem noLIdsE_liftEnv2 {a b : Ty (atomicSig ℓ Pt)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), noLIdsE (liftEnv2 envMap v) = true
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ w) => by rw [liftEnv2, noLIdsE_exprWk1, noLIdsE_exprWk1, h w]

private theorem noLIdsE_liftEnvFst {a rStTy : Ty (atomicSig ℓ Pt)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noLIdsE (liftEnvFst (rStTy := rStTy) envMap v) = true
  | _, .zero => rfl
  | _, .succ w => by rw [liftEnvFst, noLIdsE_exprWk1, h w]

private theorem noLIdsE_liftEnvFold {a b rStTy : Ty (atomicSig ℓ Pt)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), noLIdsE (liftEnvFold (rStTy := rStTy) envMap v) = true
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ w) => by rw [liftEnvFold, noLIdsE_exprWk1, noLIdsE_exprWk1, h w]

private theorem noLIdsE_liftEnvPred2 {a x : Ty (atomicSig ℓ Pt)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noLIdsE (liftEnvPred2 (x := x) envMap v) = true
  | _, .zero => rfl
  | _, .succ w => by rw [liftEnvPred2, noLIdsE_exprWk1, noLIdsE_exprWk1, h w]

private theorem noLIdsE_liftEnvMk3 {a y x : Ty (atomicSig ℓ Pt)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noLIdsE (liftEnvMk3 (y := y) (x := x) envMap v) = true
  | _, .zero => rfl
  | _, .succ w => by rw [liftEnvMk3, noLIdsE_exprWk1, noLIdsE_exprWk1, noLIdsE_exprWk1, h w]

private theorem noLIdsE_substExpr :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
      (_ : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true)
      (e : Expr (dynExtOps O) Γ t),
      noLIdsE e = true → noLIdsE (substExpr envMap e) = true := by
  intro Γ Δ t envMap hEnv e h
  induction e generalizing Δ with
  | var v => exact hEnv v
  | op o _ ih =>
      rcases o with _ | (_ | _)
      · exact ih hEnv h
      · exact ih hEnv h
      · exact nomatch h
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, iha hEnv h.1, ihb (noLIdsE_liftEnv1 hEnv) h.2, Bool.and_self]
  | caseOpt _ _ _ ihc iha ihb =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, ihc hEnv h.1.1, iha hEnv h.1.2,
        ihb (noLIdsE_liftEnv1 hEnv) h.2, Bool.and_self]
  | caseSum _ _ _ ihc iha ihb =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, ihc hEnv h.1.1, iha (noLIdsE_liftEnv1 hEnv) h.1.2,
        ihb (noLIdsE_liftEnv1 hEnv) h.2, Bool.and_self]
  | foldrB _ _ _ _ ihl ihz ihf =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, ihl hEnv h.1.1, ihz hEnv h.1.2,
        ihf (noLIdsE_liftEnv2 hEnv) h.2, Bool.and_self]
  | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih hEnv h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, iha hEnv h.1, ihb hEnv h.2, Bool.and_self]
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, ihc hEnv h.1.1, iha hEnv h.1.2, ihb hEnv h.2, Bool.and_self]

private theorem noLIdsC_substNoQueryComp
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (dynExtOps O) Δ (I₁.smp.sDom s) → Comp (dynExtOps O) I₂ Δ (I₁.smp.sTy s))
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))}
      (e : Expr (dynExtOps O) Δ (I₁.smp.sDom s)),
      noLIdsE e = true → noLIdsC (mapSamp s e) = true) :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
      (_ : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true)
      (c : Comp (dynExtOps O) I₁ Γ t)
      (hq0 : c.queries (fun _ => 1) (fun _ => 0) = 0),
      noLIdsC c = true → noLIdsC (substNoQueryComp mapSamp envMap c hq0) = true := by
  intro Γ Δ t envMap hEnv c hq0 h
  induction c generalizing Δ with
  | ret e => exact noLIdsE_substExpr hEnv e h
  | bind _ _ ihc ihk =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, ihc hEnv _ h.1, ihk (noLIdsE_liftEnv1 hEnv) _ h.2,
        Bool.and_self]
  | ite b _ _ ihc ihd =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        ihc hEnv _ h.1.2, ihd hEnv _ h.2, Bool.and_self]
  | caseOpt b _ _ ihc ihd =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        ihc hEnv _ h.1.2, ihd (noLIdsE_liftEnv1 hEnv) _ h.2, Bool.and_self]
  | caseSum b _ _ ihc ihd =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        ihc (noLIdsE_liftEnv1 hEnv) _ h.1.2, ihd (noLIdsE_liftEnv1 hEnv) _ h.2, Bool.and_self]
  | sample s e => exact hSamp s _ (noLIdsE_substExpr hEnv e h)
  | query _ _ => simp [Comp.queries] at hq0
  | iter k e _ ih | findM k e _ ih | anyM k e _ ih | mapM k e _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      cases k with
      | zero => simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv e h.1]; rfl
      | succ k =>
          simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv e h.1,
            ih (noLIdsE_liftEnv1 hEnv) _ h.2, Bool.and_self]
  | foldM k l z _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      cases k with
      | zero =>
          simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv l h.1.1,
            noLIdsE_substExpr hEnv z h.1.2]; rfl
      | succ k =>
          simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv l h.1.1,
            noLIdsE_substExpr hEnv z h.1.2, ih (noLIdsE_liftEnv2 hEnv) _ h.2, Bool.and_self]
  | consumeFirstM k l _ mk ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      cases k with
      | zero => simp only [substNoQueryComp, noLIdsC]; rfl
      | succ k =>
          simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv l h.1.1,
            ih (noLIdsE_liftEnv1 hEnv) _ h.1.2, noLIdsE_substExpr (noLIdsE_liftEnv1 hEnv) mk h.2,
            Bool.and_self]

private theorem noLIdsE_snd_v1 {a b c : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} :
    noLIdsE (O := O)
      (.snd (.var (.succ .zero) : Expr (dynExtOps O) (a :: .prod b c :: Γ) (.prod b c))) = true :=
  rfl

private theorem noLIdsC_substQueryComp
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (atomicSig ℓ Pt) T₂}
    {rStTy : Ty (atomicSig ℓ Pt)}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr (dynExtOps O) Δ (I₁.smp.sDom s) → Comp (dynExtOps O) I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp (dynExtOps O) I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))}
      (e : Expr (dynExtOps O) Δ (I₁.smp.sDom s)),
      noLIdsE e = true → noLIdsC (mapSamp s e) = true)
    (hQ : ∀ g, noLIdsC (qImpl g) = true) :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
      (_ : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true)
      (c : Comp (dynExtOps O) I₁ Γ t)
      (rExpr : Expr (dynExtOps O) Δ rStTy)
      (_ : noLIdsE rExpr = true),
      noLIdsC c = true → noLIdsC (substQueryComp mapSamp qImpl envMap rExpr c) = true := by
  intro Γ Δ t envMap hEnv c rExpr hr h
  induction c generalizing Δ with
  | ret e =>
      simp only [substQueryComp, noLIdsC, noLIdsE, noLIdsE_substExpr hEnv e h, hr, Bool.and_self]
  | bind _ _ ihc ihk =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC, ihc hEnv rExpr hr h.1,
        ihk (noLIdsE_liftEnvFst hEnv) (.snd (.var .zero)) rfl h.2, Bool.and_self]
  | ite b _ _ ihc ihd =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        ihc hEnv rExpr hr h.1.2, ihd hEnv rExpr hr h.2, Bool.and_self]
  | caseOpt b _ _ ihc ihd =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        ihc hEnv rExpr hr h.1.2,
        ihd (noLIdsE_liftEnv1 hEnv) (exprWk1 rExpr) (by rw [noLIdsE_exprWk1, hr]) h.2,
        Bool.and_self]
  | caseSum b _ _ ihc ihd =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        ihc (noLIdsE_liftEnv1 hEnv) (exprWk1 rExpr) (by rw [noLIdsE_exprWk1, hr]) h.1.2,
        ihd (noLIdsE_liftEnv1 hEnv) (exprWk1 rExpr) (by rw [noLIdsE_exprWk1, hr]) h.2,
        Bool.and_self]
  | sample s e =>
      simp only [substQueryComp, noLIdsC, noLIdsE, hSamp s _ (noLIdsE_substExpr hEnv e h),
        noLIdsE_exprWk1, hr]; rfl
  | query g e =>
      simp only [substQueryComp, callBinaryComp, noLIdsC, noLIdsE, noLIdsE_substExpr hEnv e h, hr,
        noLIdsC_renameM, hQ g]; rfl
  | iter _ e _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC, noLIdsE, noLIdsE_substExpr hEnv e h.1, hr,
        ih (noLIdsE_liftEnvFst hEnv) (.snd (.var .zero)) rfl h.2, Bool.and_self]
  | foldM _ l z _ ih =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC, noLIdsE, noLIdsE_substExpr hEnv l h.1.1,
        noLIdsE_substExpr hEnv z h.1.2, hr,
        ih (noLIdsE_liftEnvFold hEnv) (.snd (.var (.succ .zero))) rfl h.2, Bool.and_self]
  | findM k l _ ih | anyM k l _ ih | mapM k l _ ih =>
      cases k with
      | zero => simp only [substQueryComp, noLIdsC, noLIdsE, hr]; rfl
      | succ k =>
          simp only [noLIdsC, Bool.and_eq_true] at h
          dsimp only [substQueryComp]
          split_ifs with hc0
          · simp only [noLIdsC, noLIdsE,
              noLIdsC_substNoQueryComp mapSamp hSamp hEnv _ hc0 (by simp [noLIdsC, h.1, h.2]),
              noLIdsE_exprWk1, hr]; rfl
          · simp only [noLIdsC, noLIdsE, noLIdsE_substExpr hEnv l h.1, hr,
              ih (noLIdsE_liftEnvPred2 hEnv) (.snd (.var (.succ .zero))) noLIdsE_snd_v1 h.2]; rfl
  | consumeFirstM k l _ mk ih =>
      cases k with
      | zero => simp only [substQueryComp, noLIdsC, noLIdsE, hr]; rfl
      | succ k =>
          simp only [noLIdsC, Bool.and_eq_true] at h
          dsimp only [substQueryComp]
          split_ifs with hc0
          · simp only [noLIdsC, noLIdsE,
              noLIdsC_substNoQueryComp mapSamp hSamp hEnv _ hc0
                (by simp [noLIdsC, h.1.1, h.1.2, h.2]),
              noLIdsE_exprWk1, hr]; rfl
          · simp only [noLIdsC, noLIdsE, noLIdsE_substExpr hEnv l h.1.1, hr,
              ih (noLIdsE_liftEnvPred2 hEnv) (.snd (.var (.succ .zero))) noLIdsE_snd_v1 h.1.2,
              noLIdsE_substExpr (noLIdsE_liftEnvMk3 hEnv) mk h.2]; rfl

end SubstPreservation

/-! ## §3. Concrete `noLIdsE` / `noLIdsC` on FS AEAD Macros, `slotOtccaImplExt`, & `routerQueryMacroExt` -/

/-- All three phases (`init`, `handle`, `finish`) of a 1-stage `CostedReduction` contain zero
    `.lIds66` nodes (`noLIdsC = true`). -/
@[expose] def NoLIdsRed {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) : Prop :=
  noLIdsC R.init = true ∧ noLIdsC R.handle = true ∧ noLIdsC R.finish = true

section ConcreteRouter

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noLIdsE_aeadKEncExprExt :
    noLIdsE (aeadKEncExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [aeadKEncExprExt, dynPartyIdKeyE, noLIdsE]
  simp only [noLIdsE_liftStaticE]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noLIdsE_aeadKDecExprExt :
    noLIdsE (aeadKDecExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [aeadKDecExprExt, dynPartyIdKeyE, noLIdsE]
  simp only [noLIdsE_liftStaticE]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noLIdsE_aeadREncExprExt :
    noLIdsE (aeadREncExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [aeadREncExprExt, noLIdsE]
  simp only [noLIdsE_liftStaticE, noLIdsE_renameM, noLIdsE_aeadKEncExprExt]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noLIdsE_aeadRDecExprExt :
    noLIdsE (aeadRDecExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [aeadRDecExprExt, noLIdsE]
  simp only [noLIdsE_liftStaticE, noLIdsE_renameM, noLIdsE_aeadKDecExprExt]; rfl

omit [Zero Pt] [SampleableType Pt] in
private theorem noLIdsE_hybOpMacroExt (o) :
    noLIdsE (hybOpMacroExt (Pt := Pt) ℓ C encT o) = true := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  case inr.enc => exact noLIdsE_aeadREncExprExt ℓ Pt C encT
  case inr.dec => exact noLIdsE_aeadRDecExprExt ℓ Pt C encT
  case inr.saltOf => rfl
  case inr.eqSalt => rfl
  all_goals exact noLIdsE_liftStaticE _

omit [Zero Pt] [SampleableType Pt] in
private theorem noLIdsE_swOpMacroExt_of_inl (o)
    (h : Sum.elim (fun _ => True) (fun _ => False) o) :
    noLIdsE (swOpMacroExt (Pt := Pt) ℓ C encT o) = true := by
  rcases o with o₁ | _
  · cases o₁
    · exact noLIdsE_aeadKEncExprExt ℓ Pt C encT
    · exact noLIdsE_aeadKDecExprExt ℓ Pt C encT
    all_goals exact noLIdsE_liftStaticE _
  · exact h.elim

omit [Zero Pt] [SampleableType Pt] in
private theorem compOps_inl_slotSaltEncC (qSim : ℕ) :
    CompOps (Sum.elim (fun _ => True) (fun _ => False))
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Pt := Pt) (Γ := [])
        C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim) := by
  simp [CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC,
    CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotMsgKeyC,
    CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotIdealC,
    CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
    CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
    CryptoGames.Ratchet.LibsignalInst.Costed.encKE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, CompOps, ExprOps]

omit [Zero Pt] [SampleableType Pt] in
private theorem compOps_inl_slotSaltDecC (nf : Bool) (qSim : ℕ) :
    CompOps (Sum.elim (fun _ => True) (fun _ => False))
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Pt := Pt) (Γ := [])
        C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim) := by
  cases nf <;>
    simp [CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC,
      CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC,
      CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotMsgKeyC,
      CryptoGames.Ratchet.LibsignalInst.Costed.orE,
      CryptoGames.Ratchet.LibsignalInst.Costed.isSlotChalSaltE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqChalSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqCE,
      CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, CompOps, ExprOps]

omit [SampleableType Pt] in
theorem noLIdsE_liftFsExprExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t),
      noLIdsE (liftFsExprExt ℓ Pt C Dh encPt encT lam e) = noLIdsE e := by
  intro Γ t e
  induction e with
  | op o _ ih => rcases o with _ | (_ | _) <;> (simp only [liftFsExprExt, noLIdsE]; try exact ih)
  | _ => simp only [liftFsExprExt, noLIdsE, *]

private theorem noLIdsC_liftBaseSampExt {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag ReductionDsl.AtomicBaseUnif)
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ
      ((atomicBaseSamplers ℓ Pt).sDom s)) :
    noLIdsC (liftBaseSampExt ℓ Pt C Dh encPt encT lam s e) = noLIdsE e := by
  rcases s with _ | _ | (_ | _ | _) <;> rfl

private theorem noLIdsC_liftFsCoinCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      noLIdsC (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) = noLIdsC c := by
  intro Γ t c
  induction c with
  | sample s e =>
      dsimp only [liftFsCoinCompExt]
      rw [noLIdsC_liftBaseSampExt, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam e]; rfl
  | query g _ => exact nomatch g
  | _ => simp only [liftFsCoinCompExt, noLIdsC, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam, *]

omit [SampleableType Pt] in
private theorem noLIdsC_liftFsSlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      noLIdsC (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = noLIdsC c := by
  intro Γ t c
  induction c <;>
    simp only [liftFsSlotCompExt, noLIdsC, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam, *]

private theorem noLIdsC_liftNoQuerySlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      noLIdsC c = true →
      noLIdsC (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) = true := by
  intro Γ t c h
  induction c with
  | sample s e =>
      dsimp only [liftNoQuerySlotCompExt]
      rw [noLIdsC_liftBaseSampExt, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam e]; exact h
  | query g _ => cases g <;> rfl
  | _ =>
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp_all only [liftNoQuerySlotCompExt, noLIdsC,
        noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam, Bool.and_self]

omit [Zero Pt] [SampleableType Pt] in
private theorem noLIdsC_prgZeroCompile {Γ t} (c : Comp _ _ Γ t) :
    noLIdsC (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
  noLIdsC_compilePureComp_of_ops (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
    (fun o _ => noLIdsE_hybOpMacroExt ℓ Pt C encT o)
    (fun _ => noLIdsC_liftStaticC _) (fun _ => noLIdsC_liftStaticC _) c (compOps_true c)

omit [Zero Pt] [SampleableType Pt] in
private theorem noLIdsC_multiCompile {Γ t} (c : Comp _ _ Γ t) :
    noLIdsC (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
  noLIdsC_compilePureComp_of_ops (multiMacroBundleExt (Pt := Pt) ℓ C encT)
    (fun o _ => noLIdsE_hybOpMacroExt ℓ Pt C encT o)
    (fun _ => noLIdsC_liftStaticC _) (fun _ => noLIdsC_liftStaticC _) c (compOps_true c)

omit [SampleableType Pt] in
private theorem noLIdsE_initHybSessStExprExt :
    noLIdsE (initHybSessStExprExt ℓ Pt C Dh encPt encT lam) = true := by
  unfold initHybSessStExprExt
  exact (noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam _).trans
    (noLIdsE_compilePureExpr_of_ops (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (fun o _ => noLIdsE_hybOpMacroExt ℓ Pt C encT o) _ (exprOps_true _))

private theorem noLIdsC_slotOtccaImplExt (nf : Bool) (qSim : ℕ) (g : OTCCATag) :
    noLIdsC (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim g) = true := by
  have hLift : ∀ {Γ t} (c : Comp _ _ Γ t),
      CompOps (Sum.elim (fun _ => True) (fun _ => False)) c →
      noLIdsC (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) = true :=
    fun c hc => noLIdsC_liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam _
      (noLIdsC_compilePureComp_of_ops (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (noLIdsE_swOpMacroExt_of_inl ℓ Pt C encT)
        (fun _ => noLIdsC_liftStaticC _) (fun _ => noLIdsC_liftStaticC _) c hc)
  cases g with
  | enc =>
      have h0 := hLift _ (compOps_inl_slotSaltEncC ℓ Pt C encT qSim)
      dsimp only [slotOtccaImplExt]
      generalize liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none _ = stepC at h0 ⊢
      dsimp only [noLIdsC, noLIdsE]; erw [noLIdsC_renameM]; rw [h0]; rfl
  | dec =>
      have h0 := hLift _ (compOps_inl_slotSaltDecC ℓ Pt C encT nf qSim)
      dsimp only [slotOtccaImplExt]
      generalize liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none _ = stepC at h0 ⊢
      dsimp only [noLIdsC, noLIdsE]; erw [noLIdsC_renameM]; rw [h0]; rfl

private theorem noLIdsC_liftSlotHybStepExt {qTy rTy} (nf : Bool) (qSim : ℕ)
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [qTy, _] (.prod rTy _))
    (hc : noLIdsC c = true) :
    noLIdsC (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim c) = true := by
  dsimp only [liftSlotHybStepExt, noLIdsC, noLIdsE]
  have hSub := noLIdsC_substQueryComp
    (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
    (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim)
    (fun s {_} e he => by rw [noLIdsC_liftBaseSampExt, he])
    (noLIdsC_slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim)
    (envMap := envSwapFst2)
    (fun _ v => by rcases v with _ | (_ | v); rfl; rfl; nomatch v)
    (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c)
    (.snd (.var (.succ .zero))) rfl
    (by rw [noLIdsC_liftFsSlotCompExt ℓ Pt C Dh encPt encT lam, hc])
  rw [hSub]; rfl

theorem noLIdsC_routerQueryMacroExt (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    noLIdsC (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) = true := by
  have hInitR : noLIdsC (initRealSessCompExt ℓ Pt C Dh encPt encT lam) = true := by
    simp [initRealSessCompExt, noLIdsC, noLIdsE, noLIdsE_initHybSessStExprExt]
  have hInitS : noLIdsC (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) = true := by
    simp [initSlotSessCompExt, noLIdsC, noLIdsE, noLIdsE_initHybSessStExprExt, noLIdsE_liftStaticE]
  have hEnsure {sTy} (mk : Comp _ _ [] sTy) (hm : noLIdsC mk = true) :
      noLIdsC (ensureSessInitExt ℓ Pt C Dh encPt encT lam mk) = true := by
    simp [ensureSessInitExt, noLIdsC, noLIdsE, noLIdsC_renameM, hm]
  have hLazy {sTy} {mk trS chS csS crS dlS ijS}
      (hmk : noLIdsC mk = true) (htr : noLIdsC trS = true) (hch : noLIdsC chS = true)
      (hcs : noLIdsC csS = true) (hcr : noLIdsC crS = true) (hdl : noLIdsC dlS = true)
      (hij : noLIdsC ijS = true) (fg : ReductionDsl.FSAEADTag) :
      noLIdsC (runLazyPubSessExt (sTy := sTy) ℓ Pt C Dh encPt encT lam
        mk trS chS csS crS dlS ijS fg) = true := by
    cases fg <;>
      simp [runLazyPubSessExt, noLIdsC, noLIdsE, noLIdsC_renameM, noLIdsE_liftStaticE,
        hEnsure mk hmk, htr, hch, hcs, hcr, hdl, hij]
  have hRealStep {Γ t} (c : Comp _ _ Γ t) :
      noLIdsC (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
        (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c)) = true :=
    (noLIdsC_liftFsCoinCompExt ℓ Pt C Dh encPt encT lam _).trans
      (noLIdsC_prgZeroCompile ℓ Pt C encT _)
  have hSlotStep {qTy rTy} (a : Bool) (b : ℕ) (c : Comp _ _ [qTy, _] (.prod rTy _)) :
      noLIdsC (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam a b
        (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c)) = true :=
    noLIdsC_liftSlotHybStepExt ℓ Pt C Dh encPt encT lam a b _
      (noLIdsC_multiCompile ℓ Pt C encT _)
  have hRealCs (qSim : ℕ) (la' : Bool) :
      noLIdsC (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la') = true :=
    hRealStep _
  have hRealAll (jP mS : ℕ) : noLIdsC (runLazyPubSessExt ℓ Pt C Dh encPt encT lam
      (initRealSessCompExt ℓ Pt C Dh encPt encT lam)
      (realTrStepExt ℓ Pt C Dh encPt encT lam jP mS)
      (realChStepExt ℓ Pt C Dh encPt encT lam jP mS)
      (realCsStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) la)
      (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam))
      (realDlStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) jP mS la)
      (realIjStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) jP mS la)
      (toFsTag g)) = true :=
    hLazy hInitR (hRealStep _) (hRealStep _) (hRealCs _ _) (noLIdsC_liftStaticC _)
      (hRealStep _) (hRealStep _) (toFsTag g)
  have hSlotAll (st : Bool) : noLIdsC (runLazyPubSessExt ℓ Pt C Dh encPt encT lam
      (initSlotSessCompExt ℓ Pt C Dh encPt encT lam)
      (slotTrStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4) (authHopCutoff maxForwardJumps qR la))
      (slotChStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4) (authHopCutoff maxForwardJumps qR la))
      (slotCsStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) la)
      (liftStaticC (slotCrStep ℓ Pt C Dh encPt encT lam))
      (slotDlStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4) (authHopCutoff maxForwardJumps qR la) la)
      (slotIjStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4) (authHopCutoff maxForwardJumps qR la) la)
      (toFsTag g)) = true :=
    hLazy hInitS
      (by dsimp only [slotTrStepExt]; exact hSlotStep _ _ _)
      (by dsimp only [slotChStepExt]; exact hSlotStep _ _ _)
      (by simp [slotCsStepExt, noLIdsC, noLIdsE, noLIdsC_renameM, hRealCs])
      (noLIdsC_liftStaticC _)
      (by dsimp only [slotDlStepExt]; exact hSlotStep _ _ _)
      (by dsimp only [slotIjStepExt]; exact hSlotStep _ _ _) (toFsTag g)
  unfold routerQueryMacroExt
  cases stage <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, noLIdsC, noLIdsE, noLIdsC_renameM]
     rw [hRealAll, hSlotAll]; rfl)

/-! ## §4. `compileFsMulti{,DF}AtomicExt` & `#47` / `#56` / `#59` Phase Closers -/

omit [SampleableType Pt] in
private theorem noLIdsRed_compilePureAuxRedLift {ι₂ κ : Type} {T₂ : OracleSpec ι₂}
    {I₂ : Iface (atomicSig ℓ Pt) T₂} {G : OracleSpec κ}
    {C₁ : GameCodec (CryptoGames.CKA.ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) G}
    {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (fSort : CKASort → Ty (atomicSig ℓ Pt))
    (A : PureAuxAdapters (S₁ := CryptoGames.CKA.ckaSig (BitVec 256)
      (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
      (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      fSort (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      C₁ C₂ (.prod ReductionDsl.IdKey ReductionDsl.IdKey)
      .unit .unit .bool .bool .unit .unit .bool .bool)
    (hSplit : noLIdsE A.splitIn = true) (hAIn : noLIdsE A.adaptAIn = true)
    (hQ : noLIdsE A.adaptQ = true) (hR : noLIdsE A.adaptR = true)
    (hAOut : noLIdsE A.adaptAOut = true) (hOut : noLIdsE A.adaptOut = true)
    (σ₀ : Ty (CryptoGames.CKA.ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
    (cInit cHdl cFin) :
    NoLIdsRed (compilePureAuxRedLift (I₂ := I₂) ℓ Pt C Dh encPt encT lam
      fSort A σ₀ cInit cHdl cFin) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [compilePureAuxRedLift, Comp.wkTop2, Expr.wkTop1, noLIdsC, noLIdsE]
    simp only [hSplit, noLIdsC_renameM, noLIdsC_liftStaticC, noLIdsE_renameM, hAIn]; rfl
  · dsimp only [compilePureAuxRedLift, Comp.wkTop3, Expr.wkTop1, callAdaptR, noLIdsC, noLIdsE]
    simp only [noLIdsE_renameM, hQ, noLIdsC_renameM, noLIdsC_liftStaticC, hR]; rfl
  · dsimp only [compilePureAuxRedLift, Comp.wkTop3, Expr.wkTop1, noLIdsC, noLIdsE]
    simp only [noLIdsE_renameM, hAOut, noLIdsC_renameM, noLIdsC_liftStaticC, hOut]; rfl

private theorem noLIdsRed_substRouter {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (fsaeadMultiAtomicIface ℓ Pt qep qR B0) G Cd .unit .unit .bool .bool)
    (hR : NoLIdsRed R) (rInit : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) [.unit] (routerStTy ℓ Pt))
    (hrInit : noLIdsE rInit = true) :
    NoLIdsRed (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (I₂ := fsaeadHeaderIface ℓ Pt) rInit
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) R) := by
  obtain ⟨hI0, hH0, hF0⟩ := hR
  have hSub {Γ Δ t} {envMap : ∀ ⦃u⦄, Var Γ u → Expr _ Δ u}
      (hE : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true)
      (c : Comp _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t)
      (rE : Expr _ Δ (routerStTy ℓ Pt)) (hr : noLIdsE rE = true) (hc : noLIdsC c = true) :
      noLIdsC (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) envMap rE c) = true :=
    noLIdsC_substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
      (I₂ := fsaeadHeaderIface ℓ Pt)
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
      (fun _ {_} _ he => he)
      (noLIdsC_routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) hE c rE hr hc
  have hEnvId : ∀ ⦃u⦄ (v : Var [.unit] u),
      noLIdsE (envId1 (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) v) = true := by
    rintro _ (_ | v); rfl; nomatch v
  have hEnvF2 {a b} : ∀ ⦃u⦄ (v : Var [a, b] u),
      noLIdsE (envFst2 (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (r := routerStTy ℓ Pt) v) = true := by
    rintro _ (_ | (_ | v)); rfl; rfl; nomatch v
  refine ⟨?_, ?_, ?_⟩
  · simp only [substQueryRed, noLIdsC, noLIdsE, hSub hEnvId _ _ hrInit hI0]; rfl
  · simp only [substQueryRed, noLIdsC, noLIdsE, hSub hEnvF2 _ (.snd (.var .zero)) rfl hH0]; rfl
  · simp only [substQueryRed, noLIdsC, noLIdsE, hSub hEnvF2 _ (.snd (.var .zero)) rfl hF0]; rfl

theorem noLIdsRed_compileFsMultiAtomicExt (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool) :
    NoLIdsRed (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀) := by
  dsimp only [compileFsMultiAtomicExt]
  split_ifs
  · exact noLIdsRed_substRouter ℓ Pt C Dh encPt encT lam stage la j qep qR B0 _
      (noLIdsRed_compilePureAuxRedLift ℓ Pt C Dh encPt encT lam _
        (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam)
        rfl rfl (noLIdsE_liftStaticE _) (noLIdsE_liftStaticE _) rfl rfl R₀.σ _ _ _)
      _ (noLIdsE_liftStaticE _)
  · exact ⟨rfl, rfl, rfl⟩

theorem noLIdsRed_compileFsMultiDFAtomicExt (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool) :
    NoLIdsRed (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀) := by
  dsimp only [compileFsMultiDFAtomicExt]
  split_ifs
  · exact noLIdsRed_substRouter ℓ Pt C Dh encPt encT lam stage la j qep qR B0 _
      (noLIdsRed_compilePureAuxRedLift ℓ Pt C Dh encPt encT lam _
        (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam)
        rfl rfl (noLIdsE_liftStaticE _) (noLIdsE_liftStaticE _) rfl rfl R₀.σ _ _ _)
      _ (noLIdsE_liftStaticE _)
  · exact ⟨rfl, rfl, rfl⟩

private theorem noLIdsRed_dummyFsStage2AtomicProgExt :
    NoLIdsRed (dummyFsStage2AtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam) := by
  dsimp only [dummyFsStage2AtomicProgExt, Computational.Proofs.ReductionDsl.MacroLift.guardRed]
  split_ifs
  · exact noLIdsRed_compilePureAuxRedLift ℓ Pt C Dh encPt encT lam _ _
      rfl rfl (noLIdsE_liftStaticE _) (noLIdsE_liftStaticE _) rfl rfl .unit _ _ _
  · dsimp only [NoLIdsRed, Computational.Proofs.ReductionDsl.MacroLift.dummyRed,
      Expr.wkClosed, noLIdsC, noLIdsE]
    simp only [noLIdsE_renameM]; exact ⟨rfl, rfl, rfl⟩

/-- **All 3 phases of `dynFig8RedFSAuthExt` (`#47`) satisfy `noLIdsC = true` (`maxLIdsC = 0`)!** -/
theorem noLIdsRed_dynFig8RedFSAuthExt (qep q : ℕ) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (t : ℕ) :
    NoLIdsRed (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  dsimp only [dynFig8RedFSAuthExt, fig8RedFSAuthRawExt]
  split_ifs
  · exact noLIdsRed_compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la _ _ _ _ _
  · exact noLIdsRed_compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la _ _ _ _ _
  · exact ⟨noLIdsC_liftStaticC _, noLIdsC_liftStaticC _, noLIdsC_liftStaticC _⟩

/-- **All 3 phases of `dynBFsExt` (`#56`) satisfy `noLIdsC = true` (`maxLIdsC = 0`)!** -/
theorem noLIdsRed_dynBFsExt (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    NoLIdsRed (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  have hCase (qepR : ℕ) :
      NoLIdsRed (redFSAuthDFCasePaperMultiAtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam
        stage la j (min (2 * q) (q + 2)) q qepR tL t) := by
    dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt]
    split_ifs <;> first
      | exact noLIdsRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la _ _ _ _ _
      | exact noLIdsRed_dummyFsStage2AtomicProgExt ℓ Pt C Dh encPt encT lam
  dsimp only [dynBFsExt]
  split_ifs
  · exact hCase (qep + 1)
  · exact hCase (q + 4 + 1)
  · exact ⟨noLIdsC_liftStaticC _, noLIdsC_liftStaticC _, noLIdsC_liftStaticC _⟩

/-- **All 3 phases of `dynBFsUExt` (`#59`) satisfy `noLIdsC = true` (`maxLIdsC = 0`)!** -/
theorem noLIdsRed_dynBFsUExt (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) :
    NoLIdsRed (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
  have hRaw (qepR : ℕ) :
      NoLIdsRed (bFsURawExt (Pt := Pt) ℓ C Dh encPt encT lam qepR q stage la j tL par t) := by
    dsimp only [bFsURawExt]
    split_ifs <;> first
      | exact noLIdsRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la _ _ _ _ _
      | exact noLIdsRed_dummyFsStage2AtomicProgExt ℓ Pt C Dh encPt encT lam
  dsimp only [dynBFsUExt]
  split_ifs
  · exact hRaw (qep + 1)
  · exact hRaw (q + 4 + 1)
  · exact ⟨noLIdsC_liftStaticC _, noLIdsC_liftStaticC _, noLIdsC_liftStaticC _⟩

end ConcreteRouter

end Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds
