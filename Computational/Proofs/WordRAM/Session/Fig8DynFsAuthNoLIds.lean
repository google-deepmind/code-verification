/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import noLIdsC, dynFig8RedFSAuthExt, dynBFsExt, dynBFsUExt, compileFsMultiAtomicExt, compileFsMultiDFAtomicExt, and routerQueryMacroExt appear in exported signatures
import Computational.Proofs.E2E.SessionAuthBridge
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth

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
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASort DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag prngSMCodec prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoVerification.E2E (Bytes)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops OTCCATag Sig Ty
  UniformSamplerTag Var atomicBaseSamplers atomicFig8Ops atomicFsOps atomicSig coinOnlyBaseIface
  fig8SmCodec fig8SmCodecDF fsaeadHeaderIface slotOtccaTargetIface)

namespace Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds

open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1
  compilePureComp compilePureExpr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters callAdaptR)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp envFst2 envId1
  envSwapFst2 exprWk1 fsaeadMultiAtomicIface liftEnv1 liftEnv2 liftEnvFold
  liftEnvFst liftEnvMk3 liftEnvPred2 realCrStep renEmpty renId1 renId2 renUnit2 routerStTy
  slotCrStep substExpr substNoQueryComp substQueryComp substQueryRed toFsTag)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdOf dynExtOps dynPartyIdKeyE
  liftStaticC liftStaticE noLIdsC noLIdsE)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt bFsURawExt ckaDFToFig8AdaptersExt ckaToFig8AdaptersExt
  compileFsMultiAtomicExt compileFsMultiDFAtomicExt compilePureAuxRedLift dummyFsStage2AtomicProgExt
  dynBFsExt dynBFsUExt dynFig8RedFSAuthExt ensureSessInitExt fig8RedFSAuthRawExt fig8SplitInExt
  hybOpMacroExt initHybSessStExprExt initRealSessCompExt initSlotSessCompExt liftBaseSampExt
  liftFsCoinCompExt liftFsExprExt liftFsSlotCompExt liftNoQuerySlotCompExt liftSlotHybStepExt
  multiMacroBundleExt prgZeroMacroBundleExt realChStepExt realCsStepExt realDlStepExt realIjStepExt
  realTrStepExt redFSAuthDFCasePaperMultiAtomicProgExt routerQueryMacroExt runLazyPubSessExt
  slotChStepExt slotCsStepExt slotDlStepExt slotIjStepExt slotOtccaImplExt slotSwMacroBundleExt
  slotTrStepExt swOpMacroExt)

/-! ## §1. Generic Structural Preservation of `noLIdsE` / `noLIdsC` -/

theorem noLIdsE_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (dynExtOps O) Γ t),
      noLIdsE (e.renameM ξ) = noLIdsE e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _ | _, _, _, _, .nat _
  | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .mulK _ a | _, _, _, ξ, .divK _ a | _, _, _, ξ, .modK _ a | _, _, _, ξ, .not a
  | _, _, _, ξ, .fst a | _, _, _, ξ, .snd a | _, _, _, ξ, .inl a | _, _, _, ξ, .inr a
  | _, _, _, ξ, .some a | _, _, _, ξ, .len a | _, _, _, ξ, .tconst a =>
      noLIdsE_renameM ξ a
  | _, _, _, ξ, .add a b | _, _, _, ξ, .sub a b | _, _, _, ξ, .lt a b | _, _, _, ξ, .eqN a b
  | _, _, _, ξ, .and a b | _, _, _, ξ, .pair a b | _, _, _, ξ, .cons a b | _, _, _, ξ, .take a b
  | _, _, _, ξ, .appendL _ a b | _, _, _, ξ, .tget a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ a, noLIdsE_renameM ξ b]
  | _, _, _, ξ, .letE a b | _, _, _, ξ, .findB _ a b | _, _, _, ξ, .anyB _ a b
  | _, _, _, ξ, .mapB _ a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ a, noLIdsE_renameM _ b]
  | _, _, _, ξ, .ite c a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ c, noLIdsE_renameM ξ a,
        noLIdsE_renameM ξ b]
  | _, _, _, ξ, .caseOpt c a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ c, noLIdsE_renameM ξ a,
        noLIdsE_renameM _ b]
  | _, _, _, ξ, .caseSum c a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ c, noLIdsE_renameM _ a,
        noLIdsE_renameM _ b]
  | _, _, _, ξ, .foldrB _ l z f => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ l, noLIdsE_renameM ξ z,
        noLIdsE_renameM _ f]
  | _, _, _, ξ, .tset c a b => by
      simp only [Expr.renameM, noLIdsE, noLIdsE_renameM ξ c, noLIdsE_renameM ξ a,
        noLIdsE_renameM ξ b]
  | _, _, _, ξ, .op (Sum.inl _) a => noLIdsE_renameM ξ a
  | _, _, _, ξ, .op (Sum.inr (.idKey _)) a => noLIdsE_renameM ξ a
  | _, _, _, _, .op (Sum.inr (.lIds66 _)) _ => rfl

theorem noLIdsC_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp (dynExtOps O) I Γ t),
      noLIdsC (c.renameM ξ) = noLIdsC c
  | _, _, _, ξ, .ret e | _, _, _, ξ, .sample _ e | _, _, _, ξ, .query _ e =>
      noLIdsE_renameM ξ e
  | _, _, _, ξ, .bind c k => by
      simp only [Comp.renameM, noLIdsC, noLIdsC_renameM ξ c, noLIdsC_renameM _ k]
  | _, _, _, ξ, .ite b c d => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ b, noLIdsC_renameM ξ c,
        noLIdsC_renameM ξ d]
  | _, _, _, ξ, .caseOpt b c d => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ b, noLIdsC_renameM ξ c,
        noLIdsC_renameM _ d]
  | _, _, _, ξ, .caseSum b c d => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ b, noLIdsC_renameM _ c,
        noLIdsC_renameM _ d]
  | _, _, _, ξ, .iter _ e body | _, _, _, ξ, .findM _ e body | _, _, _, ξ, .anyM _ e body
  | _, _, _, ξ, .mapM _ e body => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ e, noLIdsC_renameM _ body]
  | _, _, _, ξ, .consumeFirstM _ l p mk => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ l, noLIdsC_renameM _ p,
        noLIdsE_renameM _ mk]
  | _, _, _, ξ, .foldM _ l z f => by
      simp only [Comp.renameM, noLIdsC, noLIdsE_renameM ξ l, noLIdsE_renameM ξ z,
        noLIdsC_renameM _ f]

private theorem noLIdsE_liftStaticE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      noLIdsE (liftStaticE e) = true
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => noLIdsE_liftStaticE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      simp only [liftStaticE, noLIdsE, noLIdsE_liftStaticE a, noLIdsE_liftStaticE b, Bool.and_self]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b => by
      simp only [liftStaticE, noLIdsE, noLIdsE_liftStaticE c, noLIdsE_liftStaticE a,
        noLIdsE_liftStaticE b, Bool.and_self]

private theorem noLIdsC_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      noLIdsC (liftStaticC c) = true
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => noLIdsE_liftStaticE e
  | _, _, .bind c k => by
      simp only [liftStaticC, noLIdsC, noLIdsC_liftStaticC c, noLIdsC_liftStaticC k, Bool.and_self]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      simp only [liftStaticC, noLIdsC, noLIdsE_liftStaticE b, noLIdsC_liftStaticC c,
        noLIdsC_liftStaticC d, Bool.and_self]
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body => by
      simp only [liftStaticC, noLIdsC, noLIdsE_liftStaticE e, noLIdsC_liftStaticC body,
        Bool.and_self]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [liftStaticC, noLIdsC, noLIdsE_liftStaticE l, noLIdsC_liftStaticC p,
        noLIdsE_liftStaticE mk, Bool.and_self]
  | _, _, .foldM _ l z f => by
      simp only [liftStaticC, noLIdsC, noLIdsE_liftStaticE l, noLIdsE_liftStaticE z,
        noLIdsC_liftStaticC f, Bool.and_self]

private theorem exprOps_true {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps (fun _ => True) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => trivial
  | _, _, .op _ a => ⟨trivial, exprOps_true a⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOps_true a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => ⟨exprOps_true a, exprOps_true b⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => ⟨exprOps_true a, exprOps_true b, exprOps_true c⟩

private theorem compOps_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps (fun _ => True) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOps_true e
  | _, _, .bind c k => ⟨compOps_true c, compOps_true k⟩
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      ⟨exprOps_true b, compOps_true c, compOps_true d⟩
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      ⟨exprOps_true e, compOps_true body⟩
  | _, _, .consumeFirstM _ l p mk => ⟨exprOps_true l, compOps_true p, exprOps_true mk⟩
  | _, _, .foldM _ l z f => ⟨exprOps_true l, exprOps_true z, compOps_true f⟩

private theorem noLIdsE_compilePureExpr_of_ops {ℓ : ℕ} {Pt : Type} {S₁ : Sig} {O₁ : Ops S₁}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T} (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂)
    {P : O₁.Op → Prop} (hOp : ∀ o, P o → noLIdsE (M.opMacro o) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      ExprOps P e → noLIdsE (compilePureExpr M e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => rfl
  | _, _, .op o a, h => by
      dsimp only [compilePureExpr, Expr.wkTop1, noLIdsE]
      rw [noLIdsE_compilePureExpr_of_ops M hOp a h.2, noLIdsE_renameM, hOp o h.1, Bool.and_self]
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h =>
      noLIdsE_compilePureExpr_of_ops M hOp a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [compilePureExpr, noLIdsE, noLIdsE_compilePureExpr_of_ops M hOp a h.1,
        noLIdsE_compilePureExpr_of_ops M hOp b h.2, Bool.and_self]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      simp only [compilePureExpr, noLIdsE, noLIdsE_compilePureExpr_of_ops M hOp a h.1,
        noLIdsE_compilePureExpr_of_ops M hOp b h.2.1,
        noLIdsE_compilePureExpr_of_ops M hOp c h.2.2, Bool.and_self]

private theorem noLIdsC_compilePureComp_of_ops {ℓ : ℕ} {Pt : Type} {S₁ : Sig} {O₁ : Ops S₁}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T} (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂)
    {P : O₁.Op → Prop} (hOp : ∀ o, P o → noLIdsE (M.opMacro o) = true)
    (hSamp : ∀ s, noLIdsC (M.sampMacro s) = true)
    (hQ : ∀ g, noLIdsC (M.queryMacro g) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      CompOps P c → noLIdsC (compilePureComp M c) = true
  | _, _, .ret e, h => noLIdsE_compilePureExpr_of_ops M hOp e h
  | _, _, .bind c k, h => by
      simp only [compilePureComp, noLIdsC, noLIdsC_compilePureComp_of_ops M hOp hSamp hQ c h.1,
        noLIdsC_compilePureComp_of_ops M hOp hSamp hQ k h.2, Bool.and_self]
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => by
      simp only [compilePureComp, noLIdsC, noLIdsE_compilePureExpr_of_ops M hOp b h.1,
        noLIdsC_compilePureComp_of_ops M hOp hSamp hQ c h.2.1,
        noLIdsC_compilePureComp_of_ops M hOp hSamp hQ d h.2.2, Bool.and_self]
  | _, _, .sample s e, h => by
      dsimp only [compilePureComp, compWkTop1, noLIdsC]
      rw [noLIdsE_compilePureExpr_of_ops M hOp e h, noLIdsC_renameM, hSamp s, Bool.and_self]
  | _, _, .query g e, h => by
      dsimp only [compilePureComp, compWkTop1, noLIdsC]
      rw [noLIdsE_compilePureExpr_of_ops M hOp e h, noLIdsC_renameM, hQ g, Bool.and_self]
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h => by
      simp only [compilePureComp, noLIdsC, noLIdsE_compilePureExpr_of_ops M hOp e h.1,
        noLIdsC_compilePureComp_of_ops M hOp hSamp hQ body h.2, Bool.and_self]
  | _, _, .consumeFirstM _ l p mk, h => by
      simp only [compilePureComp, noLIdsC, noLIdsE_compilePureExpr_of_ops M hOp l h.1,
        noLIdsC_compilePureComp_of_ops M hOp hSamp hQ p h.2.1,
        noLIdsE_compilePureExpr_of_ops M hOp mk h.2.2, Bool.and_self]
  | _, _, .foldM _ l z f, h => by
      simp only [compilePureComp, noLIdsC, noLIdsE_compilePureExpr_of_ops M hOp l h.1,
        noLIdsE_compilePureExpr_of_ops M hOp z h.2.1,
        noLIdsC_compilePureComp_of_ops M hOp hSamp hQ f h.2.2, Bool.and_self]

/-! ## §2. `substExpr` / `substNoQueryComp` / `substQueryComp` / `substQueryRed` Preservation -/

private theorem noLIdsE_exprWk1 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {a t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (dynExtOps O) Γ t) :
    noLIdsE (exprWk1 (a := a) e) = noLIdsE e :=
  noLIdsE_renameM _ e

private theorem noLIdsE_liftEnv1 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {a : Ty (atomicSig ℓ Pt)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noLIdsE (liftEnv1 envMap v) = true
  | _, .zero => rfl
  | _, .succ w => by rw [liftEnv1, noLIdsE_exprWk1, h w]

private theorem noLIdsE_liftEnv2 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {a b : Ty (atomicSig ℓ Pt)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), noLIdsE (liftEnv2 envMap v) = true
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ w) => by rw [liftEnv2, noLIdsE_exprWk1, noLIdsE_exprWk1, h w]

private theorem noLIdsE_liftEnvFst {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {a rStTy : Ty (atomicSig ℓ Pt)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noLIdsE (liftEnvFst (rStTy := rStTy) envMap v) = true
  | _, .zero => rfl
  | _, .succ w => by rw [liftEnvFst, noLIdsE_exprWk1, h w]

private theorem noLIdsE_liftEnvFold {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {a b rStTy : Ty (atomicSig ℓ Pt)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: b :: Γ) u), noLIdsE (liftEnvFold (rStTy := rStTy) envMap v) = true
  | _, .zero => rfl
  | _, .succ .zero => rfl
  | _, .succ (.succ w) => by rw [liftEnvFold, noLIdsE_exprWk1, noLIdsE_exprWk1, h w]

private theorem noLIdsE_liftEnvPred2 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {a x : Ty (atomicSig ℓ Pt)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noLIdsE (liftEnvPred2 (x := x) envMap v) = true
  | _, .zero => rfl
  | _, .succ w => by rw [liftEnvPred2, noLIdsE_exprWk1, noLIdsE_exprWk1, h w]

private theorem noLIdsE_liftEnvMk3 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {a y x : Ty (atomicSig ℓ Pt)} {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
    (h : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), noLIdsE (liftEnvMk3 (y := y) (x := x) envMap v) = true
  | _, .zero => rfl
  | _, .succ w => by rw [liftEnvMk3, noLIdsE_exprWk1, noLIdsE_exprWk1, noLIdsE_exprWk1, h w]

private theorem noLIdsE_substExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr (dynExtOps O) Δ u}
      (_ : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true)
      (e : Expr (dynExtOps O) Γ t),
      noLIdsE e = true → noLIdsE (substExpr envMap e) = true
  | _, _, _, _, hEnv, .var v, _ => hEnv v
  | _, _, _, _, _, .unit, _ | _, _, _, _, _, .bool _, _ | _, _, _, _, _, .nat _, _
  | _, _, _, _, _, .none, _ | _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, hEnv, .mulK _ a, h | _, _, _, _, hEnv, .divK _ a, h
  | _, _, _, _, hEnv, .modK _ a, h | _, _, _, _, hEnv, .not a, h
  | _, _, _, _, hEnv, .fst a, h | _, _, _, _, hEnv, .snd a, h
  | _, _, _, _, hEnv, .inl a, h | _, _, _, _, hEnv, .inr a, h
  | _, _, _, _, hEnv, .some a, h | _, _, _, _, hEnv, .len a, h
  | _, _, _, _, hEnv, .tconst a, h =>
      noLIdsE_substExpr hEnv a h
  | _, _, _, _, hEnv, .add a b, h | _, _, _, _, hEnv, .sub a b, h
  | _, _, _, _, hEnv, .lt a b, h | _, _, _, _, hEnv, .eqN a b, h
  | _, _, _, _, hEnv, .and a b, h | _, _, _, _, hEnv, .pair a b, h
  | _, _, _, _, hEnv, .cons a b, h | _, _, _, _, hEnv, .take a b, h
  | _, _, _, _, hEnv, .appendL _ a b, h | _, _, _, _, hEnv, .tget a b, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, noLIdsE_substExpr hEnv a h.1, noLIdsE_substExpr hEnv b h.2,
        Bool.and_self]
  | _, _, _, _, hEnv, .letE a b, h | _, _, _, _, hEnv, .findB _ a b, h
  | _, _, _, _, hEnv, .anyB _ a b, h | _, _, _, _, hEnv, .mapB _ a b, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, noLIdsE_substExpr hEnv a h.1,
        noLIdsE_substExpr (noLIdsE_liftEnv1 hEnv) b h.2, Bool.and_self]
  | _, _, _, _, hEnv, .ite c a b, h | _, _, _, _, hEnv, .tset c a b, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, noLIdsE_substExpr hEnv c h.1.1,
        noLIdsE_substExpr hEnv a h.1.2, noLIdsE_substExpr hEnv b h.2, Bool.and_self]
  | _, _, _, _, hEnv, .caseOpt c a b, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, noLIdsE_substExpr hEnv c h.1.1,
        noLIdsE_substExpr hEnv a h.1.2, noLIdsE_substExpr (noLIdsE_liftEnv1 hEnv) b h.2,
        Bool.and_self]
  | _, _, _, _, hEnv, .caseSum c a b, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, noLIdsE_substExpr hEnv c h.1.1,
        noLIdsE_substExpr (noLIdsE_liftEnv1 hEnv) a h.1.2,
        noLIdsE_substExpr (noLIdsE_liftEnv1 hEnv) b h.2, Bool.and_self]
  | _, _, _, _, hEnv, .foldrB _ l z f, h => by
      simp only [noLIdsE, Bool.and_eq_true] at h
      simp only [substExpr, noLIdsE, noLIdsE_substExpr hEnv l h.1.1,
        noLIdsE_substExpr hEnv z h.1.2, noLIdsE_substExpr (noLIdsE_liftEnv2 hEnv) f h.2,
        Bool.and_self]
  | _, _, _, _, hEnv, .op (Sum.inl _) a, h => noLIdsE_substExpr hEnv a h
  | _, _, _, _, hEnv, .op (Sum.inr (.idKey _)) a, h => noLIdsE_substExpr hEnv a h
  | _, _, _, _, _, .op (Sum.inr (.lIds66 _)) _, h => nomatch h

private theorem noLIdsC_substNoQueryComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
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
      noLIdsC c = true → noLIdsC (substNoQueryComp mapSamp envMap c hq0) = true
  | _, _, _, _, hEnv, .ret e, _, h => noLIdsE_substExpr hEnv e h
  | _, _, _, _, hEnv, .bind c k, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC,
        noLIdsC_substNoQueryComp mapSamp hSamp hEnv c _ h.1,
        noLIdsC_substNoQueryComp mapSamp hSamp (noLIdsE_liftEnv1 hEnv) k _ h.2, Bool.and_self]
  | _, _, _, _, hEnv, .ite b c d, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        noLIdsC_substNoQueryComp mapSamp hSamp hEnv c _ h.1.2,
        noLIdsC_substNoQueryComp mapSamp hSamp hEnv d _ h.2, Bool.and_self]
  | _, _, _, _, hEnv, .caseOpt b c d, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        noLIdsC_substNoQueryComp mapSamp hSamp hEnv c _ h.1.2,
        noLIdsC_substNoQueryComp mapSamp hSamp (noLIdsE_liftEnv1 hEnv) d _ h.2, Bool.and_self]
  | _, _, _, _, hEnv, .caseSum b c d, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        noLIdsC_substNoQueryComp mapSamp hSamp (noLIdsE_liftEnv1 hEnv) c _ h.1.2,
        noLIdsC_substNoQueryComp mapSamp hSamp (noLIdsE_liftEnv1 hEnv) d _ h.2, Bool.and_self]
  | _, _, _, _, hEnv, .sample s e, _, h =>
      hSamp s _ (noLIdsE_substExpr hEnv e h)
  | _, _, _, _, _, .query _ _, hq0, _ => by exfalso; simp [Comp.queries] at hq0
  | _, _, _, _, hEnv, .iter 0 e _, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv e h.1]; rfl
  | _, _, _, _, hEnv, .iter (_ + 1) e body, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv e h.1,
        noLIdsC_substNoQueryComp mapSamp hSamp (noLIdsE_liftEnv1 hEnv) body _ h.2, Bool.and_self]
  | _, _, _, _, hEnv, .foldM 0 l z _, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv l h.1.1,
        noLIdsE_substExpr hEnv z h.1.2]; rfl
  | _, _, _, _, hEnv, .foldM (_ + 1) l z f, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv l h.1.1,
        noLIdsE_substExpr hEnv z h.1.2,
        noLIdsC_substNoQueryComp mapSamp hSamp (noLIdsE_liftEnv2 hEnv) f _ h.2, Bool.and_self]
  | _, _, _, _, hEnv, .findM 0 l _, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv l h.1]; rfl
  | _, _, _, _, hEnv, .findM (_ + 1) l p, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv l h.1,
        noLIdsC_substNoQueryComp mapSamp hSamp (noLIdsE_liftEnv1 hEnv) p _ h.2, Bool.and_self]
  | _, _, _, _, hEnv, .anyM 0 l _, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv l h.1]; rfl
  | _, _, _, _, hEnv, .anyM (_ + 1) l p, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv l h.1,
        noLIdsC_substNoQueryComp mapSamp hSamp (noLIdsE_liftEnv1 hEnv) p _ h.2, Bool.and_self]
  | _, _, _, _, _, .mapM 0 _ _, _, _ => rfl
  | _, _, _, _, hEnv, .mapM (_ + 1) l f, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv l h.1,
        noLIdsC_substNoQueryComp mapSamp hSamp (noLIdsE_liftEnv1 hEnv) f _ h.2, Bool.and_self]
  | _, _, _, _, _, .consumeFirstM 0 _ _ _, _, _ => rfl
  | _, _, _, _, hEnv, .consumeFirstM (_ + 1) l p mk, _, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substNoQueryComp, noLIdsC, noLIdsE_substExpr hEnv l h.1.1,
        noLIdsC_substNoQueryComp mapSamp hSamp (noLIdsE_liftEnv1 hEnv) p _ h.1.2,
        noLIdsE_substExpr (noLIdsE_liftEnv1 hEnv) mk h.2, Bool.and_self]

private theorem noLIdsE_snd_v1 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {a b c : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))} :
    noLIdsE (O := O)
      (.snd (.var (.succ .zero) : Expr (dynExtOps O) (a :: .prod b c :: Γ) (.prod b c))) = true :=
  rfl

private theorem noLIdsC_substQueryComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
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
      noLIdsC c = true → noLIdsC (substQueryComp mapSamp qImpl envMap rExpr c) = true
  | _, _, _, _, hEnv, .ret e, _, hr, h => by
      simp only [substQueryComp, noLIdsC, noLIdsE, noLIdsE_substExpr hEnv e h, hr, Bool.and_self]
  | _, _, _, _, hEnv, .bind c k, rExpr, hr, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC,
        noLIdsC_substQueryComp mapSamp qImpl hSamp hQ hEnv c rExpr hr h.1,
        noLIdsC_substQueryComp mapSamp qImpl hSamp hQ (noLIdsE_liftEnvFst hEnv)
          k (.snd (.var .zero)) rfl h.2,
        Bool.and_self]
  | _, _, _, _, hEnv, .ite b c d, rExpr, hr, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        noLIdsC_substQueryComp mapSamp qImpl hSamp hQ hEnv c rExpr hr h.1.2,
        noLIdsC_substQueryComp mapSamp qImpl hSamp hQ hEnv d rExpr hr h.2, Bool.and_self]
  | _, _, _, _, hEnv, .caseOpt b c d, rExpr, hr, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        noLIdsC_substQueryComp mapSamp qImpl hSamp hQ hEnv c rExpr hr h.1.2,
        noLIdsC_substQueryComp mapSamp qImpl hSamp hQ (noLIdsE_liftEnv1 hEnv)
          d (exprWk1 rExpr) (by rw [noLIdsE_exprWk1, hr]) h.2, Bool.and_self]
  | _, _, _, _, hEnv, .caseSum b c d, rExpr, hr, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC, noLIdsE_substExpr hEnv b h.1.1,
        noLIdsC_substQueryComp mapSamp qImpl hSamp hQ (noLIdsE_liftEnv1 hEnv)
          c (exprWk1 rExpr) (by rw [noLIdsE_exprWk1, hr]) h.1.2,
        noLIdsC_substQueryComp mapSamp qImpl hSamp hQ (noLIdsE_liftEnv1 hEnv)
          d (exprWk1 rExpr) (by rw [noLIdsE_exprWk1, hr]) h.2, Bool.and_self]
  | _, _, _, _, hEnv, .sample s e, _, hr, h => by
      simp only [substQueryComp, noLIdsC, noLIdsE,
        hSamp s _ (noLIdsE_substExpr hEnv e h), noLIdsE_exprWk1, hr]; rfl
  | _, _, _, _, hEnv, .query g e, _, hr, h => by
      simp only [substQueryComp, callBinaryComp, noLIdsC, noLIdsE, noLIdsE_substExpr hEnv e h, hr,
        noLIdsC_renameM, hQ g]; rfl
  | _, _, _, _, hEnv, .iter _ e body, _, hr, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC, noLIdsE, noLIdsE_substExpr hEnv e h.1, hr,
        noLIdsC_substQueryComp mapSamp qImpl hSamp hQ (noLIdsE_liftEnvFst hEnv)
          body (.snd (.var .zero)) rfl h.2,
        Bool.and_self]
  | _, _, _, _, hEnv, .foldM _ l z f, _, hr, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [substQueryComp, noLIdsC, noLIdsE, noLIdsE_substExpr hEnv l h.1.1,
        noLIdsE_substExpr hEnv z h.1.2, hr,
        noLIdsC_substQueryComp mapSamp qImpl hSamp hQ (noLIdsE_liftEnvFold hEnv)
          f (.snd (.var (.succ .zero))) rfl h.2,
        Bool.and_self]
  | _, _, _, _, _, .findM 0 _ _, _, hr, _ => by
      simp only [substQueryComp, noLIdsC, noLIdsE, hr]; rfl
  | _, _, _, _, hEnv, .findM (_ + 1) l p, _, hr, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      dsimp only [substQueryComp]
      split_ifs with hc0
      · simp only [noLIdsC, noLIdsE,
          noLIdsC_substNoQueryComp mapSamp hSamp hEnv (.findM _ l p) hc0
            (by simp [noLIdsC, h.1, h.2]),
          noLIdsE_exprWk1, hr]; rfl
      · simp only [noLIdsC, noLIdsE, noLIdsE_substExpr hEnv l h.1, hr,
          noLIdsC_substQueryComp mapSamp qImpl hSamp hQ (noLIdsE_liftEnvPred2 hEnv)
            p (.snd (.var (.succ .zero))) noLIdsE_snd_v1 h.2]; rfl
  | _, _, _, _, _, .anyM 0 _ _, _, hr, _ => by
      simp only [substQueryComp, noLIdsC, noLIdsE, hr]; rfl
  | _, _, _, _, hEnv, .anyM (_ + 1) l p, _, hr, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      dsimp only [substQueryComp]
      split_ifs with hc0
      · simp only [noLIdsC, noLIdsE,
          noLIdsC_substNoQueryComp mapSamp hSamp hEnv (.anyM _ l p) hc0
            (by simp [noLIdsC, h.1, h.2]),
          noLIdsE_exprWk1, hr]; rfl
      · simp only [noLIdsC, noLIdsE, noLIdsE_substExpr hEnv l h.1, hr,
          noLIdsC_substQueryComp mapSamp qImpl hSamp hQ (noLIdsE_liftEnvPred2 hEnv)
            p (.snd (.var (.succ .zero))) noLIdsE_snd_v1 h.2]; rfl
  | _, _, _, _, _, .mapM 0 _ _, _, hr, _ => by
      simp only [substQueryComp, noLIdsC, noLIdsE, hr]; rfl
  | _, _, _, _, hEnv, .mapM (_ + 1) l f, _, hr, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      dsimp only [substQueryComp]
      split_ifs with hc0
      · simp only [noLIdsC, noLIdsE,
          noLIdsC_substNoQueryComp mapSamp hSamp hEnv (.mapM _ l f) hc0
            (by simp [noLIdsC, h.1, h.2]),
          noLIdsE_exprWk1, hr]; rfl
      · simp only [noLIdsC, noLIdsE, noLIdsE_substExpr hEnv l h.1, hr,
          noLIdsC_substQueryComp mapSamp qImpl hSamp hQ (noLIdsE_liftEnvPred2 hEnv)
            f (.snd (.var (.succ .zero))) noLIdsE_snd_v1 h.2]; rfl
  | _, _, _, _, _, .consumeFirstM 0 _ _ _, _, hr, _ => by
      simp only [substQueryComp, noLIdsC, noLIdsE, hr]; rfl
  | _, _, _, _, hEnv, .consumeFirstM (_ + 1) l p mk, _, hr, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      dsimp only [substQueryComp]
      split_ifs with hc0
      · simp only [noLIdsC, noLIdsE,
          noLIdsC_substNoQueryComp mapSamp hSamp hEnv (.consumeFirstM _ l p mk) hc0
            (by simp [noLIdsC, h.1.1, h.1.2, h.2]),
          noLIdsE_exprWk1, hr]; rfl
      · simp only [noLIdsC, noLIdsE, noLIdsE_substExpr hEnv l h.1.1, hr,
          noLIdsC_substQueryComp mapSamp qImpl hSamp hQ (noLIdsE_liftEnvPred2 hEnv)
            p (.snd (.var (.succ .zero))) noLIdsE_snd_v1 h.1.2,
          noLIdsE_substExpr (noLIdsE_liftEnvMk3 hEnv) mk h.2]; rfl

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
  simp only [noLIdsE_liftStaticE]
  rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noLIdsE_aeadKDecExprExt :
    noLIdsE (aeadKDecExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [aeadKDecExprExt, dynPartyIdKeyE, noLIdsE]
  simp only [noLIdsE_liftStaticE]
  rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noLIdsE_aeadREncExprExt :
    noLIdsE (aeadREncExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [aeadREncExprExt, noLIdsE]
  simp only [noLIdsE_liftStaticE, noLIdsE_renameM, noLIdsE_aeadKEncExprExt]
  rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem noLIdsE_aeadRDecExprExt :
    noLIdsE (aeadRDecExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [aeadRDecExprExt, noLIdsE]
  simp only [noLIdsE_liftStaticE, noLIdsE_renameM, noLIdsE_aeadKDecExprExt]
  rfl

omit [Zero Pt] [SampleableType Pt] in
private theorem noLIdsE_hybOpMacroExt (o) :
    noLIdsE (hybOpMacroExt (Pt := Pt) ℓ C encT o) = true := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_aeadREncExprExt ℓ Pt C encT
  · exact noLIdsE_aeadRDecExprExt ℓ Pt C encT
  · rfl
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · rfl

omit [Zero Pt] [SampleableType Pt] in
private theorem noLIdsE_swOpMacroExt_of_inl (o)
    (h : Sum.elim (fun _ => True) (fun _ => False) o) :
    noLIdsE (swOpMacroExt (Pt := Pt) ℓ C encT o) = true := by
  rcases o with o₁ | _
  · cases o₁
    · exact noLIdsE_aeadKEncExprExt ℓ Pt C encT
    · exact noLIdsE_aeadKDecExprExt ℓ Pt C encT
    · exact noLIdsE_liftStaticE _
    · exact noLIdsE_liftStaticE _
    · exact noLIdsE_liftStaticE _
    · exact noLIdsE_liftStaticE _
    · exact noLIdsE_liftStaticE _
  · exact h.elim

omit [Zero Pt] [SampleableType Pt] in
private theorem compOps_inl_slotSaltEncC (qSim : ℕ) :
    CompOps (Sum.elim (fun _ => True) (fun _ => False))
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Pt := Pt) (Γ := [])
        C clampedProtoSignalCodec ℓ encT defaultIdOf
        1 1 false qSim) := by
  simp [CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC,
    CryptoGames.Ratchet.LibsignalInst.Costed.slotKeyOfC,
    CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotMsgKeyC,
    CryptoGames.Ratchet.LibsignalInst.Costed.sampleSlotIdealC,
    CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
    CryptoGames.Ratchet.LibsignalInst.Costed.saltOfE,
    CryptoGames.Ratchet.LibsignalInst.Costed.eqSaltE,
    CryptoGames.Ratchet.LibsignalInst.Costed.encKE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
    CompOps, ExprOps]

omit [Zero Pt] [SampleableType Pt] in
private theorem compOps_inl_slotSaltDecC (nf : Bool) (qSim : ℕ) :
    CompOps (Sum.elim (fun _ => True) (fun _ => False))
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Pt := Pt) (Γ := [])
        C clampedProtoSignalCodec ℓ encT defaultIdOf
        1 1 nf false qSim) := by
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
      Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      CompOps, ExprOps]

omit [SampleableType Pt] in
theorem noLIdsE_liftFsExprExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t),
      noLIdsE (liftFsExprExt ℓ Pt C Dh encPt encT lam e) = noLIdsE e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noLIdsE_liftFsExprExt a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      simp only [liftFsExprExt, noLIdsE, noLIdsE_liftFsExprExt a, noLIdsE_liftFsExprExt b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      simp only [liftFsExprExt, noLIdsE, noLIdsE_liftFsExprExt a, noLIdsE_liftFsExprExt b,
        noLIdsE_liftFsExprExt c]
  | _, _, .op (Sum.inl _) a => noLIdsE_liftFsExprExt a
  | _, _, .op (Sum.inr (.idKey _)) a => noLIdsE_liftFsExprExt a
  | _, _, .op (Sum.inr (.lIds66 _)) _ => rfl

private theorem noLIdsC_liftBaseSampExt {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag ReductionDsl.AtomicBaseUnif)
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ
      ((atomicBaseSamplers ℓ Pt).sDom s)) :
    noLIdsC (liftBaseSampExt ℓ Pt C Dh encPt encT lam s e) = noLIdsE e := by
  rcases s with _ | _ | (_ | _ | _) <;> rfl

private theorem noLIdsC_liftFsCoinCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      noLIdsC (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) = noLIdsC c
  | _, _, .ret e => noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam e
  | _, _, .bind c k => by
      simp only [liftFsCoinCompExt, noLIdsC, noLIdsC_liftFsCoinCompExt c,
        noLIdsC_liftFsCoinCompExt k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      simp only [liftFsCoinCompExt, noLIdsC, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam b,
        noLIdsC_liftFsCoinCompExt c, noLIdsC_liftFsCoinCompExt d]
  | _, _, .sample s e => by
      dsimp only [liftFsCoinCompExt]
      rw [noLIdsC_liftBaseSampExt, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam e]
      rfl
  | _, _, .query g _ => nomatch g
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body => by
      simp only [liftFsCoinCompExt, noLIdsC, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam e,
        noLIdsC_liftFsCoinCompExt body]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [liftFsCoinCompExt, noLIdsC, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam l,
        noLIdsC_liftFsCoinCompExt p, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam mk]
  | _, _, .foldM _ l z f => by
      simp only [liftFsCoinCompExt, noLIdsC, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam l,
        noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam z, noLIdsC_liftFsCoinCompExt f]

omit [SampleableType Pt] in
private theorem noLIdsC_liftFsSlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      noLIdsC (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = noLIdsC c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e =>
      noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam e
  | _, _, .bind c k => by
      simp only [liftFsSlotCompExt, noLIdsC, noLIdsC_liftFsSlotCompExt c,
        noLIdsC_liftFsSlotCompExt k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      simp only [liftFsSlotCompExt, noLIdsC, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam b,
        noLIdsC_liftFsSlotCompExt c, noLIdsC_liftFsSlotCompExt d]
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body => by
      simp only [liftFsSlotCompExt, noLIdsC, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam e,
        noLIdsC_liftFsSlotCompExt body]
  | _, _, .consumeFirstM _ l p mk => by
      simp only [liftFsSlotCompExt, noLIdsC, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam l,
        noLIdsC_liftFsSlotCompExt p, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam mk]
  | _, _, .foldM _ l z f => by
      simp only [liftFsSlotCompExt, noLIdsC, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam l,
        noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam z, noLIdsC_liftFsSlotCompExt f]

private theorem noLIdsC_liftNoQuerySlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      noLIdsC c = true →
      noLIdsC (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) = true
  | _, _, .ret e, h => by
      dsimp only [liftNoQuerySlotCompExt, noLIdsC]
      exact (noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam e).trans h
  | _, _, .bind c k, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [liftNoQuerySlotCompExt, noLIdsC, noLIdsC_liftNoQuerySlotCompExt c h.1,
        noLIdsC_liftNoQuerySlotCompExt k h.2, Bool.and_self]
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [liftNoQuerySlotCompExt, noLIdsC,
        noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam b, h.1.1,
        noLIdsC_liftNoQuerySlotCompExt c h.1.2, noLIdsC_liftNoQuerySlotCompExt d h.2,
        Bool.and_self]
  | _, _, .sample s e, h => by
      dsimp only [liftNoQuerySlotCompExt]
      rw [noLIdsC_liftBaseSampExt, noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam e]
      exact h
  | _, _, .query g _, _ => by cases g <;> rfl
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [liftNoQuerySlotCompExt, noLIdsC,
        noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam e, h.1,
        noLIdsC_liftNoQuerySlotCompExt body h.2, Bool.and_self]
  | _, _, .consumeFirstM _ l p mk, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [liftNoQuerySlotCompExt, noLIdsC,
        noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam l, h.1.1,
        noLIdsC_liftNoQuerySlotCompExt p h.1.2,
        noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam mk, h.2, Bool.and_self]
  | _, _, .foldM _ l z f, h => by
      simp only [noLIdsC, Bool.and_eq_true] at h
      simp only [liftNoQuerySlotCompExt, noLIdsC,
        noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam l, h.1.1,
        noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam z, h.1.2,
        noLIdsC_liftNoQuerySlotCompExt f h.2, Bool.and_self]

omit [Zero Pt] [SampleableType Pt] in
private theorem noLIdsC_prgZeroCompile {Γ t} (c : Comp _ _ Γ t) :
    noLIdsC (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
  noLIdsC_compilePureComp_of_ops (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
    (fun o _ => noLIdsE_hybOpMacroExt ℓ Pt C encT o)
    (fun _ => noLIdsC_liftStaticC _)
    (fun _ => noLIdsC_liftStaticC _)
    c (compOps_true c)

omit [Zero Pt] [SampleableType Pt] in
private theorem noLIdsC_multiCompile {Γ t} (c : Comp _ _ Γ t) :
    noLIdsC (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) = true :=
  noLIdsC_compilePureComp_of_ops (multiMacroBundleExt (Pt := Pt) ℓ C encT)
    (fun o _ => noLIdsE_hybOpMacroExt ℓ Pt C encT o)
    (fun _ => noLIdsC_liftStaticC _)
    (fun _ => noLIdsC_liftStaticC _)
    c (compOps_true c)

omit [SampleableType Pt] in
private theorem noLIdsE_initHybSessStExprExt :
    noLIdsE (initHybSessStExprExt ℓ Pt C Dh encPt encT lam) = true := by
  unfold initHybSessStExprExt
  exact (noLIdsE_liftFsExprExt ℓ Pt C Dh encPt encT lam _).trans
    (noLIdsE_compilePureExpr_of_ops (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (fun o _ => noLIdsE_hybOpMacroExt ℓ Pt C encT o) _ (exprOps_true _))

private theorem noLIdsC_slotOtccaImplExt (nf : Bool) (qSim : ℕ) (g : OTCCATag) :
    noLIdsC (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim g) = true := by
  cases g with
  | enc =>
      have h0 : noLIdsC (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
          (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
            (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
              C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim))) = true :=
        noLIdsC_liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam _
          (noLIdsC_compilePureComp_of_ops (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
            (noLIdsE_swOpMacroExt_of_inl ℓ Pt C encT)
            (fun _ => noLIdsC_liftStaticC _)
            (fun _ => noLIdsC_liftStaticC _)
            _ (compOps_inl_slotSaltEncC ℓ Pt C encT qSim))
      dsimp only [slotOtccaImplExt]
      generalize liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
          (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
            C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim)) = stepC at h0 ⊢
      dsimp only [noLIdsC, noLIdsE]
      erw [noLIdsC_renameM]
      rw [h0]
      rfl
  | dec =>
      have h0 : noLIdsC (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
          (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
            (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
              C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim))) = true :=
        noLIdsC_liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam _
          (noLIdsC_compilePureComp_of_ops (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
            (noLIdsE_swOpMacroExt_of_inl ℓ Pt C encT)
            (fun _ => noLIdsC_liftStaticC _)
            (fun _ => noLIdsC_liftStaticC _)
            _ (compOps_inl_slotSaltDecC ℓ Pt C encT nf qSim))
      dsimp only [slotOtccaImplExt]
      generalize liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
          (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
            C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim)) = stepC at h0 ⊢
      dsimp only [noLIdsC, noLIdsE]
      erw [noLIdsC_renameM]
      rw [h0]
      rfl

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

private theorem noLIdsC_realTrStepExt (a b : ℕ) :
    noLIdsC (realTrStepExt ℓ Pt C Dh encPt encT lam a b) = true := by
  dsimp only [realTrStepExt]
  exact (noLIdsC_liftFsCoinCompExt ℓ Pt C Dh encPt encT lam _).trans
    (noLIdsC_prgZeroCompile ℓ Pt C encT _)

private theorem noLIdsC_realChStepExt (a b : ℕ) :
    noLIdsC (realChStepExt ℓ Pt C Dh encPt encT lam a b) = true := by
  dsimp only [realChStepExt]
  exact (noLIdsC_liftFsCoinCompExt ℓ Pt C Dh encPt encT lam _).trans
    (noLIdsC_prgZeroCompile ℓ Pt C encT _)

private theorem noLIdsC_realCsStepExt (a : ℕ) (b : Bool) :
    noLIdsC (realCsStepExt ℓ Pt C Dh encPt encT lam a b) = true := by
  dsimp only [realCsStepExt]
  exact (noLIdsC_liftFsCoinCompExt ℓ Pt C Dh encPt encT lam _).trans
    (noLIdsC_prgZeroCompile ℓ Pt C encT _)

private theorem noLIdsC_realDlStepExt (a b c : ℕ) (d : Bool) :
    noLIdsC (realDlStepExt ℓ Pt C Dh encPt encT lam a b c d) = true := by
  dsimp only [realDlStepExt]
  exact (noLIdsC_liftFsCoinCompExt ℓ Pt C Dh encPt encT lam _).trans
    (noLIdsC_prgZeroCompile ℓ Pt C encT _)

private theorem noLIdsC_realIjStepExt (a b c : ℕ) (d : Bool) :
    noLIdsC (realIjStepExt ℓ Pt C Dh encPt encT lam a b c d) = true := by
  dsimp only [realIjStepExt]
  exact (noLIdsC_liftFsCoinCompExt ℓ Pt C Dh encPt encT lam _).trans
    (noLIdsC_prgZeroCompile ℓ Pt C encT _)

private theorem noLIdsC_slotTrStepExt (a : Bool) (b d : ℕ) :
    noLIdsC (slotTrStepExt ℓ Pt C Dh encPt encT lam a b d) = true :=
  noLIdsC_liftSlotHybStepExt ℓ Pt C Dh encPt encT lam a b _ (noLIdsC_multiCompile ℓ Pt C encT _)

private theorem noLIdsC_slotChStepExt (a : Bool) (b d : ℕ) :
    noLIdsC (slotChStepExt ℓ Pt C Dh encPt encT lam a b d) = true :=
  noLIdsC_liftSlotHybStepExt ℓ Pt C Dh encPt encT lam a b _ (noLIdsC_multiCompile ℓ Pt C encT _)

private theorem noLIdsC_slotCsStepExt (qSim : ℕ) (la : Bool) :
    noLIdsC (slotCsStepExt ℓ Pt C Dh encPt encT lam qSim la) = true := by
  simp [slotCsStepExt, noLIdsC, noLIdsE, noLIdsC_renameM,
    noLIdsC_realCsStepExt ℓ Pt C Dh encPt encT lam qSim la]

private theorem noLIdsC_slotDlStepExt (a : Bool) (b d : ℕ) (e : Bool) :
    noLIdsC (slotDlStepExt ℓ Pt C Dh encPt encT lam a b d e) = true :=
  noLIdsC_liftSlotHybStepExt ℓ Pt C Dh encPt encT lam a b _ (noLIdsC_multiCompile ℓ Pt C encT _)

private theorem noLIdsC_slotIjStepExt (a : Bool) (b d : ℕ) (e : Bool) :
    noLIdsC (slotIjStepExt ℓ Pt C Dh encPt encT lam a b d e) = true :=
  noLIdsC_liftSlotHybStepExt ℓ Pt C Dh encPt encT lam a b _ (noLIdsC_multiCompile ℓ Pt C encT _)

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
  have hRealAll (jP mS : ℕ) : noLIdsC (runLazyPubSessExt ℓ Pt C Dh encPt encT lam
      (initRealSessCompExt ℓ Pt C Dh encPt encT lam)
      (realTrStepExt ℓ Pt C Dh encPt encT lam jP mS)
      (realChStepExt ℓ Pt C Dh encPt encT lam jP mS)
      (realCsStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) la)
      (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam))
      (realDlStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) jP mS la)
      (realIjStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) jP mS la)
      (toFsTag g)) = true :=
    hLazy hInitR
      (noLIdsC_realTrStepExt ℓ Pt C Dh encPt encT lam _ _)
      (noLIdsC_realChStepExt ℓ Pt C Dh encPt encT lam _ _)
      (noLIdsC_realCsStepExt ℓ Pt C Dh encPt encT lam _ _)
      (noLIdsC_liftStaticC _)
      (noLIdsC_realDlStepExt ℓ Pt C Dh encPt encT lam _ _ _ _)
      (noLIdsC_realIjStepExt ℓ Pt C Dh encPt encT lam _ _ _ _)
      (toFsTag g)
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
      (noLIdsC_slotTrStepExt ℓ Pt C Dh encPt encT lam _ _ _)
      (noLIdsC_slotChStepExt ℓ Pt C Dh encPt encT lam _ _ _)
      (noLIdsC_slotCsStepExt ℓ Pt C Dh encPt encT lam _ _)
      (noLIdsC_liftStaticC _)
      (noLIdsC_slotDlStepExt ℓ Pt C Dh encPt encT lam _ _ _ _)
      (noLIdsC_slotIjStepExt ℓ Pt C Dh encPt encT lam _ _ _ _)
      (toFsTag g)
  unfold routerQueryMacroExt
  cases stage <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, noLIdsC, noLIdsE, noLIdsC_renameM]
     rw [hRealAll, hSlotAll]
     rfl)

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
  · let M₀ := Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiPureAuxBundle
      ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    obtain ⟨hI0, hH0, hF0⟩ := noLIdsRed_compilePureAuxRedLift ℓ Pt C Dh encPt encT lam M₀.fSort
      (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam)
      rfl rfl (noLIdsE_liftStaticE _) (noLIdsE_liftStaticE _) rfl rfl R₀.σ
      (Computational.Proofs.ReductionDsl.PureAuxMacroLift.compilePureAuxComp M₀ R₀.init)
      (Computational.Proofs.ReductionDsl.PureAuxMacroLift.compilePureAuxComp M₀ R₀.handle)
      (Computational.Proofs.ReductionDsl.PureAuxMacroLift.compilePureAuxComp M₀ R₀.finish)
    have hSub {Γ Δ t} {envMap : ∀ ⦃u⦄, Var Γ u → Expr _ Δ u}
        (hE : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true)
        (c : Comp _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t)
        (rE : Expr _ Δ (routerStTy ℓ Pt)) (hr : noLIdsE rE = true)
        (hc : noLIdsC c = true) :
        noLIdsC (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (I₂ := fsaeadHeaderIface ℓ Pt)
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
          envMap rE c) = true :=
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
    · dsimp only [M₀] at hI0
      simp only [substQueryRed, noLIdsC, noLIdsE,
        hSub hEnvId _ _ (noLIdsE_liftStaticE _) hI0]; rfl
    · dsimp only [M₀] at hH0
      simp only [substQueryRed, noLIdsC, noLIdsE,
        hSub hEnvF2 _ (.snd (.var .zero)) rfl hH0]; rfl
    · dsimp only [M₀] at hF0
      simp only [substQueryRed, noLIdsC, noLIdsE,
        hSub hEnvF2 _ (.snd (.var .zero)) rfl hF0]; rfl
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
  · let M₀ := Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.fsMultiPureAuxBundle
      ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    obtain ⟨hI0, hH0, hF0⟩ := noLIdsRed_compilePureAuxRedLift ℓ Pt C Dh encPt encT lam M₀.fSort
      (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam)
      rfl rfl (noLIdsE_liftStaticE _) (noLIdsE_liftStaticE _) rfl rfl R₀.σ
      (Computational.Proofs.ReductionDsl.PureAuxMacroLift.compilePureAuxComp M₀ R₀.init)
      (Computational.Proofs.ReductionDsl.PureAuxMacroLift.compilePureAuxComp M₀ R₀.handle)
      (Computational.Proofs.ReductionDsl.PureAuxMacroLift.compilePureAuxComp M₀ R₀.finish)
    have hSub {Γ Δ t} {envMap : ∀ ⦃u⦄, Var Γ u → Expr _ Δ u}
        (hE : ∀ ⦃u⦄ (v : Var Γ u), noLIdsE (envMap v) = true)
        (c : Comp _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t)
        (rE : Expr _ Δ (routerStTy ℓ Pt)) (hr : noLIdsE rE = true)
        (hc : noLIdsC c = true) :
        noLIdsC (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (I₂ := fsaeadHeaderIface ℓ Pt)
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
          envMap rE c) = true :=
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
    · dsimp only [M₀] at hI0
      simp only [substQueryRed, noLIdsC, noLIdsE,
        hSub hEnvId _ _ (noLIdsE_liftStaticE _) hI0]; rfl
    · dsimp only [M₀] at hH0
      simp only [substQueryRed, noLIdsC, noLIdsE,
        hSub hEnvF2 _ (.snd (.var .zero)) rfl hH0]; rfl
    · dsimp only [M₀] at hF0
      simp only [substQueryRed, noLIdsC, noLIdsE,
        hSub hEnvF2 _ (.snd (.var .zero)) rfl hF0]; rfl
  · exact ⟨rfl, rfl, rfl⟩

private theorem noLIdsRed_dummyFsStage2AtomicProgExt :
    NoLIdsRed (dummyFsStage2AtomicProgExt (Pt := Pt) ℓ C Dh encPt encT lam) := by
  dsimp only [dummyFsStage2AtomicProgExt, Computational.Proofs.ReductionDsl.MacroLift.guardRed]
  split_ifs
  · exact noLIdsRed_compilePureAuxRedLift ℓ Pt C Dh encPt encT lam _ _
      rfl rfl (noLIdsE_liftStaticE _) (noLIdsE_liftStaticE _) rfl rfl .unit _ _ _
  · dsimp only [NoLIdsRed, Computational.Proofs.ReductionDsl.MacroLift.dummyRed,
      Expr.wkClosed, noLIdsC, noLIdsE]
    simp only [noLIdsE_renameM]
    exact ⟨rfl, rfl, rfl⟩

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
    split_ifs
    · exact noLIdsRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la _ _ _ _ _
    · exact noLIdsRed_dummyFsStage2AtomicProgExt ℓ Pt C Dh encPt encT lam
    · exact noLIdsRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la _ _ _ _ _
    · exact noLIdsRed_dummyFsStage2AtomicProgExt ℓ Pt C Dh encPt encT lam
    · exact noLIdsRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la _ _ _ _ _
    · exact noLIdsRed_dummyFsStage2AtomicProgExt ℓ Pt C Dh encPt encT lam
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
    split_ifs
    · exact noLIdsRed_compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la _ _ _ _ _
    · exact noLIdsRed_dummyFsStage2AtomicProgExt ℓ Pt C Dh encPt encT lam
    · exact noLIdsRed_dummyFsStage2AtomicProgExt ℓ Pt C Dh encPt encT lam
  dsimp only [dynBFsUExt]
  split_ifs
  · exact hRaw (qep + 1)
  · exact hRaw (q + 4 + 1)
  · exact ⟨noLIdsC_liftStaticC _, noLIdsC_liftStaticC _, noLIdsC_liftStaticC _⟩

end ConcreteRouter

end Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds
