/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import compileFsMultiDFAtomicExt appears in exported theorem
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core  -- proof-setup: allow-public-import qfCompLen / compSmallCtrlNodes / compLoopCtrlNodes appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros  -- proof-setup: allow-public-import ckaQOp / ckaTOpL / ckaOpL / ckaOpW / ckaVarC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceMacro  -- proof-setup: allow-public-import compQWeight / compSQWeight / compVarCount appear in MultiFsSrcBoundsSharp
public import Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros  -- proof-setup: allow-public-import routerQOpWCap / MultiFsSrcBounds / elimDynRed_compileFsMultiDFAtomicExt_tight_le
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceSharp

/-!
# Sharp `qFree`-Aware Multi-FS Router Transfer (`TightAdviceOuterDFRouter`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Refines `TightAdviceRouterMacros` for `B_fs` (`tierM2_L = 2.60M`) and `B_fs_u` (`tierL_L = 3.25M`)
by replacing coarse `macroCompLen` / `3 * SC` / `rCap = 100` accounting with:
1. `qFree`-aware `liftCompLen_compilePureComp_le_qf` on `slotSalt{Enc,Dec}C` and `HybridCosted`
   bodies, sharpening `routerQLenCap` (`150k/154k/26k/7k/235k/230k`) to `routerQLenCapSharp`
   (`80k/82k/13k/5k/120k/117k`) and tracking exact `compLoopCtrlNodes = 0` on slot macros and
   per-tag `slotOtccaLenSharp (.enc => 12500 | .dec => 10500)`;
2. Exact `compSmallCtrlNodes (compilePureAuxComp M₀ c) ≤ compSmallCtrlNodes c + 2 * compSQWeight 1 1 c`
   instead of `3 * compSmallCtrlNodes c`;
3. `rCap = 15` (`105 * SC`) on `handle`/`finish` (where `rExpr = .snd (.var .zero)` has
   `liftExprLen = 13 ≤ 15`).

Reuses `TightAdviceRouterMacros.elimDynRed_compileFsMultiDFAtomicExt_tight_le` directly for the
`compOpW` and `RedOps fig8SmallHmacOpB` conjuncts.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicBaseUnif B BV256 Comp CostedReduction Expr FSAEADTag GameCodec Iface
  OTCCATag Ops PlainT PtT Sig Ty U64 Var atomicFig8Ops atomicFsOps atomicSig coinOnlyBaseIface
  derivedMsgKeysT fig8PubAdT fsRrT fig8SmCodecDF fsaeadHeaderIface lctT lpubT slotAdT
  slotOtccaTargetIface wireSaltCtT wireSignalHdrT)
open SessionPrim (sessPrimSpec)
open CryptoGames.PRG.Costed (prgOps)
open CryptoGames.OTCCA.Costed (otccaOps)

namespace Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter

open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp
  compilePureExpr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (chainGenExpr clampedProtoSignalCodec
  eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr
  eqWireSignalHdrExpr fitPlainExpr idKeyLitExpr lHeaderExpr lPubOfExpr optBytesEqExpr optPtEqExpr
  pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp sampleU64Comp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callAdaptR compilePureAuxComp)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8AdaptQDF fig8AdaptRDF)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (emptySaltSlotAtomExpr
  fsMultiPureAuxBundle fsMultiSampMacro fsaeadMultiAtomicIface hybSessStTy initRouterStExpr
  liftFsExpr mapRrWithPubExpr realCrStep routerStTy saltSlotStAtomTy slotCrStep slotSessStTy
  substQueryComp substQueryRed toFsTag)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdOf dynExtOps dynIdKeyE
  dynPartyIdKeyE elimDynComp elimDynExpr elimDynRed liftStaticC liftStaticE pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt ckaDFToFig8AdaptersExt compileFsMultiDFAtomicExt
  compilePureAuxRedLift ensureSessInitExt fig8SplitInExt hybOpMacroExt initHybSessStExprExt
  initRealSessCompExt initSlotSessCompExt liftBaseSampExt liftFsCoinCompExt liftFsExprExt
  liftFsSlotCompExt liftNoQuerySlotCompExt liftSlotHybStepExt multiMacroBundleExt
  prgZeroMacroBundleExt realChStepExt realCsStepExt realDlStepExt realIjStepExt realTrStepExt
  routerQueryMacroExt runLazyPubSessExt slotChStepExt slotCsStepExt slotDlStepExt slotIjStepExt
  slotOtccaImplExt slotSwMacroBundleExt slotTrStepExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps ptStbl withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmallHmacOpB)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (dynOpLen dynOpW isCompMFTbl0Op
  liftCompLen liftExprLen liftExprLen_of_qFree pureOpLenTight sessOpLenTight sessOpWTight
  tightExprLen tightExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (SmallEnvMap compQWeight compSQWeight
  compVarCount compVarCount_compilePureAuxComp compVarCount_renameM dynOpQL dynOpQTbl dynTagQL
  exprVarCount exprVarCount_renameM liftCompLen_elimDynComp_le liftCompLen_renameM
  liftExprLen_renameM qFree_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (sessBaseTagLenSharp
  sessSymTagLenSharp)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (compLoopCtrlNodes
  compLoopCtrlNodes_compilePureAuxComp compLoopCtrlNodes_renameM compSmallCtrlNodes
  compSmallCtrlNodes_compilePureAuxComp compSmallCtrlNodes_renameM exprQFree
  liftCompLen_compilePureAuxComp_le_qf liftCompLen_substQueryComp_sharp qfCompLen qfExprLen
  qfExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (ckaOpL ckaOpMacro_liftLen
  ckaOpMacro_qFree ckaOpMacro_tightLen ckaOpMacro_varCount ckaOpW ckaQOp ckaTOpL ckaVarC f8OpL
  f8OpQL f8OpW f8Tbl f8WithChalLen liftCompLen_fig8ToSessOps)
open Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros (MultiFsSrcBounds
  elimDynRed_compileFsMultiDFAtomicExt_tight_le routerQLenCap routerQOpWCap)

/-! ## §1. `qFree`-Aware Length Transfer for `PureMacroBundle` (`compilePureComp`) -/

section PureMacroQf

private theorem qFree_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    (qOp : O₁.Op → Bool) (hOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprQFree qOp e = true → qFree tbl (compilePureExpr M e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => rfl
  | _, _, .op o a, h => by
      obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [compilePureExpr, ReductionDsl.Expr.wkTop1, qFree]
      rw [qFree_renameM, hOp o ho, qFree_compilePureExpr M tbl qOp hOp a ha]; rfl
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      qFree_compilePureExpr M tbl qOp hOp a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .findB _ a b, h | _, _, .anyB _ a b, h
  | _, _, .mapB _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      dsimp only [compilePureExpr, qFree]
      rw [qFree_compilePureExpr M tbl qOp hOp a ha, qFree_compilePureExpr M tbl qOp hOp b hb]; rfl
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .foldrB _ a b c, h | _, _, .tset a b c, h => by
      obtain ⟨hab, hc⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hab
      dsimp only [compilePureExpr, qFree]
      rw [qFree_compilePureExpr M tbl qOp hOp a ha, qFree_compilePureExpr M tbl qOp hOp b hb,
        qFree_compilePureExpr M tbl qOp hOp c hc]; rfl

private theorem liftExprLen_compilePureExpr_le_qf {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    (opL : O₂.Op → ℕ) (qL_op : {o : O₂.Op // (tbl o).isSome = true} → ℕ)
    (qOp : O₁.Op → Bool) (tOpL mOpL : O₁.Op → ℕ)
    (hqOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o)
    (hmOp : ∀ o, liftExprLen tbl opL qL_op (M.opMacro o) ≤ mOpL o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      liftExprLen tbl opL qL_op (compilePureExpr M e) ≤ qfExprLen qOp tOpL mOpL e := by
  have step1 : ∀ (kT kL : ℕ) {Γ₁ Γ₂ : List (Ty S₁)} {t₁ t₂ : Ty S₁}
      (e : Expr O₁ Γ₁ t₁) (a : Expr O₁ Γ₂ t₂)
      (hEqQ : exprQFree qOp e = exprQFree qOp a)
      (hEqQ2 : qFree tbl (compilePureExpr M e) = qFree tbl (compilePureExpr M a))
      (hT : tightExprLen opL (compilePureExpr M e) = tightExprLen opL (compilePureExpr M a) + kT)
      (hT1 : tightExprLen tOpL e = tightExprLen tOpL a + kT)
      (hL2 : qFree tbl (compilePureExpr M e) = false →
        liftExprLen tbl opL qL_op (compilePureExpr M e) =
          liftExprLen tbl opL qL_op (compilePureExpr M a) + kL)
      (hL1 : exprQFree qOp e = false → qfExprLen qOp tOpL mOpL e = qfExprLen qOp tOpL mOpL a + kL)
      (hk : kT ≤ kL)
      (iha : liftExprLen tbl opL qL_op (compilePureExpr M a) ≤ qfExprLen qOp tOpL mOpL a),
      liftExprLen tbl opL qL_op (compilePureExpr M e) ≤ qfExprLen qOp tOpL mOpL e := by
    intro kT kL _ _ _ _ e a hEqQ hEqQ2 hT hT1 hL2 hL1 hk iha
    cases hqa : exprQFree qOp a with
    | true =>
        have hqe : exprQFree qOp e = true := hEqQ.trans hqa
        have hqte := qFree_compilePureExpr M tbl qOp hqOp e hqe
        have hqta := qFree_compilePureExpr M tbl qOp hqOp a hqa
        rw [liftExprLen_of_qFree _ _ _ _ hqte]
        rw [liftExprLen_of_qFree _ _ _ _ hqta] at iha
        unfold qfExprLen at iha ⊢
        simp only [hqe, hqa, ↓reduceIte] at iha ⊢
        omega
    | false =>
        have hqe : exprQFree qOp e = false := hEqQ.trans hqa
        rw [hL1 hqe]
        cases h2 : qFree tbl (compilePureExpr M e) with
        | true =>
            have h2a : qFree tbl (compilePureExpr M a) = true := hEqQ2.symm.trans h2
            rw [liftExprLen_of_qFree _ _ _ _ h2]
            rw [liftExprLen_of_qFree _ _ _ _ h2a] at iha
            omega
        | false => rw [hL2 h2]; omega
  have step2 : ∀ (kT kL : ℕ) {Γ₁ Γ₂ Γ₃ : List (Ty S₁)} {t₁ t₂ t₃ : Ty S₁}
      (e : Expr O₁ Γ₁ t₁) (a : Expr O₁ Γ₂ t₂) (b : Expr O₁ Γ₃ t₃)
      (hEqQ : exprQFree qOp e = (exprQFree qOp a && exprQFree qOp b))
      (hEqQ2 : qFree tbl (compilePureExpr M e) =
        (qFree tbl (compilePureExpr M a) && qFree tbl (compilePureExpr M b)))
      (hT : tightExprLen opL (compilePureExpr M e) =
        tightExprLen opL (compilePureExpr M a) + tightExprLen opL (compilePureExpr M b) + kT)
      (hT1 : tightExprLen tOpL e = tightExprLen tOpL a + tightExprLen tOpL b + kT)
      (hL2 : qFree tbl (compilePureExpr M e) = false →
        liftExprLen tbl opL qL_op (compilePureExpr M e) =
          liftExprLen tbl opL qL_op (compilePureExpr M a) +
            liftExprLen tbl opL qL_op (compilePureExpr M b) + kL)
      (hL1 : exprQFree qOp e = false →
        qfExprLen qOp tOpL mOpL e = qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + kL)
      (hk : kT ≤ kL)
      (iha : liftExprLen tbl opL qL_op (compilePureExpr M a) ≤ qfExprLen qOp tOpL mOpL a)
      (ihb : liftExprLen tbl opL qL_op (compilePureExpr M b) ≤ qfExprLen qOp tOpL mOpL b),
      liftExprLen tbl opL qL_op (compilePureExpr M e) ≤ qfExprLen qOp tOpL mOpL e := by
    intro kT kL _ _ _ _ _ _ e a b hEqQ hEqQ2 hT hT1 hL2 hL1 hk iha ihb
    cases hqe : exprQFree qOp e with
    | true =>
        obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp (hEqQ.symm.trans hqe)
        have hqte := qFree_compilePureExpr M tbl qOp hqOp e hqe
        have hqta := qFree_compilePureExpr M tbl qOp hqOp a hqa
        have hqtb := qFree_compilePureExpr M tbl qOp hqOp b hqb
        rw [liftExprLen_of_qFree _ _ _ _ hqte]
        rw [liftExprLen_of_qFree _ _ _ _ hqta] at iha
        rw [liftExprLen_of_qFree _ _ _ _ hqtb] at ihb
        unfold qfExprLen at iha ihb ⊢
        simp only [hqe, hqa, hqb, ↓reduceIte] at iha ihb ⊢
        omega
    | false =>
        rw [hL1 hqe]
        cases h2 : qFree tbl (compilePureExpr M e) with
        | true =>
            obtain ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp (hEqQ2.symm.trans h2)
            rw [liftExprLen_of_qFree _ _ _ _ h2]
            rw [liftExprLen_of_qFree _ _ _ _ h2a] at iha
            rw [liftExprLen_of_qFree _ _ _ _ h2b] at ihb
            omega
        | false => rw [hL2 h2]; omega
  have step3 : ∀ (kT kL : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ : List (Ty S₁)} {t₁ t₂ t₃ t₄ : Ty S₁}
      (e : Expr O₁ Γ₁ t₁) (a : Expr O₁ Γ₂ t₂) (b : Expr O₁ Γ₃ t₃) (c : Expr O₁ Γ₄ t₄)
      (hEqQ : exprQFree qOp e = (exprQFree qOp a && exprQFree qOp b && exprQFree qOp c))
      (hEqQ2 : qFree tbl (compilePureExpr M e) =
        (qFree tbl (compilePureExpr M a) && qFree tbl (compilePureExpr M b) &&
          qFree tbl (compilePureExpr M c)))
      (hT : tightExprLen opL (compilePureExpr M e) =
        tightExprLen opL (compilePureExpr M a) + tightExprLen opL (compilePureExpr M b) +
          tightExprLen opL (compilePureExpr M c) + kT)
      (hT1 : tightExprLen tOpL e =
        tightExprLen tOpL a + tightExprLen tOpL b + tightExprLen tOpL c + kT)
      (hL2 : qFree tbl (compilePureExpr M e) = false →
        liftExprLen tbl opL qL_op (compilePureExpr M e) =
          liftExprLen tbl opL qL_op (compilePureExpr M a) +
            liftExprLen tbl opL qL_op (compilePureExpr M b) +
            liftExprLen tbl opL qL_op (compilePureExpr M c) + kL)
      (hL1 : exprQFree qOp e = false →
        qfExprLen qOp tOpL mOpL e =
          qfExprLen qOp tOpL mOpL a + qfExprLen qOp tOpL mOpL b + qfExprLen qOp tOpL mOpL c + kL)
      (hk : kT ≤ kL)
      (iha : liftExprLen tbl opL qL_op (compilePureExpr M a) ≤ qfExprLen qOp tOpL mOpL a)
      (ihb : liftExprLen tbl opL qL_op (compilePureExpr M b) ≤ qfExprLen qOp tOpL mOpL b)
      (ihc : liftExprLen tbl opL qL_op (compilePureExpr M c) ≤ qfExprLen qOp tOpL mOpL c),
      liftExprLen tbl opL qL_op (compilePureExpr M e) ≤ qfExprLen qOp tOpL mOpL e := by
    intro kT kL _ _ _ _ _ _ _ _ e a b c hEqQ hEqQ2 hT hT1 hL2 hL1 hk iha ihb ihc
    cases hqe : exprQFree qOp e with
    | true =>
        obtain ⟨hqab, hqc⟩ := Bool.and_eq_true_iff.mp (hEqQ.symm.trans hqe)
        obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.mp hqab
        have hqte := qFree_compilePureExpr M tbl qOp hqOp e hqe
        have hqta := qFree_compilePureExpr M tbl qOp hqOp a hqa
        have hqtb := qFree_compilePureExpr M tbl qOp hqOp b hqb
        have hqtc := qFree_compilePureExpr M tbl qOp hqOp c hqc
        rw [liftExprLen_of_qFree _ _ _ _ hqte]
        rw [liftExprLen_of_qFree _ _ _ _ hqta] at iha
        rw [liftExprLen_of_qFree _ _ _ _ hqtb] at ihb
        rw [liftExprLen_of_qFree _ _ _ _ hqtc] at ihc
        unfold qfExprLen at iha ihb ihc ⊢
        simp only [hqe, hqa, hqb, hqc, ↓reduceIte] at iha ihb ihc ⊢
        omega
    | false =>
        rw [hL1 hqe]
        cases h2 : qFree tbl (compilePureExpr M e) with
        | true =>
            obtain ⟨h2ab, h2c⟩ := Bool.and_eq_true_iff.mp (hEqQ2.symm.trans h2)
            obtain ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp h2ab
            rw [liftExprLen_of_qFree _ _ _ _ h2]
            rw [liftExprLen_of_qFree _ _ _ _ h2a] at iha
            rw [liftExprLen_of_qFree _ _ _ _ h2b] at ihb
            rw [liftExprLen_of_qFree _ _ _ _ h2c] at ihc
            omega
        | false => rw [hL2 h2]; omega
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a iha =>
      cases hq : exprQFree qOp (.op o a) with
      | true =>
          have hqt := qFree_compilePureExpr M tbl qOp hqOp (.op o a) hq
          rw [liftExprLen_of_qFree _ _ _ _ hqt]
          unfold qfExprLen; simp only [hq, ↓reduceIte]
          obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp hq
          have hqta := qFree_compilePureExpr M tbl qOp hqOp a ha
          rw [liftExprLen_of_qFree _ _ _ _ hqta] at iha
          unfold qfExprLen at iha; simp only [ha, ↓reduceIte] at iha
          have hto := htOp o ho
          dsimp only [compilePureExpr, ReductionDsl.Expr.wkTop1, tightExprLen]
          rw [tightExprLen_renameM]; omega
      | false =>
          have hmo := hmOp o
          unfold qfExprLen; simp only [hq, Bool.false_eq_true, ↓reduceIte]
          dsimp only [compilePureExpr, ReductionDsl.Expr.wkTop1]
          rw [Computational.Proofs.WordRAM.Session.TightAdviceMacro.liftExprLen_letE,
            liftExprLen_renameM]; omega
  | mulK k a iha =>
      exact step1 8 20 (.mulK k a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | divK k a iha =>
      exact step1 8 20 (.divK k a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | modK k a iha =>
      exact step1 8 20 (.modK k a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | not a iha =>
      exact step1 8 20 (.not a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | fst a iha =>
      exact step1 9 21 (.fst a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | snd a iha =>
      exact step1 9 21 (.snd a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | inl a iha =>
      exact step1 16 28 (.inl a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | inr a iha =>
      exact step1 16 28 (.inr a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | some a iha =>
      exact step1 16 28 (.some a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | len a iha =>
      exact step1 5 17 (.len a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | tconst a iha =>
      exact step1 13 25 (.tconst a) a rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha
  | add a b iha ihb =>
      exact step2 10 34 (.add a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | sub a b iha ihb =>
      exact step2 10 34 (.sub a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | and a b iha ihb =>
      exact step2 10 34 (.and a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | lt a b iha ihb =>
      exact step2 11 35 (.lt a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | eqN a b iha ihb =>
      exact step2 15 39 (.eqN a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | pair a b iha ihb =>
      exact step2 18 42 (.pair a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | cons a b iha ihb =>
      exact step2 28 52 (.cons a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | take a b iha ihb =>
      exact step2 19 43 (.take a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | appendL k a b iha ihb =>
      exact step2 37 61 (.appendL k a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | findB k a b iha ihb =>
      exact step2 49 59 (.findB k a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | anyB k a b iha ihb =>
      exact step2 52 59 (.anyB k a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | mapB k a b iha ihb =>
      exact step2 52 64 (.mapB k a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | tget a b iha ihb =>
      exact step2 26 50 (.tget a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | letE a b iha ihb =>
      exact step2 6 6 (.letE a b) a b rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb
  | ite a b c iha ihb ihc =>
      exact step3 6 18 (.ite a b c) a b c rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb ihc
  | caseOpt a b c iha ihb ihc =>
      exact step3 21 33 (.caseOpt a b c) a b c rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb ihc
  | caseSum a b c iha ihb ihc =>
      exact step3 39 51 (.caseSum a b c) a b c rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb ihc
  | foldrB k a b c iha ihb ihc =>
      exact step3 38 181 (.foldrB k a b c) a b c rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb ihc
  | tset a b c iha ihb ihc =>
      exact step3 52 88 (.tset a b c) a b c rfl rfl rfl rfl
        (fun h => by dsimp only [compilePureExpr] at h ⊢; conv_lhs => unfold liftExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte])
        (fun h => by conv_lhs => unfold qfExprLen; simp only [h, Bool.false_eq_true, ↓reduceIte]) (by omega) iha ihb ihc

private theorem liftCompLen_compilePureComp_le_qf {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (E : TEmbed T T')
    (tbl : OpQTbl O₂ T') (stbl : SampQTbl I₂ T') (opL : O₂.Op → ℕ) (sL : ℕ)
    (qL : (withOpQ I₂ E tbl stbl).Tag → ℕ)
    (qOp : O₁.Op → Bool) (tOpL mOpL : O₁.Op → ℕ) (sW : I₁.smp.Samp → ℕ) (qW : I₁.Tag → ℕ)
    (hqOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o)
    (hmOp : ∀ o, liftExprLen tbl opL (fun g => qL (.inl g)) (M.opMacro o) ≤ mOpL o)
    (hsW : ∀ s, liftCompLen I₂ E tbl stbl opL sL qL (M.sampMacro s) ≤ sW s)
    (hqW : ∀ g, liftCompLen I₂ E tbl stbl opL sL qL (M.queryMacro g) ≤ qW g) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      liftCompLen I₂ E tbl stbl opL sL qL (compilePureComp M c) ≤
        qfCompLen qOp tOpL mOpL sW qW c
  | _, _, .ret e => liftExprLen_compilePureExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp e
  | _, _, .bind c k => by
      have hc := liftCompLen_compilePureComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW c
      have hk := liftCompLen_compilePureComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW k
      dsimp only [compilePureComp, liftCompLen, qfCompLen]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hb := liftExprLen_compilePureExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp b
      have hc := liftCompLen_compilePureComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW c
      have hd := liftCompLen_compilePureComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW d
      dsimp only [compilePureComp, liftCompLen, qfCompLen]
      cases hq : exprQFree qOp b with
      | true =>
          rw [qFree_compilePureExpr M tbl qOp hqOp b hq]; simp only [↓reduceIte]; omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  | _, _, .sample s e => by
      have he := liftExprLen_compilePureExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp e
      have hs := hsW s
      dsimp only [compilePureComp, compWkTop1, liftCompLen, qfCompLen]
      rw [liftCompLen_renameM]; omega
  | _, _, .query g e => by
      have he := liftExprLen_compilePureExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp e
      have hq := hqW g
      dsimp only [compilePureComp, compWkTop1, liftCompLen, qfCompLen]
      rw [liftCompLen_renameM]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have he := liftExprLen_compilePureExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp e
      have hb := liftCompLen_compilePureComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW b
      dsimp only [compilePureComp, liftCompLen, qfCompLen]
      cases hq : exprQFree qOp e with
      | true =>
          rw [qFree_compilePureExpr M tbl qOp hqOp e hq]; simp only [↓reduceIte]; omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have hl := liftExprLen_compilePureExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp l
      have hp := liftCompLen_compilePureComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW p
      have hmk := liftExprLen_compilePureExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp mk
      dsimp only [compilePureComp, liftCompLen, qfCompLen]
      cases hql : exprQFree qOp l <;> cases hqmk : exprQFree qOp mk
      · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
      · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]; split_ifs <;> omega
      · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
      · rw [qFree_compilePureExpr M tbl qOp hqOp l hql,
          qFree_compilePureExpr M tbl qOp hqOp mk hqmk]
        simp only [Bool.and_self, ↓reduceIte]; omega
  | _, _, .foldM _ l z f => by
      have hl := liftExprLen_compilePureExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp l
      have hz := liftExprLen_compilePureExpr_le_qf M tbl opL _ qOp tOpL mOpL hqOp htOp hmOp z
      have hf := liftCompLen_compilePureComp_le_qf M E tbl stbl opL sL qL qOp tOpL mOpL sW qW
        hqOp htOp hmOp hsW hqW f
      dsimp only [compilePureComp, liftCompLen, qfCompLen]
      cases hql : exprQFree qOp l <;> cases hqz : exprQFree qOp z
      · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
      · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]; split_ifs <;> omega
      · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
      · rw [qFree_compilePureExpr M tbl qOp hqOp l hql,
          qFree_compilePureExpr M tbl qOp hqOp z hqz]
        simp only [Bool.and_self, ↓reduceIte]; omega

end PureMacroQf

/-! ## §2. Exact Ext-Lift Identities & `liftExprLen = qfExprLen` on `atomicFsOps` -/

section SharpExtLift

variable {ℓ : ℕ} {Pt : Type}
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {lam : Pt}

private def fsOpLenS : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpLenTight p
  | .inr _ => 0

private def fsQOp : (atomicFsOps ℓ Pt C encT).Op → Bool
  | .inl _ => true
  | .inr _ => false

private def fsMOpL : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpLenTight p + 6
  | .inr (.inl _) => 218
  | .inr (.inr o) => sessSymTagLenSharp o + 18

private def fsQOpExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → Bool
  | .inl o => fsQOp o
  | .inr _ => true

private def fsMOpLExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsMOpL o
  | .inr (.idKey _) => 27
  | .inr (.lIds66 _) => 342

private def fsOpQLS {ι' : Type} {T' : OracleSpec ι'} {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (g : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) : ℕ :=
  match g.1 with
  | .inl _ => 1100
  | .inr (.inl _) => 200
  | .inr (.inr o) => sessSymTagLenSharp o

private theorem qFree_fsTbl_eq {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      qFree (fsTbl ℓ Pt pe C encT) e = exprQFree (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      have ih := qFree_fsTbl_eq pe a
      rcases o with p | (⟨⟩ | o)
      · change (!false && qFree (fsTbl ℓ Pt pe C encT) a) = (true && exprQFree fsQOp a)
        rw [ih]; rfl
      · change (!true && qFree (fsTbl ℓ Pt pe C encT) a) = (false && exprQFree fsQOp a)
        rw [ih]; rfl
      · change (!true && qFree (fsTbl ℓ Pt pe C encT) a) = (false && exprQFree fsQOp a)
        rw [ih]; rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => qFree_fsTbl_eq pe a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [qFree, exprQFree]; rw [qFree_fsTbl_eq pe a, qFree_fsTbl_eq pe b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [qFree, exprQFree]
      rw [qFree_fsTbl_eq pe a, qFree_fsTbl_eq pe b, qFree_fsTbl_eq pe c]

private theorem qFree_fsExt_eq {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t),
      qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) e =
        exprQFree (fsQOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      have ih := qFree_fsExt_eq pe a
      rcases o with (p | (⟨⟩ | o)) | (_ | _)
      · change (!false && qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) a) = (true && exprQFree fsQOpExt a)
        rw [ih]; rfl
      · change (!true && qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) a) = (false && exprQFree fsQOpExt a)
        rw [ih]; rfl
      · change (!true && qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) a) = (false && exprQFree fsQOpExt a)
        rw [ih]; rfl
      · change (!false && qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) a) = (true && exprQFree fsQOpExt a)
        rw [ih]; rfl
      · change (!false && qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) a) = (true && exprQFree fsQOpExt a)
        rw [ih]; rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => qFree_fsExt_eq pe a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [qFree, exprQFree]; rw [qFree_fsExt_eq pe a, qFree_fsExt_eq pe b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [qFree, exprQFree]
      rw [qFree_fsExt_eq pe a, qFree_fsExt_eq pe b, qFree_fsExt_eq pe c]

private theorem liftExprLen_fsTbl_eq_qf {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    liftExprLen (fsTbl ℓ Pt pe C encT) fsOpLenS fsOpQLS e =
      qfExprLen (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) fsOpLenS fsMOpL e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      have hq := qFree_fsTbl_eq pe a
      rcases o with p | (⟨⟩ | o)
      · change (if (!false && qFree (fsTbl ℓ Pt pe C encT) a) = true then
            tightExprLen fsOpLenS a + pureOpLenTight p
          else liftExprLen (fsTbl ℓ Pt pe C encT) fsOpLenS fsOpQLS a + pureOpLenTight p + 12) =
          (if (true && exprQFree fsQOp a) = true then
            tightExprLen fsOpLenS a + pureOpLenTight p
          else qfExprLen fsQOp fsOpLenS fsMOpL a + (pureOpLenTight p + 6) + 6)
        rw [hq, ih]; simp only [Bool.not_false]; split_ifs <;> omega
      · change (if (!true && qFree (fsTbl ℓ Pt pe C encT) a) = true then
            tightExprLen fsOpLenS a + 0
          else liftExprLen (fsTbl ℓ Pt pe C encT) fsOpLenS fsOpQLS a + 200 + 24) =
          (if (false && exprQFree fsQOp a) = true then
            tightExprLen fsOpLenS a + 0
          else qfExprLen fsQOp fsOpLenS fsMOpL a + 218 + 6)
        rw [hq, ih]; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · change (if (!true && qFree (fsTbl ℓ Pt pe C encT) a) = true then
            tightExprLen fsOpLenS a + 0
          else liftExprLen (fsTbl ℓ Pt pe C encT) fsOpLenS fsOpQLS a + sessSymTagLenSharp o + 24) =
          (if (false && exprQFree fsQOp a) = true then
            tightExprLen fsOpLenS a + 0
          else qfExprLen fsQOp fsOpLenS fsMOpL a + (sessSymTagLenSharp o + 18) + 6)
        rw [hq, ih]; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      unfold liftExprLen qfExprLen; dsimp only
      rw [qFree_fsTbl_eq pe, ih]
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2 | and a b ih1 ih2
  | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2 | appendL _ a b ih1 ih2
  | findB _ a b ih1 ih2 | anyB _ a b ih1 ih2 | mapB _ a b ih1 ih2 | tget a b ih1 ih2
  | letE a b ih1 ih2 =>
      unfold liftExprLen qfExprLen; dsimp only
      rw [qFree_fsTbl_eq pe, ih1, ih2]
  | ite a b c ih1 ih2 ih3 | caseOpt a b c ih1 ih2 ih3 | caseSum a b c ih1 ih2 ih3
  | foldrB _ a b c ih1 ih2 ih3 | tset a b c ih1 ih2 ih3 =>
      unfold liftExprLen qfExprLen; dsimp only
      rw [qFree_fsTbl_eq pe, ih1, ih2, ih3]

private theorem liftExprLen_fsExt_eq_qf {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) e =
      qfExprLen (fsQOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (dynOpLen fsOpLenS) fsMOpLExt e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      have hq := qFree_fsExt_eq pe a
      rcases o with (p | (⟨⟩ | o)) | (_ | _)
      · change (if (!false && qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + pureOpLenTight p
          else liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
              (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) a + pureOpLenTight p + 12) =
          (if (true && exprQFree fsQOpExt a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + pureOpLenTight p
          else qfExprLen fsQOpExt (dynOpLen fsOpLenS) fsMOpLExt a + (pureOpLenTight p + 6) + 6)
        rw [hq, ih]; simp only [Bool.not_false]; split_ifs <;> omega
      · change (if (!true && qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 0
          else liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
              (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) a + 200 + 24) =
          (if (false && exprQFree fsQOpExt a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 0
          else qfExprLen fsQOpExt (dynOpLen fsOpLenS) fsMOpLExt a + 218 + 6)
        rw [hq, ih]; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · change (if (!true && qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 0
          else liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
              (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) a + sessSymTagLenSharp o + 24) =
          (if (false && exprQFree fsQOpExt a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 0
          else qfExprLen fsQOpExt (dynOpLen fsOpLenS) fsMOpLExt a + (sessSymTagLenSharp o + 18) + 6)
        rw [hq, ih]; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
      · change (if (!false && qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 21
          else liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
              (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) a + 21 + 12) =
          (if (true && exprQFree fsQOpExt a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 21
          else qfExprLen fsQOpExt (dynOpLen fsOpLenS) fsMOpLExt a + 27 + 6)
        rw [hq, ih]; simp only [Bool.not_false]
      · change (if (!false && qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 336
          else liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
              (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) a + 336 + 12) =
          (if (true && exprQFree fsQOpExt a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 336
          else qfExprLen fsQOpExt (dynOpLen fsOpLenS) fsMOpLExt a + 342 + 6)
        rw [hq, ih]; simp only [Bool.not_false]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      unfold liftExprLen qfExprLen; dsimp only
      rw [qFree_fsExt_eq pe, ih]
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2 | and a b ih1 ih2
  | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2 | appendL _ a b ih1 ih2
  | findB _ a b ih1 ih2 | anyB _ a b ih1 ih2 | mapB _ a b ih1 ih2 | tget a b ih1 ih2
  | letE a b ih1 ih2 =>
      unfold liftExprLen qfExprLen; dsimp only
      rw [qFree_fsExt_eq pe, ih1, ih2]
  | ite a b c ih1 ih2 ih3 | caseOpt a b c ih1 ih2 ih3 | caseSum a b c ih1 ih2 ih3
  | foldrB _ a b c ih1 ih2 ih3 | tset a b c ih1 ih2 ih3 =>
      unfold liftExprLen qfExprLen; dsimp only
      rw [qFree_fsExt_eq pe, ih1, ih2, ih3]

private theorem exprQFree_liftStaticE_fs :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      exprQFree (fsQOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (liftStaticE e) =
        exprQFree (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by dsimp only [liftStaticE, exprQFree, fsQOpExt]; rw [exprQFree_liftStaticE_fs a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprQFree_liftStaticE_fs a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, exprQFree]; rw [exprQFree_liftStaticE_fs a, exprQFree_liftStaticE_fs b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, exprQFree]
      rw [exprQFree_liftStaticE_fs a, exprQFree_liftStaticE_fs b, exprQFree_liftStaticE_fs c]

private theorem tightExprLen_liftStaticE_fs :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      tightExprLen (dynOpLen fsOpLenS) (liftStaticE e) = tightExprLen fsOpLenS e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by
      dsimp only [liftStaticE, tightExprLen, dynOpLen]; rw [tightExprLen_liftStaticE_fs a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [liftStaticE, tightExprLen]; rw [tightExprLen_liftStaticE_fs a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, tightExprLen]
      rw [tightExprLen_liftStaticE_fs a, tightExprLen_liftStaticE_fs b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, tightExprLen]
      rw [tightExprLen_liftStaticE_fs a, tightExprLen_liftStaticE_fs b, tightExprLen_liftStaticE_fs c]

private theorem qfExprLen_liftStaticE_fs
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    qfExprLen (fsQOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (dynOpLen fsOpLenS) fsMOpLExt
        (liftStaticE e) =
      qfExprLen (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) fsOpLenS fsMOpL e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      have hq := exprQFree_liftStaticE_fs (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (.op o a)
      have ht := tightExprLen_liftStaticE_fs (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (.op o a)
      unfold qfExprLen; rw [hq, ht]; dsimp only [liftStaticE]; rw [ih]; rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      unfold qfExprLen
      rw [exprQFree_liftStaticE_fs, tightExprLen_liftStaticE_fs]
      dsimp only [liftStaticE]; rw [ih]
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2 | and a b ih1 ih2
  | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2 | appendL _ a b ih1 ih2
  | findB _ a b ih1 ih2 | anyB _ a b ih1 ih2 | mapB _ a b ih1 ih2 | tget a b ih1 ih2
  | letE a b ih1 ih2 =>
      unfold qfExprLen
      rw [exprQFree_liftStaticE_fs, tightExprLen_liftStaticE_fs]
      dsimp only [liftStaticE]; rw [ih1, ih2]
  | ite a b c ih1 ih2 ih3 | caseOpt a b c ih1 ih2 ih3 | caseSum a b c ih1 ih2 ih3
  | foldrB _ a b c ih1 ih2 ih3 | tset a b c ih1 ih2 ih3 =>
      unfold qfExprLen
      rw [exprQFree_liftStaticE_fs, tightExprLen_liftStaticE_fs]
      dsimp only [liftStaticE]; rw [ih1, ih2, ih3]

private theorem qFree_liftStaticE_f8 [DecidableEq Pt] [Zero Pt] {ιW : Type} {W : OracleSpec ιW} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      qFree (dynOpQTbl (f8Tbl (W := W))) (liftStaticE e) = qFree (f8Tbl (W := W)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      dsimp only [liftStaticE, qFree, dynOpQTbl]
      rw [Option.isSome_map, qFree_liftStaticE_f8 a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => qFree_liftStaticE_f8 a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, qFree]; rw [qFree_liftStaticE_f8 a, qFree_liftStaticE_f8 b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, qFree]
      rw [qFree_liftStaticE_f8 a, qFree_liftStaticE_f8 b, qFree_liftStaticE_f8 c]

private theorem tightExprLen_liftStaticE_f8 [DecidableEq Pt] [Zero Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      tightExprLen (dynOpLen f8OpL) (liftStaticE e) = tightExprLen f8OpL e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by dsimp only [liftStaticE, tightExprLen, dynOpLen]; rw [tightExprLen_liftStaticE_f8 a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by dsimp only [liftStaticE, tightExprLen]; rw [tightExprLen_liftStaticE_f8 a]
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, tightExprLen]
      rw [tightExprLen_liftStaticE_f8 a, tightExprLen_liftStaticE_f8 b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, tightExprLen]
      rw [tightExprLen_liftStaticE_f8 a, tightExprLen_liftStaticE_f8 b, tightExprLen_liftStaticE_f8 c]

private theorem liftExprLen_liftStaticE_f8 [DecidableEq Pt] [Zero Pt] {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
        (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftStaticE e) =
      liftExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W)) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      simp only [liftStaticE, liftExprLen, qFree, dynOpQTbl, Option.isSome_map,
        qFree_liftStaticE_f8 a, tightExprLen, tightExprLen_liftStaticE_f8 a, ih,
        dynOpLen, dynOpQL]; rfl
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      simp only [liftStaticE, liftExprLen, qFree, qFree_liftStaticE_f8 a, tightExprLen,
        tightExprLen_liftStaticE_f8 a, ih]; rfl
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2 | and a b ih1 ih2
  | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2 | appendL _ a b ih1 ih2
  | findB _ a b ih1 ih2 | anyB _ a b ih1 ih2 | mapB _ a b ih1 ih2 | tget a b ih1 ih2
  | letE a b ih1 ih2 =>
      simp only [liftStaticE, liftExprLen, qFree, qFree_liftStaticE_f8 a, qFree_liftStaticE_f8 b,
        tightExprLen, tightExprLen_liftStaticE_f8 a, tightExprLen_liftStaticE_f8 b, ih1, ih2]; rfl
  | ite a b c ih1 ih2 ih3 | caseOpt a b c ih1 ih2 ih3 | caseSum a b c ih1 ih2 ih3
  | foldrB _ a b c ih1 ih2 ih3 | tset a b c ih1 ih2 ih3 =>
      simp only [liftStaticE, liftExprLen, qFree, qFree_liftStaticE_f8 a, qFree_liftStaticE_f8 b,
        qFree_liftStaticE_f8 c, tightExprLen, tightExprLen_liftStaticE_f8 a,
        tightExprLen_liftStaticE_f8 b, tightExprLen_liftStaticE_f8 c, ih1, ih2, ih3]; rfl

private theorem liftCompLen_liftStaticC_f8 [DecidableEq Pt] [Zero Pt] {ι ιW : Type}
    {T : OracleSpec ι} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (stbl : SampQTbl I (unifSpec + (sessPrimSpec ℓ Pt + W))) (sL : ℕ)
    (qL : (withOpQ I E (f8Tbl (W := W)) stbl).Tag → ℕ)
    (hqOp : ∀ g, qL (.inl g) = f8OpQL (W := W) g) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      liftCompLen I E (dynOpQTbl (f8Tbl (W := W))) stbl (dynOpLen f8OpL) sL
          (dynTagQL I E (f8Tbl (W := W)) stbl qL) (liftStaticC c) =
        liftCompLen I E (f8Tbl (W := W)) stbl f8OpL sL qL c
  | _, _, .ret e => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]; rw [h1, h2]; exact liftExprLen_liftStaticE_f8 e
  | _, _, .bind c k => by
      dsimp only [liftStaticC, liftCompLen]
      rw [liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp c,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 b, liftExprLen_liftStaticE_f8 b,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp c,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp d]
  | _, _, .sample s e => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 e, liftExprLen_liftStaticE_f8 e]
      by_cases hst : (stbl s).isSome = true
      · simp only [hst, ↓reduceDIte, dynTagQL]
      · have hf : (stbl s).isSome = false := Bool.eq_false_iff.mpr hst
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]
  | _, _, .query g e => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 e, liftExprLen_liftStaticE_f8 e]; rfl
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 e, liftExprLen_liftStaticE_f8 e,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp b]
  | _, _, .consumeFirstM _ l p mk => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 l, liftExprLen_liftStaticE_f8 l,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp p,
        qFree_liftStaticE_f8 mk, liftExprLen_liftStaticE_f8 mk]
  | _, _, .foldM _ l z f => by
      have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
      have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
          dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := by funext g; dsimp only [dynTagQL]; rw [h2]
      dsimp only [liftStaticC, liftCompLen]
      rw [h1, h2, qFree_liftStaticE_f8 l, liftExprLen_liftStaticE_f8 l,
        qFree_liftStaticE_f8 z, liftExprLen_liftStaticE_f8 z,
        liftCompLen_liftStaticC_f8 I E stbl sL qL hqOp f]

private theorem qFree_liftFsExprExt [DecidableEq Pt] [Zero Pt] {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      rcases o with o | (_ | _)
      · rcases o with p | (⟨⟩ | o)
        · change (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) =
            (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a)
          exact congrArg _ ih
        · change (!true && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) =
            (!true && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a)
          exact congrArg _ ih
        · change (!true && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) =
            (!true && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a)
          exact congrArg _ ih
      · change (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) =
          (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a)
        exact congrArg _ ih
      · change (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) =
          (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a)
        exact congrArg _ ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => dsimp only [liftFsExprExt, qFree]; rw [ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftFsExprExt, qFree]; rw [ih1, ih2, ih3]

private theorem tightExprLen_liftFsExprExt [DecidableEq Pt] [Zero Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      tightExprLen (dynOpLen fsOpLenS) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      rcases o with o | (_ | _)
      · have ho : f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
            (lam := lam) (.inl o) = fsOpLenS o := by rcases o with _ | _ <;> rfl
        change tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) +
            f8OpL (.inl o) = tightExprLen (dynOpLen fsOpLenS) a + fsOpLenS o
        rw [ho]; exact congrArg (· + _) ih
      · change tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 21 =
          tightExprLen (dynOpLen fsOpLenS) a + 21
        exact congrArg (· + 21) ih
      · change tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 336 =
          tightExprLen (dynOpLen fsOpLenS) a + 336
        exact congrArg (· + 336) ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      dsimp only [liftFsExprExt, tightExprLen]; rw [ih]
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => dsimp only [liftFsExprExt, tightExprLen]; rw [ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftFsExprExt, tightExprLen]; rw [ih1, ih2, ih3]

private theorem liftExprLen_liftFsExprExt [DecidableEq Pt] [Zero Pt] {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
        (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT))
        (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
      have hq := qFree_liftFsExprExt (W := W) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) a
      have ht := tightExprLen_liftFsExprExt (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) a
      rcases o with o | (_ | _)
      · rcases o with p | (⟨⟩ | o)
        · change (if (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) = true then
              tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + pureOpLenTight p
            else liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
              (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + pureOpLenTight p + 12) =
            (if (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a) = true then
              tightExprLen (dynOpLen fsOpLenS) a + pureOpLenTight p
            else liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) (dynOpLen fsOpLenS)
              (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) a + pureOpLenTight p + 12)
          rw [hq, ht, ih]
        · change (if (!true && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) = true then
              tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 0
            else liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
              (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 200 + 24) =
            (if (!true && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a) = true then
              tightExprLen (dynOpLen fsOpLenS) a + 0
            else liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) (dynOpLen fsOpLenS)
              (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) a + 200 + 24)
          rw [hq, ht, ih]
        · change (if (!true && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) = true then
              tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 0
            else liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
              (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + sessSymTagLenSharp o + 24) =
            (if (!true && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a) = true then
              tightExprLen (dynOpLen fsOpLenS) a + 0
            else liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) (dynOpLen fsOpLenS)
              (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) a + sessSymTagLenSharp o + 24)
          rw [hq, ht, ih]
      · change (if (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) = true then
            tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 21
          else liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
            (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 21 + 12) =
          (if (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 21
          else liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) (dynOpLen fsOpLenS)
            (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) a + 21 + 12)
        rw [hq, ht, ih]
      · change (if (!false && qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a)) = true then
            tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 336
          else liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
            (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam a) + 336 + 12) =
          (if (!false && qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) a) = true then
            tightExprLen (dynOpLen fsOpLenS) a + 336
          else liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) (dynOpLen fsOpLenS)
            (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) a + 336 + 12)
        rw [hq, ht, ih]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      simp only [liftFsExprExt, liftExprLen, qFree, qFree_liftFsExprExt a, tightExprLen,
        tightExprLen_liftFsExprExt a, ih]; rfl
  | add a b ih1 ih2 | sub a b ih1 ih2 | lt a b ih1 ih2 | eqN a b ih1 ih2 | and a b ih1 ih2
  | pair a b ih1 ih2 | cons a b ih1 ih2 | take a b ih1 ih2 | appendL _ a b ih1 ih2
  | findB _ a b ih1 ih2 | anyB _ a b ih1 ih2 | mapB _ a b ih1 ih2 | tget a b ih1 ih2
  | letE a b ih1 ih2 =>
      simp only [liftFsExprExt, liftExprLen, qFree, qFree_liftFsExprExt a, qFree_liftFsExprExt b,
        tightExprLen, tightExprLen_liftFsExprExt a, tightExprLen_liftFsExprExt b, ih1, ih2]; rfl
  | ite a b c ih1 ih2 ih3 | caseOpt a b c ih1 ih2 ih3 | caseSum a b c ih1 ih2 ih3
  | foldrB _ a b c ih1 ih2 ih3 | tset a b c ih1 ih2 ih3 =>
      simp only [liftFsExprExt, liftExprLen, qFree, qFree_liftFsExprExt a, qFree_liftFsExprExt b,
        qFree_liftFsExprExt c, tightExprLen, tightExprLen_liftFsExprExt a,
        tightExprLen_liftFsExprExt b, tightExprLen_liftFsExprExt c, ih1, ih2, ih3]; rfl

private theorem dynTagQL_f8WithChalLen_inl [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ) :
    (fun g => dynTagQL (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (f8Tbl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (W := W))
      (ptStbl ℓ Pt W I) (f8WithChalLen I chalLen) (.inl g)) =
    dynOpQL (f8Tbl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (W := W))
      (f8OpQL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (W := W)) := rfl

private theorem liftCompLen_liftFsCoinCompExt [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (sL : ℕ) (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) sL
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) =
        liftCompLen (coinOnlyBaseIface ℓ Pt)
          (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
          (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
          (fun _ => none) (dynOpLen fsOpLenS) sL
          (fun g => match g with
            | .inl g₁ => dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS g₁
            | .inr (.inl s) => nomatch s.2
            | .inr (.inr g₀) => nomatch g₀) c
  | _, _, .ret e => by
      dsimp only [liftFsCoinCompExt, liftCompLen]; rw [dynTagQL_f8WithChalLen_inl]; exact liftExprLen_liftFsExprExt e
  | _, _, .sample s e => by
      have h1 := dynTagQL_f8WithChalLen_inl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) (W := FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) chalLen
      cases s with
      | bool | index _ =>
          dsimp only [liftFsCoinCompExt, liftBaseSampExt, liftCompLen]
          rw [h1]; dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
          rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]
      | base b =>
          cases b <;>
            (dsimp only [liftFsCoinCompExt, liftBaseSampExt, liftCompLen]
             rw [h1]; dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
             rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e])
  | _, _, .query g _ => nomatch g
  | _, _, .bind c k => by
      dsimp only [liftFsCoinCompExt, liftCompLen]
      rw [liftCompLen_liftFsCoinCompExt sL chalLen c, liftCompLen_liftFsCoinCompExt sL chalLen k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftFsCoinCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt b, liftExprLen_liftFsExprExt b,
        liftCompLen_liftFsCoinCompExt sL chalLen c, liftCompLen_liftFsCoinCompExt sL chalLen d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftFsCoinCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e,
        liftCompLen_liftFsCoinCompExt sL chalLen b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftFsCoinCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        liftCompLen_liftFsCoinCompExt sL chalLen p, qFree_liftFsExprExt mk, liftExprLen_liftFsExprExt mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftFsCoinCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt z, liftExprLen_liftFsExprExt z,
        liftCompLen_liftFsCoinCompExt sL chalLen f]

private def noQuerySlotQL
    (Eslot : TEmbed (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ))) :
    (withOpQ (slotOtccaTargetIface ℓ Pt) Eslot
      (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
      (fun _ => none)).Tag → ℕ
  | .inl g₁ => dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS g₁
  | .inr (.inl s) => nomatch s.2
  | .inr (.inr _) => 50

private theorem liftCompLen_liftNoQuerySlotCompExt_le [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (Eslot : TEmbed (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)))
    (sL : ℕ) (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) sL
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) ≤
        liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
          (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
          (fun _ => none) (dynOpLen fsOpLenS) sL
          (noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot) c
  | _, _, .ret e => by
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]; rw [dynTagQL_f8WithChalLen_inl]
      exact le_of_eq (liftExprLen_liftFsExprExt e)
  | _, _, .sample s e => by
      have h1 := dynTagQL_f8WithChalLen_inl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam) (W := FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) chalLen
      cases s with
      | bool | index _ =>
          dsimp only [liftNoQuerySlotCompExt, liftBaseSampExt, liftCompLen]
          rw [h1]; dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
          rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]; exact le_rfl
      | base b =>
          cases b <;>
            (dsimp only [liftNoQuerySlotCompExt, liftBaseSampExt, liftCompLen]
             rw [h1]; dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
             rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]; exact le_rfl)
  | _, _, .query g e => by
      cases g <;>
        (dsimp only [liftNoQuerySlotCompExt, liftCompLen, noQuerySlotQL]
         rw [liftExprLen_renameM]
         simp only [liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega)
  | _, _, .bind c k => by
      have hc := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen c
      have hk := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen k
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]
      exact Nat.add_le_add_right (Nat.add_le_add hc hk) 6
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have hc := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen c
      have hd := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen d
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt b, liftExprLen_liftFsExprExt b]
      exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hc _) hd) _
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      have hb := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen b
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]
      exact Nat.add_le_add_right (Nat.add_le_add_left hb _) _
  | _, _, .consumeFirstM _ l p mk => by
      have hp := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen p
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt mk, liftExprLen_liftFsExprExt mk]
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hp _) _) _
  | _, _, .foldM _ l z f => by
      have hf := liftCompLen_liftNoQuerySlotCompExt_le Eslot sL chalLen f
      dsimp only [liftNoQuerySlotCompExt, liftCompLen]
      rw [dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt z, liftExprLen_liftFsExprExt z]
      exact Nat.add_le_add_right (Nat.add_le_add_left hf _) _

private theorem liftCompLen_liftFsSlotCompExt [DecidableEq Pt] [Zero Pt] {ιW : Type} {W : OracleSpec ιW}
    (E : TEmbed (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (sL : ℕ) (qTag : OTCCATag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      liftCompLen (slotOtccaTargetIface ℓ Pt) E
          (dynOpQTbl (f8Tbl (W := W))) (fun _ => none) (dynOpLen f8OpL) sL
          (fun g => match g with
            | .inl g₁ => dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) g₁
            | .inr (.inl s) => nomatch s.2
            | .inr (.inr g₀) => qTag g₀)
          (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
        liftCompLen (slotOtccaTargetIface ℓ Pt) E
          (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT))
          (fun _ => none) (dynOpLen fsOpLenS) sL
          (fun g => match g with
            | .inl g₁ => dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS g₁
            | .inr (.inl s) => nomatch s.2
            | .inr (.inr g₀) => qTag g₀) c
  | _, _, .ret e => liftExprLen_liftFsExprExt e
  | _, _, .sample _ e => by
      dsimp only [liftFsSlotCompExt, liftCompLen, Option.isSome]
      simp only [Bool.false_eq_true, ↓reduceDIte]
      rw [qFree_liftFsExprExt e]
      exact congrArg (fun x => x + sL + if qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) e = true then 0 else 12) (liftExprLen_liftFsExprExt e)
  | _, _, .query _ e => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]
  | _, _, .bind c k => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [liftCompLen_liftFsSlotCompExt E sL qTag c, liftCompLen_liftFsSlotCompExt E sL qTag k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [qFree_liftFsExprExt b, liftExprLen_liftFsExprExt b,
        liftCompLen_liftFsSlotCompExt E sL qTag c, liftCompLen_liftFsSlotCompExt E sL qTag d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e,
        liftCompLen_liftFsSlotCompExt E sL qTag b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        liftCompLen_liftFsSlotCompExt E sL qTag p, qFree_liftFsExprExt mk, liftExprLen_liftFsExprExt mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftFsSlotCompExt, liftCompLen]
      rw [qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt z, liftExprLen_liftFsExprExt z,
        liftCompLen_liftFsSlotCompExt E sL qTag f]

private theorem exprVarCount_liftFsExprExt [DecidableEq Pt] [Zero Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    exprVarCount (liftFsExprExt ℓ Pt C Dh encPt encT lam e) = exprVarCount e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih => rcases o with _ | (_ | _) <;> exact ih
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => dsimp only [liftFsExprExt, exprVarCount]; rw [ih1, ih2]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftFsExprExt, exprVarCount]; rw [ih1, ih2, ih3]

private theorem compVarCount_liftFsSlotCompExt [DecidableEq Pt] [Zero Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compVarCount (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compVarCount c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprVarCount_liftFsExprExt e
  | _, _, .bind c k => by
      dsimp only [liftFsSlotCompExt, compVarCount]
      rw [compVarCount_liftFsSlotCompExt c, compVarCount_liftFsSlotCompExt k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftFsSlotCompExt, compVarCount]
      rw [exprVarCount_liftFsExprExt b, compVarCount_liftFsSlotCompExt c, compVarCount_liftFsSlotCompExt d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftFsSlotCompExt, compVarCount]
      rw [exprVarCount_liftFsExprExt e, compVarCount_liftFsSlotCompExt b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftFsSlotCompExt, compVarCount]
      rw [exprVarCount_liftFsExprExt l, compVarCount_liftFsSlotCompExt p, exprVarCount_liftFsExprExt mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftFsSlotCompExt, compVarCount]
      rw [exprVarCount_liftFsExprExt l, exprVarCount_liftFsExprExt z, compVarCount_liftFsSlotCompExt f]

private theorem compSmallCtrlNodes_liftFsSlotCompExt [DecidableEq Pt] [Zero Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compSmallCtrlNodes (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compSmallCtrlNodes c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftFsSlotCompExt, compSmallCtrlNodes]
      rw [compSmallCtrlNodes_liftFsSlotCompExt c, compSmallCtrlNodes_liftFsSlotCompExt k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftFsSlotCompExt, compSmallCtrlNodes]; rw [compSmallCtrlNodes_liftFsSlotCompExt b]

private theorem compLoopCtrlNodes_liftFsSlotCompExt [DecidableEq Pt] [Zero Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compLoopCtrlNodes (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compLoopCtrlNodes c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftFsSlotCompExt, compLoopCtrlNodes]
      rw [compLoopCtrlNodes_liftFsSlotCompExt c, compLoopCtrlNodes_liftFsSlotCompExt k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftFsSlotCompExt, compLoopCtrlNodes]; rw [compLoopCtrlNodes_liftFsSlotCompExt b]

private theorem compQWeight_liftFsSlotCompExt [DecidableEq Pt] [Zero Pt] (w : OTCCATag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compQWeight w (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compQWeight w c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftFsSlotCompExt, compQWeight]
      rw [compQWeight_liftFsSlotCompExt w c, compQWeight_liftFsSlotCompExt w k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftFsSlotCompExt, compQWeight]; rw [compQWeight_liftFsSlotCompExt w b]

private theorem exprVarCount_liftStaticE {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      exprVarCount (liftStaticE e) = exprVarCount e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprVarCount_liftStaticE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [liftStaticE, exprVarCount]
      rw [exprVarCount_liftStaticE a, exprVarCount_liftStaticE b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, exprVarCount]
      rw [exprVarCount_liftStaticE a, exprVarCount_liftStaticE b, exprVarCount_liftStaticE c]

private theorem compVarCount_liftStaticC {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compVarCount (liftStaticC c) = compVarCount c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprVarCount_liftStaticE e
  | _, _, .bind c k => by
      dsimp only [liftStaticC, compVarCount]; rw [compVarCount_liftStaticC c, compVarCount_liftStaticC k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftStaticC, compVarCount]
      rw [exprVarCount_liftStaticE b, compVarCount_liftStaticC c, compVarCount_liftStaticC d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftStaticC, compVarCount]
      rw [exprVarCount_liftStaticE e, compVarCount_liftStaticC b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftStaticC, compVarCount]
      rw [exprVarCount_liftStaticE l, compVarCount_liftStaticC p, exprVarCount_liftStaticE mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftStaticC, compVarCount]
      rw [exprVarCount_liftStaticE l, exprVarCount_liftStaticE z, compVarCount_liftStaticC f]

private theorem compSmallCtrlNodes_liftStaticC [DecidableEq Pt] [Zero Pt] {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      compSmallCtrlNodes (liftStaticC c) = compSmallCtrlNodes c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftStaticC, compSmallCtrlNodes]
      rw [compSmallCtrlNodes_liftStaticC c, compSmallCtrlNodes_liftStaticC k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftStaticC, compSmallCtrlNodes]; rw [compSmallCtrlNodes_liftStaticC b]

private theorem compLoopCtrlNodes_liftStaticC [DecidableEq Pt] [Zero Pt] {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      compLoopCtrlNodes (liftStaticC c) = compLoopCtrlNodes c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftStaticC, compLoopCtrlNodes]
      rw [compLoopCtrlNodes_liftStaticC c, compLoopCtrlNodes_liftStaticC k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftStaticC, compLoopCtrlNodes]; rw [compLoopCtrlNodes_liftStaticC b]

private theorem compQWeight_liftStaticC [DecidableEq Pt] [Zero Pt] {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (w : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      compQWeight w (liftStaticC c) = compQWeight w c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftStaticC, compQWeight]
      rw [compQWeight_liftStaticC w c, compQWeight_liftStaticC w k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [liftStaticC, compQWeight]; rw [compQWeight_liftStaticC w b]

private theorem compQWeight_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (w : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compQWeight w (compilePureComp M c) =
        compSQWeight (fun s => compQWeight w (M.sampMacro s))
          (fun g => compQWeight w (M.queryMacro g)) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureComp, compQWeight, compSQWeight, compWkTop1]
      rw [TightAdviceMacro.compQWeight_renameM, Nat.zero_add]
  | _, _, .query g _ => by
      dsimp only [compilePureComp, compQWeight, compSQWeight, compWkTop1]
      rw [TightAdviceMacro.compQWeight_renameM, Nat.zero_add]
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compilePureComp, compQWeight, compSQWeight]
      rw [compQWeight_compilePureComp M w c, compQWeight_compilePureComp M w k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureComp, compQWeight, compSQWeight]
      rw [compQWeight_compilePureComp M w b]

private theorem compSmallCtrlNodes_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compSmallCtrlNodes (compilePureComp M c) =
        compSmallCtrlNodes c +
          compSQWeight (fun s => compSmallCtrlNodes (M.sampMacro s) + 1)
            (fun g => compSmallCtrlNodes (M.queryMacro g) + 1) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureComp, compSmallCtrlNodes, compSQWeight, compWkTop1]
      rw [compSmallCtrlNodes_renameM]; omega
  | _, _, .query g _ => by
      dsimp only [compilePureComp, compSmallCtrlNodes, compSQWeight, compWkTop1]
      rw [compSmallCtrlNodes_renameM]; omega
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compilePureComp, compSmallCtrlNodes, compSQWeight]
      rw [compSmallCtrlNodes_compilePureComp M c, compSmallCtrlNodes_compilePureComp M k]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureComp, compSmallCtrlNodes, compSQWeight]
      rw [compSmallCtrlNodes_compilePureComp M b]

private theorem compLoopCtrlNodes_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compLoopCtrlNodes (compilePureComp M c) =
        compLoopCtrlNodes c +
          compSQWeight (fun s => compLoopCtrlNodes (M.sampMacro s))
            (fun g => compLoopCtrlNodes (M.queryMacro g)) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureComp, compLoopCtrlNodes, compSQWeight, compWkTop1]
      rw [compLoopCtrlNodes_renameM]
  | _, _, .query g _ => by
      dsimp only [compilePureComp, compLoopCtrlNodes, compSQWeight, compWkTop1]
      rw [compLoopCtrlNodes_renameM]
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compilePureComp, compLoopCtrlNodes, compSQWeight]
      rw [compLoopCtrlNodes_compilePureComp M c, compLoopCtrlNodes_compilePureComp M k]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureComp, compLoopCtrlNodes, compSQWeight]
      rw [compLoopCtrlNodes_compilePureComp M b]; omega

private theorem exprVarCount_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprVarCount (compilePureExpr M e) =
        exprVarCount e + exprOpW (fun o => exprVarCount (M.opMacro o)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
      dsimp only [compilePureExpr, exprVarCount, exprOpW,
        ReductionDsl.Expr.wkTop1]
      rw [exprVarCount_renameM, exprVarCount_compilePureExpr M a]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprVarCount_compilePureExpr M a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
      dsimp only [compilePureExpr, exprVarCount, exprOpW]
      rw [exprVarCount_compilePureExpr M a, exprVarCount_compilePureExpr M b]; omega
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [compilePureExpr, exprVarCount, exprOpW]
      rw [exprVarCount_compilePureExpr M a, exprVarCount_compilePureExpr M b,
        exprVarCount_compilePureExpr M c]; omega

private theorem compVarCount_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compVarCount (compilePureComp M c) =
        compVarCount c + compOpW (fun o => exprVarCount (M.opMacro o)) c +
          compSQWeight (fun s => compVarCount (M.sampMacro s))
            (fun g => compVarCount (M.queryMacro g)) c
  | _, _, .ret e => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureExpr]; omega
  | _, _, .sample s e => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight, compWkTop1]
      rw [compVarCount_renameM, exprVarCount_compilePureExpr]
  | _, _, .query g e => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight, compWkTop1]
      rw [compVarCount_renameM, exprVarCount_compilePureExpr]
  | _, _, .bind c k => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [compVarCount_compilePureComp M c, compVarCount_compilePureComp M k]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureExpr, compVarCount_compilePureComp M c,
        compVarCount_compilePureComp M d]; omega
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureExpr, compVarCount_compilePureComp M b]; omega
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureExpr, compVarCount_compilePureComp M p,
        exprVarCount_compilePureExpr]; omega
  | _, _, .foldM _ l z f => by
      dsimp only [compilePureComp, compVarCount, compOpW, compSQWeight]
      rw [exprVarCount_compilePureExpr, exprVarCount_compilePureExpr,
        compVarCount_compilePureComp M f]; omega

private theorem compQWeight_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (w : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compQWeight w (compilePureAuxComp M c) =
        compSQWeight (fun s => compQWeight w (M.sampMacro s))
          (fun g => compQWeight w (M.queryMacro g)) c
  | _, _, .ret _ => rfl
  | _, _, .sample s _ => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight,
        Computational.Proofs.ReductionDsl.MacroLift.callMacroAux]
      rw [TightAdviceMacro.compQWeight_renameM, Nat.zero_add]
  | _, _, .query g _ => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight,
        Computational.Proofs.ReductionDsl.MacroLift.callMacroAux]
      rw [TightAdviceMacro.compQWeight_renameM, Nat.zero_add]
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight]
      rw [compQWeight_compilePureAuxComp M w c, compQWeight_compilePureAuxComp M w k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [compilePureAuxComp, compQWeight, compSQWeight]
      rw [compQWeight_compilePureAuxComp M w b]

private theorem compQWeight_compilePureAuxComp_fsMulti [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (idOf : Party → IdentityKey) (qep qR B0 : ℕ) (w : FSHdrTag → ℕ) :
    ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ t),
      compQWeight w (compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) c) =
        compQWeight w c := by
  intro Γ t c
  refine (compQWeight_compilePureAuxComp
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) w c).trans ?_
  have hS : ∀ s, compQWeight w ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0
      ($ᵗ (BitVec 256))).sampMacro s) = 0 := fun s => by cases s <;> rfl
  have hQ : ∀ g, compQWeight w ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0
      ($ᵗ (BitVec 256))).queryMacro g) = w g := fun g => by cases g <;> rfl
  have hEq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ' t'),
      compSQWeight (fun s => compQWeight w ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam
          qep qR B0 ($ᵗ (BitVec 256))).sampMacro s))
        (fun g => compQWeight w ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam
          qep qR B0 ($ᵗ (BitVec 256))).queryMacro g)) c' = compQWeight w c' := by
    intro Γ' t' c'
    induction c' with
    | ret _ => rfl
    | sample s _ => exact hS s
    | query g _ => exact hQ g
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [compSQWeight, compQWeight]; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
        dsimp only [compSQWeight, compQWeight]; exact ih
  exact hEq c

end SharpExtLift

/-! ## §3. Sharp `qFree` / `tightExprLen` / `liftExprLen` Caps for `hybOpMacroExt`, `swOpMacroExt`, Samplers -/

section SharpMacrosQf

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

private def hybOpQ :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → Bool
  | .inl () => false
  | .inr .enc => false
  | .inr .dec => false
  | .inr .saltOf => true
  | .inr .eqAD => false
  | .inr .eqM => true
  | .inr .eqC => true
  | .inr .eqSalt => true

private def hybOpT :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inr .saltOf => 20
  | .inr .eqM => 120
  | .inr .eqC => 500
  | .inr .eqSalt => 20
  | _ => 0

private def hybOpM :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 1400
  | .inr .enc => 4750
  | .inr .dec => 6450
  | .inr .saltOf => 20
  | .inr .eqAD => 1800
  | .inr .eqM => 120
  | .inr .eqC => 500
  | .inr .eqSalt => 20

private def hybOpVarS :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 5
  | .inr .enc => 40
  | .inr .dec => 90
  | .inr .saltOf => 0
  | .inr .eqAD => 30
  | .inr .eqM => 5
  | .inr .eqC => 10
  | .inr .eqSalt => 0

private def swOpQ :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → Bool
  | .inl .enc | .inl .dec | .inl .eqAD
  | .inr (.inl .enc) | .inr (.inl .dec) | .inr (.inl .eqAD)
  | .inr (.inr .hdrOf) => false
  | _ => true

private def swOpT :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inl .saltOf | .inr (.inl .saltOf) => 70
  | .inl .eqM | .inr (.inl .eqM) => 120
  | .inl .eqC | .inr (.inl .eqC) => 500
  | .inl .eqSalt | .inr (.inl .eqSalt) => 120
  | .inr (.inr .idsOf) => 800
  | .inr (.inr .eqHdr) => 1160
  | .inr (.inr .fitPlainOp) => 120
  | _ => 0

private def swOpM :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inl .enc => 3850
  | .inl .dec => 5350
  | .inl .saltOf => 70
  | .inl .eqAD => 2000
  | .inl .eqM => 120
  | .inl .eqC => 500
  | .inl .eqSalt => 120
  | .inr (.inl .enc) => 4750
  | .inr (.inl .dec) => 6450
  | .inr (.inl .saltOf) => 70
  | .inr (.inl .eqAD) => 2000
  | .inr (.inl .eqM) => 120
  | .inr (.inl .eqC) => 500
  | .inr (.inl .eqSalt) => 120
  | .inr (.inr .idsOf) => 800
  | .inr (.inr .hdrOf) => 1050
  | .inr (.inr .eqHdr) => 1160
  | .inr (.inr .fitPlainOp) => 120

private theorem qf_lPubOf {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hqc : exprQFree (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) cV = true) :
    exprQFree (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (lPubOfExpr ℓ Pt C encT cV) = true ∧
    tightExprLen (fsOpLenS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (lPubOfExpr ℓ Pt C encT cV) ≤ tightExprLen fsOpLenS cV + 1400 := by
  refine ⟨?_, ?_⟩
  · dsimp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, exprQFree, fsQOp]
    rw [hqc]; rfl
  · simp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, tightExprLen,
      fsOpLenS, pureOpLenTight, isCompMFTbl0Op, Bool.false_eq_true, ↓reduceIte]; omega

private theorem fsExt_tight_compLe_lift {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec
        (coinOnlyBaseIface ℓ Pt) (dynOpLen (fsOpLenS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
        (fun _ => 0) Empty.elim).CompLe
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec
        (coinOnlyBaseIface ℓ Pt)
        (TightAdviceAstBridge.liftOpCost (dynOpQTbl (fsTbl ℓ Pt pe C encT))
          (dynOpLen fsOpLenS) (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS))
        (fun _ => 0) Empty.elim) :=
  Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec_compLe_macroLenSpec (fun o => by
    rcases o with (p | (⟨⟩ | s)) | (isB | odd) <;>
      (dsimp only [TightAdviceAstBridge.liftOpCost, dynOpQTbl, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
        Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.symTbl,
        Option.map, Option.isSome, dynOpLen, fsOpLenS, dynOpQL, fsOpQLS]
       simp only [Bool.false_eq_true, ↓reduceDIte]; omega))

private theorem astExprM_liftStaticE_fsV
    ⦃Γ : List (Ty (atomicSig ℓ Pt))⦄ ⦃t : Ty (atomicSig ℓ Pt)⦄
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec
          (atomicSig ℓ Pt) (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt))
        (liftStaticE e) =
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec
          (atomicSig ℓ Pt) (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)) e := by
  rw [← TightAdviceAstBridge.exprVarCount_eq_ast, ← TightAdviceAstBridge.exprVarCount_eq_ast]
  exact exprVarCount_liftStaticE e

private theorem hybOpMacroExt_qf [DecidableEq Pt] {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ (o : Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp),
      (hybOpQ o = true → qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (hybOpMacroExt ℓ (Pt := Pt) C encT o) = true) ∧
      (hybOpQ o = true → tightExprLen (dynOpLen fsOpLenS) (hybOpMacroExt ℓ (Pt := Pt) C encT o) + 6 ≤ hybOpT o) ∧
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) (hybOpMacroExt ℓ (Pt := Pt) C encT o) ≤ hybOpM o ∧
      exprVarCount (hybOpMacroExt ℓ (Pt := Pt) C encT o) ≤ hybOpVarS o := by
  intro o
  have hTM := fsExt_tight_compLe_lift (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe
  have hV := astExprM_liftStaticE_fsV (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases o with ⟨⟩ | o
    · exact Bool.noConfusion
    · cases o <;> first | exact Bool.noConfusion | (intro _; rw [TightAdviceAstBridge.qFree_eq_ast]; auto_ast)
  · rcases o with ⟨⟩ | o
    · exact Bool.noConfusion
    · cases o <;> first
        | exact Bool.noConfusion
        | (intro _; dsimp only [hybOpT]
           rw [TightAdviceAstBridge.tightExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim]
           auto_ast)
  · rcases o with ⟨⟩ | o
    · dsimp only [hybOpM]
      rw [TightAdviceAstBridge.liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0) Empty.elim Empty.elim]
      auto_ast
    · cases o <;>
        (dsimp only [hybOpM]
         rw [TightAdviceAstBridge.liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0) Empty.elim Empty.elim]
         auto_ast)
  · rcases o with ⟨⟩ | o
    · dsimp only [hybOpVarS]
      rw [TightAdviceAstBridge.exprVarCount_eq_ast (coinOnlyBaseIface ℓ Pt)]
      auto_ast
    · cases o <;>
        (dsimp only [hybOpVarS]
         rw [TightAdviceAstBridge.exprVarCount_eq_ast (coinOnlyBaseIface ℓ Pt)]
         auto_ast)

private theorem swOpMacroExt_qf [DecidableEq Pt] {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ (o : Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
          Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)),
      (swOpQ o = true → qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (swOpMacroExt ℓ (Pt := Pt) C encT o) = true) ∧
      (swOpQ o = true → tightExprLen (dynOpLen fsOpLenS) (swOpMacroExt ℓ (Pt := Pt) C encT o) + 6 ≤ swOpT o) ∧
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) (swOpMacroExt ℓ (Pt := Pt) C encT o) ≤ swOpM o := by
  intro o
  have hTM := fsExt_tight_compLe_lift (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe
  refine ⟨?_, ?_, ?_⟩
  · rcases o with o | o | o <;> cases o <;>
      first | exact Bool.noConfusion | (intro _; rw [TightAdviceAstBridge.qFree_eq_ast]; auto_ast)
  · rcases o with o | o | o <;> cases o <;>
      first
      | exact Bool.noConfusion
      | (intro _; dsimp only [swOpT]
         rw [TightAdviceAstBridge.tightExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim]
         auto_ast)
  · rcases o with o | o | o <;> cases o <;>
      (dsimp only [swOpM]
       rw [TightAdviceAstBridge.liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0) Empty.elim Empty.elim]
       auto_ast)

private theorem qf_sampleIdeal {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T')
    (qL : (withOpQ I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none)).Tag → ℕ)
    (hqInl : ∀ g, qL (.inl g) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g)
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsL : ∀ {Γ} (b : AtomicBaseUnif),
      liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL
        (liftStaticC (sampU (Γ := Γ) b)) ≤ 220) :
    liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL
      (liftStaticC (sampleIdealComp ℓ Pt C encT sampU)) ≤ 4200 := by
  have hfn : (fun g => qL (.inl g)) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS := funext hqInl
  have hsu1 := hsL (Γ := [B 32, slotAdT]) .bv128
  dsimp only [sampleIdealComp, sampleU64Comp, liftStaticC, liftCompLen]
  rw [hfn]
  simp only [liftExprLen_fsExt_eq_qf, qFree_fsExt_eq, qfExprLen_liftStaticE_fs,
    exprQFree_liftStaticE_fs]
  dsimp only [saltOfSlotAdExpr, lHeaderExpr, pkLitExpr, signalEncodeSerOnlyExpr, idKeyLitExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.exprWkTop1,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
    Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk]
  simp only [qfExprLen, exprQFree, tightExprLen, TightAdviceFig8Core.exprQFree_renameM,
    qfExprLen_renameM, fsQOp, fsOpLenS, fsMOpL, sessSymTagLenSharp,
    pureOpLenTight, isCompMFTbl0Op, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, ↓reduceIte]
  omega

private theorem qf_sampleMsgKey {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T T')
    (qL : (withOpQ I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none)).Tag → ℕ)
    (hqInl : ∀ g, qL (.inl g) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (sampU : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Δ (.base b.sort))
    (hsL : ∀ {Δ} (b : AtomicBaseUnif),
      liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL
        (liftStaticC (sampU (Δ := Δ) b)) ≤ 220) :
    liftCompLen I E (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL
      (liftStaticC (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ))) ≤ 750 := by
  have hfn : (fun g => qL (.inl g)) = dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS := funext hqInl
  have h1 := hsL (Δ := Γ) .bv256
  have h2 := hsL (Δ := .base AtomicBaseUnif.bv256.sort :: Γ) .bv128
  have h3 := hsL (Δ := .base AtomicBaseUnif.bv128.sort :: .base AtomicBaseUnif.bv256.sort :: Γ) .bv256
  dsimp only [sampleMsgKeyComp, liftStaticC, liftCompLen]
  rw [hfn]
  simp only [liftExprLen_fsExt_eq_qf, qfExprLen_liftStaticE_fs, qfExprLen, exprQFree, tightExprLen,
    Bool.and_true, ↓reduceIte]; omega

end SharpMacrosQf

/-! ## §4. Sharp `qfCompLen` Bounds on `slotSalt{Enc,Dec}C` and `HybridCosted` Step Bodies -/

section SharpSourceBodies

variable {CK MK AD M C : Type}
  [DecidableEq AD] [DecidableEq M] [DecidableEq C]
  [SampleableType MK] [SampleableType CK]
  (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C)
  (G : ℕ → PRGScheme CK (CK × MK))

private abbrev HOps :=
  ReductionDsl.Ops.sum
    (prgOps (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)
      (Ty.prod Ty.nat (Ty.base CryptoGames.FSAEAD.Costed.FSort.ss))
      (Ty.prod (Ty.base CryptoGames.FSAEAD.Costed.FSort.ss)
        (Ty.base CryptoGames.FSAEAD.Costed.FSort.rs))
      (fun pw => PRGScheme.gen (G (Prod.fst pw)) (Prod.snd pw)) 1)
    (otccaOps (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)
      (Ty.base CryptoGames.FSAEAD.Costed.FSort.rs)
      (Ty.prod Ty.nat (Ty.base CryptoGames.FSAEAD.Costed.FSort.ad))
      (Ty.base CryptoGames.FSAEAD.Costed.FSort.ad)
      (Ty.base CryptoGames.FSAEAD.Costed.FSort.msg)
      (Ty.base CryptoGames.FSAEAD.Costed.FSort.ct) ae 1 Ty.unit (fun _ => ()))
private abbrev HT (CK MK AD M C : Type) :=
  Ty (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)

private def slotOtccaLenSharp : OTCCATag → ℕ
  | .enc => 14400
  | .dec => 12000

omit [SampleableType MK] [SampleableType CK] in
private theorem hybOpT_compLe_hybOpM
    {ι : Type} {T : OracleSpec ι} {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    (sL : I.smp.Samp → ℕ) (qL : I.Tag → ℕ) :
    (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec
        (O := HOps ae G) I hybOpT (fun s => sL s + 6) (fun g => qL g + 6)).CompLe
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec
        (O := HOps ae G) I (fun o => hybOpM o + 6) (fun s => sL s + 6) (fun g => qL g + 6)) :=
  Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec_compLe_macroLenSpec (fun o => by
    rcases o with ⟨⟩ | o
    · dsimp only [hybOpT, hybOpM]; omega
    · cases o <;> (dsimp only [hybOpT, hybOpM]; omega))

private theorem rHyb_genUpTo_qf
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL : I₀.Tag → ℕ} (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220)
    {Γ : List (HT CK MK AD M C)} (maxSkip jPos : ℕ) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos
    qfCompLen hybOpQ hybOpT hybOpM sL qL c ≤ 5650 ∧
    compQWeight (fun _ => 1) c = 0 ∧
    compSmallCtrlNodes c + compSQWeight (fun _ => 1) (fun _ => 1) c ≤ 30 ∧
    compLoopCtrlNodes c ≤ 2 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 60 := by
  have h1 := hs220 false; have h2 := hs220 true
  have hTM := hybOpT_compLe_hybOpM ae G sL qL
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) hybOpQ hybOpT hybOpM sL qL]; auto_ast
  · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]; auto_ast

omit [SampleableType MK] [SampleableType CK] in
private theorem rHyb_decIdx_qf
    {ι : Type} {T : OracleSpec ι} {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sSC : I.smp.Samp → ℕ} {qL qW qSC : I.Tag → ℕ} {Γ : List (HT CK MK AD M C)} (mSlot : ℕ)
    (specialDec : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps ae G) I Δ (.opt (.base .msg))))
    (hSpec : ∀ sDec, specialDec = some sDec →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        qfCompLen hybOpQ hybOpT hybOpM sL qL (sDec e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 150 ∧
        compQWeight qW (sDec e) ≤ 12000 ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSC qSC (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I) (Γ := Γ) ae G 1 1 mSlot specialDec
    qfCompLen hybOpQ hybOpT hybOpM sL qL c ≤ 8000 ∧
    compQWeight qW c ≤ 12000 ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 15 ∧
    compLoopCtrlNodes c = 0 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 160 := by
  have hTM := hybOpT_compLe_hybOpM ae G sL qL
  cases hsp : specialDec with
  | none =>
      refine ⟨?_, Nat.zero_le _, ?_, rfl, ?_⟩
      · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) hybOpQ hybOpT hybOpM sL qL]; auto_ast
      · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC]; auto_ast
      · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]; auto_ast
  | some sDec =>
      let dTy : HT CK MK AD M C :=
        .prod (.prod (.opt (.base .msg)) (.prod .nat (.prod (.base .ad) (.base .ct))))
          CryptoGames.FSAEAD.Thm5.Costed.hsTy
      obtain ⟨hls, hqs, hscs, hlcs, hvs⟩ := hSpec sDec hsp (Δ := dTy :: Γ)
        (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
          (.snd (.snd (.snd (.fst .v0)))))
      have hls : qfCompLen hybOpQ hybOpT hybOpM sL qL
          (sDec (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
            (.snd (.snd (.snd (.fst .v0)))))) ≤ 333 :=
        hls.trans (by dsimp only [Expr.v0, qfExprLen, exprQFree, tightExprLen]; simp only [Bool.and_true, ↓reduceIte]; omega)
      have hvs : compVarCount
          (sDec (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
            (.snd (.snd (.snd (.fst .v0)))))) +
          compOpW hybOpVarS
          (sDec (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
            (.snd (.snd (.snd (.fst .v0)))))) ≤ 8 :=
        hvs.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
      rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) hybOpQ hybOpT hybOpM sL qL] at hls
      rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) qW] at hqs
      rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
        TightAdviceAstBridge.astCompM_addSpec] at hscs
      rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)] at hlcs
      rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
        TightAdviceAstBridge.astCompM_addSpec] at hvs
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) hybOpQ hybOpT hybOpM sL qL]; auto_ast
      · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) qW]; auto_ast
      · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
      · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
      · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast

omit [SampleableType MK] [SampleableType CK] in
private theorem rHyb_encIdx_qf
    {ι : Type} {T : OracleSpec ι} {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sSC : I.smp.Samp → ℕ} {qL qW qSC : I.Tag → ℕ} {Γ : List (HT CK MK AD M C)} (mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) I Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
      qfCompLen hybOpQ hybOpT hybOpM sL qL (sampleIdeal e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 4250 ∧
      compQWeight qW (sampleIdeal e) = 0 ∧
      compSmallCtrlNodes (sampleIdeal e) + compSQWeight sSC qSC (sampleIdeal e) ≤ 11 ∧
      compLoopCtrlNodes (sampleIdeal e) = 0 ∧
      compVarCount (sampleIdeal e) + compOpW hybOpVarS (sampleIdeal e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20)
    (specialEnc : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
        Comp (HOps ae G) I Δ (.base .ct)))
    (hSpec : ∀ sEnc, specialEnc = some sEnc →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        qfCompLen hybOpQ hybOpT hybOpM sL qL (sEnc e) ≤ 2 * qfExprLen hybOpQ hybOpT hybOpM e + 4550 ∧
        compQWeight qW (sEnc e) ≤ 14400 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight sSC qSC (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Γ) ae G 1 1 mSlot sampleIdeal specialEnc
    qfCompLen hybOpQ hybOpT hybOpM sL qL c ≤ 19500 ∧
    compQWeight qW c ≤ 14400 ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 45 ∧
    compLoopCtrlNodes c = 0 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 180 := by
  have hTM := hybOpT_compLe_hybOpM ae G sL qL
  let eTy : HT CK MK AD M C := .prod (.prod .nat (.prod (.base .ad) (.base .msg))) CryptoGames.FSAEAD.Thm5.Costed.hsTy
  obtain ⟨hli1, hqi1, hsci1, hlci1, hvi1⟩ := hId (Δ := eTy :: Γ)
    (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
  have hli1 : qfCompLen hybOpQ hybOpT hybOpM sL qL
      (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) ≤ 4330 :=
    hli1.trans (by dsimp only [Expr.v0, qfExprLen, exprQFree, tightExprLen]; simp only [Bool.and_true, ↓reduceIte]; omega)
  have hvi1 : compVarCount (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) +
      compOpW hybOpVarS (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) ≤ 22 :=
    hvi1.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
  rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) hybOpQ hybOpT hybOpM sL qL] at hli1
  rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) qW] at hqi1
  rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
    TightAdviceAstBridge.astCompM_addSpec] at hsci1
  rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)] at hlci1
  rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
    TightAdviceAstBridge.astCompM_addSpec] at hvi1
  cases hsp : specialEnc with
  | none =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) hybOpQ hybOpT hybOpM sL qL]; auto_ast
      · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) qW]; auto_ast
      · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
      · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
      · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  | some sEnc =>
      obtain ⟨hls, hqs, hscs, hlcs, hvs⟩ := hSpec sEnc hsp (Δ := eTy :: Γ)
        (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))
      have hls : qfCompLen hybOpQ hybOpT hybOpM sL qL
          (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) ≤ 4820 :=
        hls.trans (by dsimp only [Expr.v0, qfExprLen, exprQFree, tightExprLen]; simp only [Bool.and_true, ↓reduceIte]; omega)
      have hvs : compVarCount
          (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) +
          compOpW hybOpVarS
          (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) ≤ 36 :=
        hvs.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
      rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) hybOpQ hybOpT hybOpM sL qL] at hls
      rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) qW] at hqs
      rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
        TightAdviceAstBridge.astCompM_addSpec] at hscs
      rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)] at hlcs
      rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
        TightAdviceAstBridge.astCompM_addSpec] at hvs
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) hybOpQ hybOpT hybOpM sL qL]; auto_ast
      · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) qW]; auto_ast
      · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
      · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
      · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast

private theorem hyb_genUpTo_qf_ast
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2) (maxSkip jPos : ℕ) :
    let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompQF (fun o => !hybOpQ o)
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec (O := HOps ae G) I' hybOpT (fun s => sL s + 6) (fun g => qL g + 6))
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec (O := HOps ae G) I' (fun o => hybOpM o + 6) (fun s => sL s + 6) (fun g => qL g + 6))
        (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) ≤ 5650) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.qWeightSpec (O := HOps ae G) I' qW)
        (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) = 0) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.smallCtrlSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I' sSC qSC))
        (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) ≤ 30) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.loopCtrlSpec _ (HOps ae G) I')
        (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) ≤ 2) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I' hybOpVarS))
        (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) ≤ 60) := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have h1 := hsSC1 false; have h2 := hsSC1 true
  refine ⟨fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_⟩
  · rw [← TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]
    exact (rHyb_genUpTo_qf ae G (sL := sL) (qL := qL) hs220 (Γ := Δ) maxSkip jPos).1
  · rw [← TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW]; rfl
  · rw [← TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [← TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]
    exact (rHyb_genUpTo_qf ae G (sL := sL) (qL := qL) hs220 (Γ := Δ) maxSkip jPos).2.2.2.1
  · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]
    exact (rHyb_genUpTo_qf ae G (sL := sL) (qL := qL) hs220 (Γ := Δ) maxSkip jPos).2.2.2.2

private theorem rHyb_receive_qf
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2)
    {Γ : List (HT CK MK AD M C)} (maxSkip jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : ∀ sDec, specialDec = some sDec →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        qfCompLen hybOpQ hybOpT hybOpM sL qL (sDec e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 150 ∧
        compQWeight (I := I₀.withSamp _) qW (sDec e) ≤ 12000 ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSC qSC (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot la specialDec
    qfCompLen hybOpQ hybOpT hybOpM sL qL c ≤ 24800 ∧
    compQWeight (I := I₀.withSamp _) qW c ≤ 24000 ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 90 ∧
    compLoopCtrlNodes c ≤ 4 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 500 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  obtain ⟨hlg, hqg, hscg, hlcg, hvg⟩ := hyb_genUpTo_qf_ast ae G (I₀ := I₀)
    (sL := sL) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) hs220 hsSC1 maxSkip jPos
  have hD : ∀ {Δ : List (HT CK MK AD M C)}, _ := fun {Δ} =>
    rHyb_decIdx_qf ae G (I := I') (sL := sL) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC)
      (Γ := Δ) mSlot specialDec hSpecD
  have hld : ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompQF (fun o => !hybOpQ o)
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec (O := HOps ae G) I' hybOpT (fun s => sL s + 6) (fun g => qL g + 6))
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec (O := HOps ae G) I' (fun o => hybOpM o + 6) (fun s => sL s + 6) (fun g => qL g + 6))
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I') (Γ := Δ) ae G 1 1 mSlot specialDec) ≤ 8000 := fun ⦃Δ⦄ => by
    rw [← TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; exact (hD (Δ := Δ)).1
  have hqd : ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.qWeightSpec (O := HOps ae G) I' qW)
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I') (Γ := Δ) ae G 1 1 mSlot specialDec) ≤ 12000 := fun ⦃Δ⦄ => by
    rw [← TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW]; exact (hD (Δ := Δ)).2.1
  have hscd : ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.smallCtrlSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I' sSC qSC))
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I') (Γ := Δ) ae G 1 1 mSlot specialDec) ≤ 15 := fun ⦃Δ⦄ => by
    rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC]; exact (hD (Δ := Δ)).2.2.1
  have hlcd : ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.loopCtrlSpec _ (HOps ae G) I')
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I') (Γ := Δ) ae G 1 1 mSlot specialDec) = 0 := fun ⦃Δ⦄ => by
    rw [← TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; exact (hD (Δ := Δ)).2.2.2.1
  have hvd : ∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I' hybOpVarS))
        (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I') (Γ := Δ) ae G 1 1 mSlot specialDec) ≤ 160 := fun ⦃Δ⦄ => by
    rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]; exact (hD (Δ := Δ)).2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases la <;> (rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; auto_ast)
  · cases la <;> (rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW]; auto_ast)
  · cases la <;> (rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast)
  · cases la <;> (rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast)
  · cases la <;> (rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast)

omit [SampleableType MK] [SampleableType CK] in
private theorem hyb_encIdx_qf_ast
    {ι : Type} {T : OracleSpec ι} {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sSC : I.smp.Samp → ℕ} {qL qW qSC : I.Tag → ℕ} (mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) I Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
      qfCompLen hybOpQ hybOpT hybOpM sL qL (sampleIdeal e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 4250 ∧
      compQWeight qW (sampleIdeal e) = 0 ∧
      compSmallCtrlNodes (sampleIdeal e) + compSQWeight sSC qSC (sampleIdeal e) ≤ 11 ∧
      compLoopCtrlNodes (sampleIdeal e) = 0 ∧
      compVarCount (sampleIdeal e) + compOpW hybOpVarS (sampleIdeal e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20)
    (specialEnc : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
        Comp (HOps ae G) I Δ (.base .ct)))
    (hSpecE : ∀ sEnc, specialEnc = some sEnc →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        qfCompLen hybOpQ hybOpT hybOpM sL qL (sEnc e) ≤ 2 * qfExprLen hybOpQ hybOpT hybOpM e + 4550 ∧
        compQWeight qW (sEnc e) ≤ 14400 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight sSC qSC (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30) :
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompQF (fun o => !hybOpQ o)
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec (O := HOps ae G) I hybOpT (fun s => sL s + 6) (fun g => qL g + 6))
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec (O := HOps ae G) I (fun o => hybOpM o + 6) (fun s => sL s + 6) (fun g => qL g + 6))
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) ≤ 19500) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.qWeightSpec (O := HOps ae G) I qW)
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) ≤ 14400) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.smallCtrlSpec _ (HOps ae G) I)
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I sSC qSC))
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) ≤ 45) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.loopCtrlSpec _ (HOps ae G) I)
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) = 0) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec _ (HOps ae G) I)
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I hybOpVarS))
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) ≤ 180) := by
  have hE : ∀ {Δ : List (HT CK MK AD M C)}, _ := fun {Δ} =>
    rHyb_encIdx_qf ae G (I := I) (sL := sL) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC)
      (Γ := Δ) mSlot sampleIdeal hId specialEnc hSpecE
  refine ⟨fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_⟩
  · rw [← TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I) hybOpQ hybOpT hybOpM sL qL]; exact (hE (Δ := Δ)).1
  · rw [← TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I) qW]; exact (hE (Δ := Δ)).2.1
  · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I) sSC qSC]; exact (hE (Δ := Δ)).2.2.1
  · rw [← TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; exact (hE (Δ := Δ)).2.2.2.1
  · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]; exact (hE (Δ := Δ)).2.2.2.2

private theorem rHyb_transmit_qf
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2)
    {Γ : List (HT CK MK AD M C)} (maxSkip jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
      qfCompLen hybOpQ hybOpT hybOpM sL qL (sampleIdeal e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 4250 ∧
      compQWeight (I := I₀.withSamp _) qW (sampleIdeal e) = 0 ∧
      compSmallCtrlNodes (sampleIdeal e) + compSQWeight sSC qSC (sampleIdeal e) ≤ 11 ∧
      compLoopCtrlNodes (sampleIdeal e) = 0 ∧
      compVarCount (sampleIdeal e) + compOpW hybOpVarS (sampleIdeal e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20)
    (specialEnc : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct)))
    (hSpecE : ∀ sEnc, specialEnc = some sEnc →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        qfCompLen hybOpQ hybOpT hybOpM sL qL (sEnc e) ≤ 2 * qfExprLen hybOpQ hybOpT hybOpM e + 4550 ∧
        compQWeight (I := I₀.withSamp _) qW (sEnc e) ≤ 14400 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight sSC qSC (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.transmitBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc
    qfCompLen hybOpQ hybOpT hybOpM sL qL c ≤ 27000 ∧
    compQWeight (I := I₀.withSamp _) qW c ≤ 14400 ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 85 ∧
    compLoopCtrlNodes c ≤ 2 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 320 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  obtain ⟨hlg, hqg, hscg, hlcg, hvg⟩ := hyb_genUpTo_qf_ast ae G (I₀ := I₀)
    (sL := sL) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) hs220 hsSC1 maxSkip jPos
  obtain ⟨hle, hqe, hsce, hlce, hve⟩ := hyb_encIdx_qf_ast ae G (I := I')
    (sL := sL) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) mSlot sampleIdeal hId specialEnc hSpecE
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; auto_ast
  · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW]; auto_ast
  · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast

private theorem rHyb_challenge_qf
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2)
    {Γ : List (HT CK MK AD M C)} (maxSkip jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
      qfCompLen hybOpQ hybOpT hybOpM sL qL (sampleIdeal e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 4250 ∧
      compQWeight (I := I₀.withSamp _) qW (sampleIdeal e) = 0 ∧
      compSmallCtrlNodes (sampleIdeal e) + compSQWeight sSC qSC (sampleIdeal e) ≤ 11 ∧
      compLoopCtrlNodes (sampleIdeal e) = 0 ∧
      compVarCount (sampleIdeal e) + compOpW hybOpVarS (sampleIdeal e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20)
    (specialEnc : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct)))
    (hSpecE : ∀ sEnc, specialEnc = some sEnc →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        qfCompLen hybOpQ hybOpT hybOpM sL qL (sEnc e) ≤ 2 * qfExprLen hybOpQ hybOpT hybOpM e + 4550 ∧
        compQWeight (I := I₀.withSamp _) qW (sEnc e) ≤ 14400 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight sSC qSC (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.challengeBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc
    qfCompLen hybOpQ hybOpT hybOpM sL qL c ≤ 27500 ∧
    compQWeight (I := I₀.withSamp _) qW c ≤ 14400 ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 90 ∧
    compLoopCtrlNodes c ≤ 2 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 320 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  obtain ⟨hlg, hqg, hscg, hlcg, hvg⟩ := hyb_genUpTo_qf_ast ae G (I₀ := I₀)
    (sL := sL) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) hs220 hsSC1 maxSkip jPos
  obtain ⟨hle, hqe, hsce, hlce, hve⟩ := hyb_encIdx_qf_ast ae G (I := I')
    (sL := sL) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) mSlot sampleIdeal hId specialEnc hSpecE
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; auto_ast
  · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW]; auto_ast
  · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast

private theorem rHyb_corruptSender_qf
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL : I₀.Tag → ℕ} (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220)
    {Γ : List (HT CK MK AD M C)} (qR : ℕ) (la : Bool) :
    qfCompLen hybOpQ hybOpT hybOpM sL qL
      (CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (I₀ := I₀) (Γ := Γ) ae G 1 1 qR la) ≤ 6500 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have h1 := hs220 false; have h2 := hs220 true
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  cases la <;> (rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; auto_ast)

private theorem hyb_receive_qf_ast
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2)
    (maxSkip jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : ∀ sDec, specialDec = some sDec →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        qfCompLen hybOpQ hybOpT hybOpM sL qL (sDec e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 150 ∧
        compQWeight (I := I₀.withSamp _) qW (sDec e) ≤ 12000 ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSC qSC (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5) :
    let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompQF (fun o => !hybOpQ o)
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec (O := HOps ae G) I' hybOpT (fun s => sL s + 6) (fun g => qL g + 6))
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec (O := HOps ae G) I' (fun o => hybOpM o + 6) (fun s => sL s + 6) (fun g => qL g + 6))
        (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) ≤ 24800) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.qWeightSpec (O := HOps ae G) I' qW)
        (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) ≤ 24000) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.smallCtrlSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I' sSC qSC))
        (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) ≤ 90) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.loopCtrlSpec _ (HOps ae G) I')
        (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) ≤ 4) ∧
    (∀ ⦃Δ : List (HT CK MK AD M C)⦄,
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (TightAdviceAstBridge.addSpec
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec _ (HOps ae G) I')
          (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I' hybOpVarS))
        (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) ≤ 500) := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hR : ∀ {Δ : List (HT CK MK AD M C)}, _ := fun {Δ} =>
    rHyb_receive_qf ae G (I₀ := I₀) (sL := sL) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC)
      hs220 hsSC1 (Γ := Δ) maxSkip jPos mSlot la specialDec hSpecD
  refine ⟨fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_⟩
  · rw [← TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; exact (hR (Δ := Δ)).1
  · rw [← TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW]; exact (hR (Δ := Δ)).2.1
  · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC]; exact (hR (Δ := Δ)).2.2.1
  · rw [← TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; exact (hR (Δ := Δ)).2.2.2.1
  · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS]; exact (hR (Δ := Δ)).2.2.2.2

private theorem rHyb_deliver_qf
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2)
    {Γ : List (HT CK MK AD M C)} (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : ∀ sDec, specialDec = some sDec →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        qfCompLen hybOpQ hybOpT hybOpM sL qL (sDec e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 150 ∧
        compQWeight (I := I₀.withSamp _) qW (sDec e) ≤ 12000 ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSC qSC (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la specialDec
    qfCompLen hybOpQ hybOpT hybOpM sL qL c ≤ 34300 ∧
    compQWeight (I := I₀.withSamp _) qW c ≤ 24000 ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 105 ∧
    compLoopCtrlNodes c ≤ 4 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 660 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  obtain ⟨hlr, hqr, hscr, hlcr, hvr⟩ := hyb_receive_qf_ast ae G (I₀ := I₀)
    (sL := sL) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) hs220 hsSC1 maxSkip jPos mSlot la specialDec hSpecD
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; auto_ast
  · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW]; auto_ast
  · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast

private theorem rHyb_inject_qf
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsSC1 : ∀ b, sSC (.inr (.base b)) ≤ 2)
    {Γ : List (HT CK MK AD M C)} (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ},
      Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
        Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : ∀ sDec, specialDec = some sDec →
      ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        qfCompLen hybOpQ hybOpT hybOpM sL qL (sDec e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 150 ∧
        compQWeight (I := I₀.withSamp _) qW (sDec e) ≤ 12000 ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSC qSC (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5) :
    let c := CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la specialDec
    qfCompLen hybOpQ hybOpT hybOpM sL qL c ≤ 32800 ∧
    compQWeight (I := I₀.withSamp _) qW c ≤ 24000 ∧
    compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ 105 ∧
    compLoopCtrlNodes c ≤ 4 ∧
    compVarCount c + compOpW hybOpVarS c ≤ 650 := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  obtain ⟨hlr, hqr, hscr, hlcr, hvr⟩ := hyb_receive_qf_ast ae G (I₀ := I₀)
    (sL := sL) (sSC := sSC) (qL := qL) (qW := qW) (qSC := qSC) hs220 hsSC1 maxSkip jPos mSlot la specialDec hSpecD
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; auto_ast
  · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) (I := I') qW]; auto_ast
  · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast
  · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)]; auto_ast
  · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G),
      TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS,
      TightAdviceAstBridge.astCompM_addSpec]; auto_ast

private theorem compSQWeight_transmitBody_le
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sW : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    (hs0 : ∀ b, sW (.inr (.base b)) = 0)
    {Γ : List (HT CK MK AD M C)} (maxSkip jPos mSlot : ℕ)
    (sIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (sEnc : ∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
      compSQWeight sW (fun _ => 0) (sIdeal e) = 1)
    (hEnc : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
      compSQWeight sW (fun _ => 0) (sEnc e) = 1) :
    compSQWeight sW (fun _ => 0)
      (CryptoGames.FSAEAD.Thm5.Costed.transmitBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sIdeal (some sEnc)) ≤ 3 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.transmitBody,
    CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.genUpToBody,
    CryptoGames.FSAEAD.Thm5.Costed.genStepKcBody, CryptoGames.FSAEAD.Thm5.Costed.encIdxBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compSQWeight]
  simp only [hs0, hId, hEnc]; omega

private theorem compSQWeight_challengeBody_le
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sW : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    (hs0 : ∀ b, sW (.inr (.base b)) = 0)
    {Γ : List (HT CK MK AD M C)} (maxSkip jPos mSlot : ℕ)
    (sIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (sEnc : ∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
      compSQWeight sW (fun _ => 0) (sIdeal e) = 1)
    (hEnc : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
      compSQWeight sW (fun _ => 0) (sEnc e) = 1) :
    compSQWeight sW (fun _ => 0)
      (CryptoGames.FSAEAD.Thm5.Costed.challengeBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sIdeal (some sEnc)) ≤ 3 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.challengeBody,
    CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.genUpToBody,
    CryptoGames.FSAEAD.Thm5.Costed.genStepKcBody, CryptoGames.FSAEAD.Thm5.Costed.encIdxBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compSQWeight]
  simp only [hs0, hId, hEnc]; omega

private theorem compSQWeight_deliverBody_zero
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sW : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    (hs0 : ∀ b, sW (.inr (.base b)) = 0)
    {Γ : List (HT CK MK AD M C)} (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (sDec : ∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg)))
    (hDec : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
      compSQWeight sW (fun _ => 0) (sDec e) = 0) :
    compSQWeight sW (fun _ => 0)
      (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la (some sDec)) = 0 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.deliverBody,
    CryptoGames.FSAEAD.Thm5.Costed.receiveBody,
    CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody,
    CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.genUpToBody,
    CryptoGames.FSAEAD.Thm5.Costed.genStepKcBody, CryptoGames.FSAEAD.Thm5.Costed.decIdxBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compSQWeight]
  simp only [hs0, hDec, Nat.add_zero]

private theorem compSQWeight_injectBody_zero
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sW : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    (hs0 : ∀ b, sW (.inr (.base b)) = 0)
    {Γ : List (HT CK MK AD M C)} (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (sDec : ∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg)))
    (hDec : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
      compSQWeight sW (fun _ => 0) (sDec e) = 0) :
    compSQWeight sW (fun _ => 0)
      (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la (some sDec)) = 0 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.injectBody,
    CryptoGames.FSAEAD.Thm5.Costed.receiveBody,
    CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody,
    CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.genUpToBody,
    CryptoGames.FSAEAD.Thm5.Costed.genStepKcBody, CryptoGames.FSAEAD.Thm5.Costed.decIdxBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compSQWeight]
  simp only [hs0, hDec, Nat.add_zero]

end SharpSourceBodies

section SharpSlotSaltBodies

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)

private def slotSwSampLSharp :
    (CryptoGames.AEAD.Costed.slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 4200
  | .inr (.base false) => 750
  | .inr _ => 220

private theorem swOpT_compLe_swOpM :
    (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec
        (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
        (CryptoGames.AEAD.Costed.slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1)
        swOpT (fun s => slotSwSampLSharp (Pt := Pt) C encT s + 6) (fun _ => 110 + 6)).CompLe
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec
        (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1)
        (CryptoGames.AEAD.Costed.slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1)
        (fun o => swOpM o + 6) (fun s => slotSwSampLSharp (Pt := Pt) C encT s + 6) (fun _ => 110 + 6)) :=
  Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec_compLe_macroLenSpec (fun o => by
    rcases o with o | o | o <;> cases o <;> (dsimp only [swOpT, swOpM]; omega))

private theorem slotSaltEncC_qf (qSim : ℕ) :
    qfCompLen swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
        (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim) ≤ 13900 := by
  have hTM := swOpT_compLe_swOpM (ℓ := ℓ) (Pt := Pt) C encT
  rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) swOpQ swOpT swOpM (slotSwSampLSharp C encT) _]; auto_ast

private theorem slotSaltDecC_qf (nf : Bool) (qSim : ℕ) :
    qfCompLen swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110)
      (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
        (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim) ≤ 11500 := by
  have hTM := swOpT_compLe_swOpM (ℓ := ℓ) (Pt := Pt) C encT
  cases nf <;> (rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) swOpQ swOpT swOpM (slotSwSampLSharp C encT) _]; auto_ast)

end SharpSlotSaltBodies

/-! ## §5. Sharp `routerQLenCapSharp` & `routerQueryMacroExt_liftLen_sharp` -/

section SharpRouterMacro

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {lam : Pt}

/-- Sharp `qFree`-aware per-tag lifted-length cap for `routerQueryMacroExt`
(at `sL = 200`, `chalLen = 1100`). -/
@[expose] def routerQLenCapSharp : FSHdrTag → ℕ
  | .tr => 92000
  | .ch => 94000
  | .cs => 17000
  | .cr => 5000
  | .dl => 125000
  | .ij => 122000

theorem routerQLenCap_le_two_sharp (g : FSHdrTag) :
    routerQLenCap g ≤ 2 * routerQLenCapSharp g := by
  cases g <;> decide

private def slotPhantomTEmbed :
    TEmbed (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)) where
  emb
    | .inl t => .inl t
    | .inr _ => .inl 0
  cast
    | .inl _, a => a
    | .inr (Sum.inl _), _ => none
    | .inr (Sum.inr _), _ => none

private def multiFsPhantomTEmbed :
    TEmbed (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ))
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)) where
  emb
    | .inl t => .inl t
    | .inr ⟨_, q⟩ => .inr (.inr q)
  cast
    | .inl _, a => a
    | .inr ⟨_, _⟩, a => a

set_option maxHeartbeats 600000 in
private theorem slotOtccaImplExt_liftLen_sharp (stage : Bool) (qSim : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    ∀ (g : OTCCATag),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
        (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g) ≤ slotOtccaLenSharp g := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  let Eslot := slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
  let qLS := noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot
  have hSmp : ∀ s,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLS
        ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ slotSwSampLSharp C encT s := by
    intro s
    rcases s with ⟨⟩ | s
    · exact qf_sampleIdeal pe (slotOtccaTargetIface ℓ Pt) Eslot qLS (fun _ => rfl)
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit)
        (fun b => by
          cases b <;>
            (dsimp only [liftStaticC, liftStaticE, liftCompLen, Option.isSome]
             simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega))
    · cases s with
      | bool | index _ =>
          dsimp only [slotSwMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.slotSwMacroBundle,
            slotSwSampLSharp, liftStaticC, liftStaticE, liftCompLen, Option.isSome]
          simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega
      | base b =>
          cases b
          · exact qf_sampleMsgKey pe (slotOtccaTargetIface ℓ Pt) Eslot qLS (fun _ => rfl)
              (fun b' => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b') .unit)
              (fun b' => by
                cases b' <;>
                  (dsimp only [liftStaticC, liftStaticE, liftCompLen, Option.isSome]
                   simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega))
          · dsimp only [slotSwMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.slotSwMacroBundle,
              slotSwSampLSharp, liftStaticC, liftStaticE, liftCompLen, Option.isSome]
            simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega
  have hQry : ∀ g,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLS
        ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) ≤ 110 := by
    intro g; cases g <;>
      (dsimp only [slotSwMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.slotSwMacroBundle,
        liftStaticC, liftStaticE, liftCompLen, qLS, noQuerySlotQL, liftExprLen, qFree, tightExprLen]
       simp only [↓reduceIte]; omega)
  intro g
  cases g with
  | enc =>
      have hEL := slotSaltEncC_qf (ℓ := ℓ) (Pt := Pt) C encT qSim
      have hL1 := (liftCompLen_liftNoQuerySlotCompExt_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) Eslot 200 chalLen _).trans
        ((liftCompLen_compilePureComp_le_qf (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) Eslot
          (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLS
          swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110)
          (fun o hq => (swOpMacroExt_qf pe o).1 hq)
          (fun o hq => (swOpMacroExt_qf pe o).2.1 hq)
          (fun o => (swOpMacroExt_qf pe o).2.2) hSmp hQry _).trans hEL)
      let encStep := liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
          (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
            (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim))
      have hL1' := (le_of_eq (liftCompLen_renameM (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.renId2
          (Γ := [(saltSlotStAtomTy ℓ Pt).tbl])) encStep)).trans hL1
      dsimp only [slotOtccaImplExt, slotOtccaLenSharp, liftCompLen]
      refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hL1' _) _) _) _).trans ?_
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
  | dec =>
      have hDL := slotSaltDecC_qf (ℓ := ℓ) (Pt := Pt) C encT stage qSim
      have hL1 := (liftCompLen_liftNoQuerySlotCompExt_le (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) Eslot 200 chalLen _).trans
        ((liftCompLen_compilePureComp_le_qf (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) Eslot
          (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLS
          swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110)
          (fun o hq => (swOpMacroExt_qf pe o).1 hq)
          (fun o hq => (swOpMacroExt_qf pe o).2.1 hq)
          (fun o => (swOpMacroExt_qf pe o).2.2) hSmp hQry _).trans hDL)
      let decStep := liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none
        (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
          (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
            (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 stage false qSim))
      have hL1' := (le_of_eq (liftCompLen_renameM (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.renId2
          (Γ := [(saltSlotStAtomTy ℓ Pt).tbl])) decStep)).trans hL1
      dsimp only [slotOtccaImplExt, slotOtccaLenSharp, liftCompLen]
      refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hL1' _) _) _) _).trans ?_
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega

private theorem qfExprLen_of_qFree_eq {S : Sig} {O : Ops S} (qOp : O.Op → Bool)
    (tOpL mOpL : O.Op → ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (hq : exprQFree qOp e = true) :
    qfExprLen qOp tOpL mOpL e = tightExprLen tOpL e := by
  cases e <;> (unfold qfExprLen; simp only [hq, ↓reduceIte])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem routerQueryMacroExt_liftLen_sharp (stage la : Bool) (j qR : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (hCh : ∀ g, chalLen g ≤ 1100) :
    ∀ (g : FSHdrTag),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤
        routerQLenCapSharp g := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  let N := authHopCutoff maxForwardJumps qR la
  let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0
  let mSlotR := if stage then N else 0
  let Iprg := (CryptoGames.PRG.Costed.prgIface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)).withSamp
      (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  let Imul := CryptoGames.OTCCA.Costed.otccaIface
      (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  let sLP : (Iprg.withSamp
      (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl (.inl e) => nomatch e
    | .inl (.inr ()) => 4200
    | .inr _ => 220
  let sLM : (Imul.withSamp
      (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 4200
    | .inr _ => 220
  let sSCM : (Imul.withSamp
      (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 10
    | .inr _ => 2
  let qLCoin : (withOpQ (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none)).Tag → ℕ :=
    fun g => match g with
      | .inl g₁ => dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g₁
      | .inr (.inl s) => nomatch s.2
      | .inr (.inr g₀) => nomatch g₀
  have hPrgSmp : ∀ s,
      liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLCoin
        ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ sLP s := by
    intro s
    rcases s with (e | u) | s
    · exact nomatch e
    · cases u
      exact qf_sampleIdeal pe (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
        qLCoin (fun _ => rfl) (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (.base b) .unit)
        (fun b => by
          cases b <;>
            (dsimp only [liftStaticC, liftStaticE, liftCompLen, Option.isSome]
             simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega))
    · cases s with
      | bool | index _ =>
          dsimp only [prgZeroMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.prgZeroMacroBundle,
            sLP, liftStaticC, liftStaticE, liftCompLen, Option.isSome]
          simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega
      | base b =>
          cases b <;>
            (dsimp only [prgZeroMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.prgZeroMacroBundle,
              sLP, liftStaticC, liftStaticE, liftCompLen, Option.isSome]
             simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega)
  let Eslot := slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
  let qL100 : (withOpQ (slotOtccaTargetIface ℓ Pt) Eslot (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none)).Tag → ℕ :=
    fun g => match g with
      | .inl g₁ => dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g₁
      | .inr (.inl s) => nomatch s.2
      | .inr (.inr _) => 100
  let sLCM : (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
      CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 1
    | .inr _ => 0
  have hMultiSmp : ∀ s,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL100
        ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ sLM s ∧
      compQWeight slotOtccaLenSharp ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = 0 ∧
      compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) + 1 ≤ sSCM s ∧
      compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = sLCM s ∧
      compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ 2 * sSCM s := by
    intro s
    rcases s with u | s
    · cases u
      refine ⟨qf_sampleIdeal pe (slotOtccaTargetIface ℓ Pt) Eslot qL100 (fun _ => rfl)
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit)
        (fun b => by
          cases b <;>
            (dsimp only [liftStaticC, liftStaticE, liftCompLen, Option.isSome]
             simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega)),
        rfl,
        by dsimp only [multiMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.multiMacroBundle,
            sampleIdealComp, sampleU64Comp, liftStaticC, compSmallCtrlNodes, sSCM]; omega,
        rfl,
        by change compVarCount (liftStaticC (sampleIdealComp ℓ Pt C encT
            (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit))) ≤ 2 * 10
           rw [compVarCount_liftStaticC]
           dsimp only [sampleIdealComp, sampleU64Comp, saltOfSlotAdExpr, lHeaderExpr, pkLitExpr,
             signalEncodeSerOnlyExpr, idKeyLitExpr,
             Computational.Proofs.ReductionDsl.FsAtomicOps.exprWkTop1,
             Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
             Computational.Proofs.ReductionDsl.FsAtomicOps.opSym,
             Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk]
           simp only [compVarCount, exprVarCount, exprVarCount_renameM]; omega⟩
    · cases s with
      | bool | index _ =>
          refine ⟨by dsimp only [multiMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.multiMacroBundle,
              sLM, liftStaticC, liftStaticE, liftCompLen, Option.isSome]
                     simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega,
            rfl,
            by dsimp only [multiMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.multiMacroBundle,
              liftStaticC, compSmallCtrlNodes, sSCM]; omega,
            rfl,
            by dsimp only [multiMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.multiMacroBundle,
              liftStaticC, liftStaticE, compVarCount, exprVarCount, sSCM]; omega⟩
      | base b =>
          cases b <;>
            refine ⟨by dsimp only [multiMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.multiMacroBundle,
                sLM, liftStaticC, liftStaticE, liftCompLen, Option.isSome]
                       simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega,
              rfl,
              by dsimp only [multiMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.multiMacroBundle,
                liftStaticC, compSmallCtrlNodes, sSCM]; omega,
              rfl,
              by dsimp only [multiMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.multiMacroBundle,
                liftStaticC, liftStaticE, compVarCount, exprVarCount, sSCM]; omega⟩
  let qWSlot : Imul.Tag → ℕ := fun g => match g with
    | .enc => slotOtccaLenSharp .enc
    | .dec => slotOtccaLenSharp .dec
  have hMultiQry : ∀ g,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL100
        ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) ≤ 110 ∧
      compQWeight slotOtccaLenSharp ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = qWSlot g ∧
      compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) + 1 = 2 ∧
      compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = 0 ∧
      compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = 1 := by
    intro g; cases g <;>
      refine ⟨by dsimp only [multiMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.multiMacroBundle,
          liftStaticC, liftStaticE, liftCompLen, qL100, liftExprLen, qFree, tightExprLen]
                 simp only [↓reduceIte]; omega,
        rfl,
        by dsimp only [multiMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.multiMacroBundle,
          liftStaticC, compSmallCtrlNodes],
        rfl,
        by dsimp only [multiMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.multiMacroBundle,
          liftStaticC, liftStaticE, compVarCount, exprVarCount]⟩
  have hSlotLift : ∀ {qTy rTy : HT (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) CryptoVerification.LibsignalSession.LCt}
      {L0 QL0 SC0 LC0 V0 : ℕ}
      (src : Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        [qTy, CryptoGames.FSAEAD.Thm5.Costed.stTy] (.prod rTy CryptoGames.FSAEAD.Thm5.Costed.stTy))
      (hL0 : qfCompLen hybOpQ hybOpT hybOpM sLM (fun _ => 110) src ≤ L0)
      (hQ0 : compQWeight (I := Imul.withSamp _) qWSlot src ≤ QL0)
      (hSC0 : compSmallCtrlNodes src + compSQWeight sSCM (fun _ => 2) src ≤ SC0)
      (hLC0 : compLoopCtrlNodes src + compSQWeight sLCM (fun _ => 0) src ≤ LC0)
      (hV0 : compVarCount src + compOpW hybOpVarS src +
        compSQWeight (fun s => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
          (fun g => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) src ≤ V0),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim
            (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤
        L0 + QL0 + 9 * V0 + 105 * SC0 + 915 * LC0 + 300 := by
    intro qTy rTy L0 QL0 SC0 LC0 V0 src hL0 hQ0 hSC0 hLC0 hV0
    let cMid := liftFsSlotCompExt ℓ Pt C Dh encPt encT lam
      (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)
    have hEnv : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envSwapFst2
          (S := atomicSig ℓ Pt) (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
          (a := ReductionDsl.MacroLift.mapTy hybBaseTy qTy) (b := hybSessStTy ℓ Pt)
          (r := .tbl (saltSlotStAtomTy ℓ Pt))) := by
      intro u v
      cases v with
      | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var .zero) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
      | succ w =>
          cases w with
          | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var (.succ .zero))) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
          | succ w' => exact nomatch w'
    have hSubL := liftCompLen_substQueryComp_sharp
      (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      Eslot (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
      (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (fun _ => rfl)
      (dynOpLen f8OpL)
      (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
      200
      (fun g => match g with
        | .inl g₁ => dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ)) g₁
        | .inr (.inl s) => nomatch s.2
        | .inr (.inr _) => 100)
      (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
      (fun _ => rfl)
      (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
      (fun s _ e => by
        cases s with
        | bool | index _ =>
            dsimp only [liftBaseSampExt, liftCompLen, ptStbl, Option.isSome]
            simp only [Bool.false_eq_true, ↓reduceDIte]; omega
        | base b =>
            cases b <;>
              (dsimp only [liftBaseSampExt, liftCompLen, ptStbl, Option.isSome]
               simp only [Bool.false_eq_true, ↓reduceDIte]; omega))
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim)
      slotOtccaLenSharp
      (slotOtccaImplExt_liftLen_sharp stage qSim chalLen)
      15 le_rfl hEnv
      (by
        rw [liftExprLen_of_qFree _ _ _
          (Expr.snd (Expr.var (Γ := [ReductionDsl.MacroLift.mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero))) rfl]
        dsimp only [tightExprLen]; omega) cMid
    have hMidL : liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200
        (fun g => match g with
          | .inl g₁ => dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ)) g₁
          | .inr (.inl s) => nomatch s.2
          | .inr (.inr _) => 100) cMid ≤ L0 := by
      dsimp only [cMid]
      refine (le_of_eq (congrArg (fun qL => liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200 qL _)
        (by funext g; rcases g with g₁ | (s | g₀) <;> first | rfl | exact nomatch s.2))).trans
        ((le_of_eq (liftCompLen_liftFsSlotCompExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) (W := FsG Pt ℓ) Eslot 200 (fun _ => 100)
          (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src))).trans ?_)
      refine (le_of_eq (show _ = liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL100
        (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src) from
        congrArg (fun qL => liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
          (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL _)
          (by funext g; rcases g with g₁ | (s | g₀) <;> first | rfl | exact nomatch s.2))).trans ?_
      exact (liftCompLen_compilePureComp_le_qf (multiMacroBundleExt (Pt := Pt) ℓ C encT) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL100
        hybOpQ hybOpT hybOpM sLM (fun _ => 110)
        (fun o hq => (hybOpMacroExt_qf pe o).1 hq)
        (fun o hq => (hybOpMacroExt_qf pe o).2.1 hq)
        (fun o => (hybOpMacroExt_qf pe o).2.2.1)
        (fun s => (hMultiSmp s).1) (fun g => (hMultiQry g).1) src).trans hL0
    have hMidQ : compQWeight slotOtccaLenSharp cMid ≤ QL0 := by
      dsimp only [cMid]; rw [compQWeight_liftFsSlotCompExt, compQWeight_compilePureComp]
      have h1 : ∀ {O' : Ops _} {Γ t} (c : Comp O' (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Γ t),
          compSQWeight
            (fun s => compQWeight slotOtccaLenSharp ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
            (fun g => compQWeight slotOtccaLenSharp ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c =
          compQWeight (I := Imul.withSamp _) qWSlot c := by
        intro O' Γ t c; induction c with
        | ret _ => rfl
        | sample s _ => exact (hMultiSmp s).2.1
        | query g _ => exact (hMultiQry g).2.1
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            dsimp only [compSQWeight, compQWeight]; rw [ih1, ih2]
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      rw [h1]; exact hQ0
    have hMidSC : compSmallCtrlNodes cMid ≤ SC0 := by
      dsimp only [cMid]; rw [compSmallCtrlNodes_liftFsSlotCompExt, compSmallCtrlNodes_compilePureComp]
      have hsq : ∀ {O' : Ops _} {Γ t} (c : Comp O' _ Γ t),
          compSQWeight
            (fun s => compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) + 1)
            (fun g => compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) + 1) c ≤
          compSQWeight sSCM (fun _ => 2) c := by
        intro O' Γ t c; induction c with
        | ret _ => exact le_rfl
        | sample s _ => exact (hMultiSmp s).2.2.1
        | query g _ => exact le_of_eq (hMultiQry g).2.2.1
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            dsimp only [compSQWeight]; omega
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      have := hsq src; omega
    have hMidLC : compLoopCtrlNodes cMid ≤ LC0 := by
      dsimp only [cMid]; rw [compLoopCtrlNodes_liftFsSlotCompExt, compLoopCtrlNodes_compilePureComp]
      have hsq : ∀ {O' : Ops _} {Γ t} (c : Comp O' _ Γ t),
          compSQWeight
            (fun s => compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
            (fun g => compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c =
          compSQWeight sLCM (fun _ => 0) c := by
        intro O' Γ t c; induction c with
        | ret _ => rfl
        | sample s _ => exact (hMultiSmp s).2.2.2.1
        | query g _ => exact (hMultiQry g).2.2.2.1
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            dsimp only [compSQWeight]; rw [ih1, ih2]
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      rw [hsq src]; exact hLC0
    have hMidV : compVarCount cMid ≤ V0 := by
      dsimp only [cMid]; rw [compVarCount_liftFsSlotCompExt, compVarCount_compilePureComp]
      have hop : compOpW (fun o => exprVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).opMacro o)) src ≤
          compOpW hybOpVarS src := by
        dsimp only [multiMacroBundleExt, Computational.Proofs.ReductionDsl.FsAtomicBundles.multiMacroBundle]
        exact Computational.Proofs.WordRAM.Session.TightAdviceCore.compOpW_mono
          (fun o => (hybOpMacroExt_qf pe o).2.2.2) src
      omega
    have hSubLBound := hSubL.trans (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hMidL hMidQ)
        (Nat.mul_le_mul_left 9 hMidV)) (Nat.mul_le_mul_left 105 hMidSC))
      (Nat.mul_le_mul_left 915 hMidLC))
    dsimp only [cMid] at hSubLBound
    dsimp only [liftSlotHybStepExt, liftCompLen]
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
    refine (Nat.add_le_add_right (Nat.add_le_add_right hSubLBound _) _).trans ?_
    omega
  have hRealLift : ∀ {Γ t} {L0 : ℕ}
      (src : Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Iprg.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Γ t)
      (hL0 : qfCompLen hybOpQ hybOpT hybOpM sLP (fun _ => 0) src ≤ L0),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam
            (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤ L0 := by
    intro Γ t L0 src hL0
    rw [liftCompLen_liftFsCoinCompExt]
    refine (le_of_eq (show _ = liftCompLen (coinOnlyBaseIface ℓ Pt)
      (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLCoin
      (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src) from
      congrArg (fun qL => liftCompLen (coinOnlyBaseIface ℓ Pt)
        (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL _)
        (by funext g; rcases g with g₁ | (s | g₀) <;> rfl))).trans ?_
    exact (liftCompLen_compilePureComp_le_qf (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLCoin
      hybOpQ hybOpT hybOpM sLP (fun _ => 0)
      (fun o hq => (hybOpMacroExt_qf pe o).1 hq)
      (fun o hq => (hybOpMacroExt_qf pe o).2.1 hq)
      (fun o => (hybOpMacroExt_qf pe o).2.2.1)
      hPrgSmp (fun g => nomatch g) src).trans hL0
  have hInitR : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (dynOpLen f8OpL) 200
      (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
      (initRealSessCompExt ℓ Pt C Dh encPt encT lam) ≤ 700 := by
    dsimp only [initRealSessCompExt, initHybSessStExprExt, CryptoGames.FSAEAD.Thm5.Costed.initHSE,
      compilePureExpr, liftFsExprExt, liftCompLen, ptStbl, Option.isSome]
    simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen,
      Bool.and_true, ↓reduceIte]; omega
  have hInitS : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (dynOpLen f8OpL) 200
      (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
      (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) ≤ 700 := by
    dsimp only [initSlotSessCompExt, initHybSessStExprExt, emptySaltSlotAtomExpr, liftStaticE,
      CryptoGames.FSAEAD.Thm5.Costed.initHSE, compilePureExpr, liftFsExprExt, liftCompLen,
      ptStbl, Option.isSome]
    simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen,
      Bool.and_true, ↓reduceIte]; omega
  have hSqV : ∀ {O' : Ops _} {Γ t} (c : Comp O' _ Γ t),
      compSQWeight (fun s => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
        (fun g' => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g')) c ≤
      2 * compSQWeight sSCM (fun _ => 2) c := by
    intro O' Γ t c; induction c with
    | ret _ => exact Nat.zero_le _
    | sample s _ => have h1 := (hMultiSmp s).2.2.2.2; simp only [compSQWeight]; omega
    | query g' _ => have h1 := (hMultiQry g').2.2.2.2; simp only [compSQWeight]; omega
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [compSQWeight]; omega
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  let sIdealP : ∀ {Δ}, Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod .nat (.base .ad)) →
      Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Iprg.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.base .ct) := fun a =>
    Comp.sample (O := HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
      (I := Iprg.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
        CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      (Sum.inl (Sum.inr ())) a
  let sIdealM : ∀ {Δ}, Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod .nat (.base .ad)) →
      Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.base .ct) := fun a =>
    Comp.sample (O := HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
      (I := Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
        CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      (Sum.inl ()) a
  let sEncM : ∀ {Δ},
      Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ
        (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.base .ct) := fun iam =>
    .bind (Comp.query (O := HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (I := Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
      (.caseOpt (.var .zero) (sIdealM (.fst (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1 iam)))
        (.ret (.var .zero)))
  let sDecM : ∀ {Δ},
      Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ
        (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (.base .msg)) := fun iae =>
    Comp.query (O := HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
      (I := Imul.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
        CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      CryptoGames.OTCCA.Costed.OtccaTag.dec iae
  have hWrapL : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (qOp : O'.Op → Bool) (tOpL mOpL : O'.Op → ℕ) (sL : I'.smp.Samp → ℕ) (qL : I'.Tag → ℕ)
      (c : Comp O' I' [.prod a b, a, b] t),
      qfCompLen qOp tOpL mOpL sL qL (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) ≤
        qfCompLen qOp tOpL mOpL sL qL c + 50 := by
    intro _ _ _ _ _ _ _ _ qOp tOpL mOpL sL qL c
    dsimp only [qfCompLen]; simp only [qfExprLen, exprQFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
  have hWrapW : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (opW : O'.Op → ℕ) (c : Comp O' I' [.prod a b, a, b] t),
      compOpW opW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compOpW opW c := by
    intro _ _ _ _ _ _ _ _ opW c; dsimp only [compOpW, exprOpW]; omega
  have hWrapSW : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ) (c : Comp O' I' [.prod a b, a, b] t),
      compSQWeight sW qW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compSQWeight sW qW c := by
    intro _ _ _ _ _ _ _ _ sW qW c; dsimp only [compSQWeight]; omega
  have hWrapQ : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (qW : I'.Tag → ℕ) (c : Comp O' I' [.prod a b, a, b] t),
      compQWeight qW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compQWeight qW c := by
    intro _ _ _ _ _ _ _ _ qW c; dsimp only [compQWeight]; omega
  have hWrapSC : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (c : Comp O' I' [.prod a b, a, b] t),
      compSmallCtrlNodes (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) =
        compSmallCtrlNodes c + 2 := by
    intro _ _ _ _ _ _ _ _ c; dsimp only [compSmallCtrlNodes]; omega
  have hWrapLC : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (c : Comp O' I' [.prod a b, a, b] t),
      compLoopCtrlNodes (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) =
        compLoopCtrlNodes c := by
    intro _ _ _ _ _ _ _ _ c; dsimp only [compLoopCtrlNodes]; omega
  have hWrapV : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (c : Comp O' I' [.prod a b, a, b] t),
      compVarCount (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) =
        compVarCount c + 2 := by
    intro _ _ _ _ _ _ _ _ c; dsimp only [compVarCount, exprVarCount]; omega
  have hWrap1L : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'}
      {a b t : Ty S'} (qOp : O'.Op → Bool) (tOpL mOpL : O'.Op → ℕ) (sL : I'.smp.Samp → ℕ) (qL : I'.Tag → ℕ)
      (c : Comp O' I' [b, a, b] t),
      qfCompLen qOp tOpL mOpL sL qL (.bind (.ret (.var (.succ .zero))) c) ≤
        qfCompLen qOp tOpL mOpL sL qL c + 20 := by
    intro _ _ _ _ _ _ _ _ qOp tOpL mOpL sL qL c
    dsimp only [qfCompLen]; simp only [qfExprLen, exprQFree, tightExprLen, ↓reduceIte]; omega
  have hFstQf : ∀ {Δ a b} (x : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod a b)),
      qfExprLen hybOpQ hybOpT hybOpM (.fst x) ≤ qfExprLen hybOpQ hybOpT hybOpM x + 21 := by
    intro _ _ _ x
    change (if exprQFree hybOpQ x = true then tightExprLen hybOpT x + 9
      else qfExprLen hybOpQ hybOpT hybOpM x + 21) ≤ qfExprLen hybOpQ hybOpT hybOpM x + 21
    split_ifs with hq
    · have heq := qfExprLen_of_qFree_eq hybOpQ hybOpT hybOpM x hq; omega
    · omega
  have hIdP : ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod .nat (.base .ad))),
      qfCompLen hybOpQ hybOpT hybOpM sLP (fun _ => 0) (sIdealP e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 4250 ∧
      compQWeight (I := Iprg.withSamp _) (fun _ => 0) (sIdealP e) = 0 ∧
      compSmallCtrlNodes (sIdealP e) + compSQWeight (fun _ => 1) (fun _ => 1) (sIdealP e) ≤ 11 ∧
      compLoopCtrlNodes (sIdealP e) = 0 ∧
      compVarCount (sIdealP e) + compOpW hybOpVarS (sIdealP e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20 :=
    fun e => ⟨by change qfExprLen hybOpQ hybOpT hybOpM e + 4200 + 6 ≤ _; omega, rfl,
      by show 1 + 1 ≤ 11; decide, rfl, Nat.le_add_right _ _⟩
  have hSpecP : ∀ sEnc, some (fun {Δ} x => sIdealP (Δ := Δ) (.fst x)) = some sEnc →
      ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        qfCompLen hybOpQ hybOpT hybOpM sLP (fun _ => 0) (sEnc e) ≤ 2 * qfExprLen hybOpQ hybOpT hybOpM e + 4550 ∧
        compQWeight (I := Iprg.withSamp _) (fun _ => 0) (sEnc e) ≤ 14400 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight (fun _ => 1) (fun _ => 1) (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30 := by
    intro _ h _ e; cases h
    refine ⟨?_, Nat.zero_le _, by show 1 + 1 ≤ 17; decide, rfl,
      by show exprVarCount e + exprOpW hybOpVarS e ≤ _; omega⟩
    have h1 := hFstQf e
    change qfExprLen hybOpQ hybOpT hybOpM (.fst e) + 4200 + 6 ≤ _; omega
  have hIdM : ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod .nat (.base .ad))),
      qfCompLen hybOpQ hybOpT hybOpM sLM (fun _ => 110) (sIdealM e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 4250 ∧
      compQWeight (I := Imul.withSamp _) qWSlot (sIdealM e) = 0 ∧
      compSmallCtrlNodes (sIdealM e) + compSQWeight sSCM (fun _ => 2) (sIdealM e) ≤ 11 ∧
      compLoopCtrlNodes (sIdealM e) = 0 ∧
      compVarCount (sIdealM e) + compOpW hybOpVarS (sIdealM e) ≤ exprVarCount e + exprOpW hybOpVarS e + 20 :=
    fun e => ⟨by change qfExprLen hybOpQ hybOpT hybOpM e + 4200 + 6 ≤ _; omega, rfl,
      by show 1 + 10 ≤ 11; decide, rfl, Nat.le_add_right _ _⟩
  have hSpecM : ∀ sEnc, some (fun {Δ} x => sEncM (Δ := Δ) x) = some sEnc →
      ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
        qfCompLen hybOpQ hybOpT hybOpM sLM (fun _ => 110) (sEnc e) ≤ 2 * qfExprLen hybOpQ hybOpT hybOpM e + 4550 ∧
        compQWeight (I := Imul.withSamp _) qWSlot (sEnc e) ≤ 14400 ∧
        compSmallCtrlNodes (sEnc e) + compSQWeight sSCM (fun _ => 2) (sEnc e) ≤ 17 ∧
        compLoopCtrlNodes (sEnc e) = 0 ∧
        compVarCount (sEnc e) + compOpW hybOpVarS (sEnc e) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30 := by
    intro _ h Δ e; cases h
    refine ⟨?_, by show 14400 + (0 + 0) ≤ 14400; omega, by show 5 + 12 ≤ 17; decide, rfl, ?_⟩
    · have hR := qfExprLen_renameM hybOpQ hybOpT hybOpM
        (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e
      have hFst := (hFstQf (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e)).trans (by rw [hR])
      have hStep : qfCompLen hybOpQ hybOpT hybOpM sLM (fun _ => 110) (sEncM e) =
          (qfExprLen hybOpQ hybOpT hybOpM e + 110 + 6) +
          (6 + (qfExprLen hybOpQ hybOpT hybOpM
            (.fst (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e)) + 4200 + 6) + 6 + 21) + 6 := rfl
      rw [hStep]; omega
    · have hRV := exprVarCount_renameM
        (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e
      have hRO := Computational.Proofs.WordRAM.Session.TightAdviceCore.exprOpW_renameM hybOpVarS
        (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e
      change (exprVarCount e + (1 + exprVarCount (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e) + 1)) +
        (exprOpW hybOpVarS e + (0 + (exprOpW hybOpVarS (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e) + 0))) ≤ _
      rw [hRV, hRO]; omega
  have hDecP : ∀ sDec, some (fun {Δ} (_ : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))) =>
        Comp.ret (O := HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (I := Iprg.withSamp (ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) (Γ := Δ)
        (Expr.none (t := .base CryptoGames.FSAEAD.Costed.FSort.msg))) = some sDec →
      ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        qfCompLen hybOpQ hybOpT hybOpM sLP (fun _ => 0) (sDec e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 150 ∧
        compQWeight (I := Iprg.withSamp _) (fun _ => 0) (sDec e) ≤ 12000 ∧
        compSmallCtrlNodes (sDec e) + compSQWeight (fun _ => 1) (fun _ => 1) (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5 := by
    intro _ h _ _; cases h
    exact ⟨by show 4 ≤ _ + 150; omega, Nat.zero_le _, by show 1 + 0 ≤ 5; decide, rfl, Nat.zero_le _⟩
  have hDecM : ∀ sDec, some (fun {Δ} x => sDecM (Δ := Δ) x) = some sDec →
      ∀ {Δ} (e : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
        qfCompLen hybOpQ hybOpT hybOpM sLM (fun _ => 110) (sDec e) ≤ qfExprLen hybOpQ hybOpT hybOpM e + 150 ∧
        compQWeight (I := Imul.withSamp _) qWSlot (sDec e) ≤ 12000 ∧
        compSmallCtrlNodes (sDec e) + compSQWeight sSCM (fun _ => 2) (sDec e) ≤ 5 ∧
        compLoopCtrlNodes (sDec e) = 0 ∧
        compVarCount (sDec e) + compOpW hybOpVarS (sDec e) ≤ exprVarCount e + exprOpW hybOpVarS e + 5 := by
    intro _ h _ e; cases h
    exact ⟨by change qfExprLen hybOpQ hybOpT hybOpM e + 110 + 6 ≤ _; omega,
      le_rfl, by show 1 + 2 ≤ 5; decide, rfl, by change exprVarCount e + exprOpW hybOpVarS e ≤ _; omega⟩
  intro g
  have hChG := hCh (toFsTag g)
  cases g with
  | tr =>
      dsimp only [toFsTag] at hChG
      obtain ⟨hlR, _, _, _, _⟩ := rHyb_transmit_qf
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Iprg) (sL := sLP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qSC := fun _ => 1)
        (fun _ => le_rfl) (fun _ => by omega) maxForwardJumps jPosR mSlotR
        sIdealP hIdP (some (fun x => sIdealP (.fst x))) hSpecP
      have hRealL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (realTrStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 27000 + 50 :=
        hRealLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlR 50))
      obtain ⟨hlS, hqS, hscS, hlcS, hvS⟩ := rHyb_transmit_qf
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Imul) (sL := sLM) (sSC := sSCM) (qL := fun _ => 110) (qW := qWSlot) (qSC := fun _ => 2)
        (fun _ => le_rfl) (fun _ => le_rfl) maxForwardJumps N N
        sIdealM hIdM (some sEncM) hSpecM
      have hSlotL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (slotTrStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤
            (27000 + 50) + 14400 + 9 * ((320 + 2) + 2 * 85) + 105 * (85 + 2) + 915 * 5 + 300 :=
        hSlotLift _
          ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlS 50))
          ((hWrapQ _ _).le.trans hqS)
          ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
          (Nat.add_le_add ((hWrapLC _).le.trans hlcS)
            ((hWrapSW sLCM (fun _ => 0) _).le.trans
              (compSQWeight_transmitBody_le
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
                (fun _ => rfl) maxForwardJumps N N sIdealM sEncM (fun _ => rfl) (fun _ => rfl))))
          (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
            ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
      dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
      cases stage <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
         dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          toFsTag, routerQLenCapSharp]
         simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
           dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]
         omega)
  | ch =>
      dsimp only [toFsTag] at hChG
      obtain ⟨hlR, _, _, _, _⟩ := rHyb_challenge_qf
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Iprg) (sL := sLP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qSC := fun _ => 1)
        (fun _ => le_rfl) (fun _ => by omega) maxForwardJumps jPosR mSlotR
        sIdealP hIdP (some (fun x => sIdealP (.fst x))) hSpecP
      have hRealL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (realChStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 27500 + 50 :=
        hRealLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlR 50))
      obtain ⟨hlS, hqS, hscS, hlcS, hvS⟩ := rHyb_challenge_qf
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Imul) (sL := sLM) (sSC := sSCM) (qL := fun _ => 110) (qW := qWSlot) (qSC := fun _ => 2)
        (fun _ => le_rfl) (fun _ => le_rfl) maxForwardJumps N N
        sIdealM hIdM (some sEncM) hSpecM
      have hSlotL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (slotChStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤
            (27500 + 50) + 14400 + 9 * ((320 + 2) + 2 * 90) + 105 * (90 + 2) + 915 * 5 + 300 :=
        hSlotLift _
          ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlS 50))
          ((hWrapQ _ _).le.trans hqS)
          ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
          (Nat.add_le_add ((hWrapLC _).le.trans hlcS)
            ((hWrapSW sLCM (fun _ => 0) _).le.trans
              (compSQWeight_challengeBody_le
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
                (fun _ => rfl) maxForwardJumps N N sIdealM sEncM (fun _ => rfl) (fun _ => rfl))))
          (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
            ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
      dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
      cases stage <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
         dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          toFsTag, routerQLenCapSharp]
         simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
           dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]
         omega)
  | cs =>
      dsimp only [toFsTag] at hChG
      have hRealL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la) ≤ 6500 + 20 :=
        hRealLift _ ((hWrap1L _ _ _ _ _ _).trans (Nat.add_le_add_right
          (rHyb_corruptSender_qf
            (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
            (I₀ := Iprg) (sL := sLP) (qL := fun _ => 0) (fun _ => le_rfl) qSim la) 20))
      dsimp only [qSim] at hRealL
      cases stage <;>
        (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          slotCsStepExt, toFsTag, routerQLenCapSharp]
         simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
           dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]
         omega)
  | cr =>
      dsimp only [toFsTag] at hChG
      cases stage <;>
        (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          realCrStep, slotCrStep, liftStaticC, liftStaticE, toFsTag, routerQLenCapSharp]
         simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
           dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]
         omega)
  | dl =>
      dsimp only [toFsTag] at hChG
      obtain ⟨hlR, _, _, _, _⟩ := rHyb_deliver_qf
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Iprg) (sL := sLP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qSC := fun _ => 1)
        (fun _ => le_rfl) (fun _ => by omega) maxForwardJumps qSim jPosR mSlotR la
        (some (fun _ => .ret .none)) hDecP
      have hRealL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤ 34300 + 50 :=
        hRealLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlR 50))
      obtain ⟨hlS, hqS, hscS, hlcS, hvS⟩ := rHyb_deliver_qf
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Imul) (sL := sLM) (sSC := sSCM) (qL := fun _ => 110) (qW := qWSlot) (qSC := fun _ => 2)
        (fun _ => le_rfl) (fun _ => le_rfl) maxForwardJumps qSim N N la
        (some (fun x => sDecM x)) hDecM
      have hSlotL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (slotDlStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤
            (34300 + 50) + 24000 + 9 * ((660 + 2) + 2 * 105) + 105 * (105 + 2) + 915 * 4 + 300 :=
        hSlotLift _
          ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlS 50))
          ((hWrapQ _ _).le.trans hqS)
          ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
          (Nat.add_le_add ((hWrapLC _).le.trans hlcS)
            ((hWrapSW sLCM (fun _ => 0) _).le.trans
              (le_of_eq (compSQWeight_deliverBody_zero
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
                (fun _ => rfl) maxForwardJumps qSim N N la (fun x => sDecM x) (fun _ => rfl)))))
          (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
            ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
      dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
      have hPubL : ∀ {sTy : Ty (atomicSig ℓ Pt)},
          liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (dynOpQL (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
                (f8OpQL (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
                (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
                (.snd (.snd (.var .zero)))))) ≤ 1450 := by
        intro sTy
        have hEqLift : liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
            (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
            (.snd (.snd (.var .zero))))) =
            liftFsExprExt ℓ Pt C Dh encPt encT lam (liftStaticE (lPubOfExpr ℓ Pt C encT
              (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
              (.snd (.snd (.var .zero))))) := rfl
        rw [hEqLift, liftExprLen_liftFsExprExt, liftExprLen_fsExt_eq_qf, qfExprLen_liftStaticE_fs]
        obtain ⟨hqp, htp⟩ := qf_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
          (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)])
          (.snd (.snd (.var .zero))) rfl
        unfold qfExprLen; simp only [hqp, ↓reduceIte]; dsimp only [tightExprLen] at htp; omega
      have hMapL : ∀ (sTy : Ty (atomicSig ℓ Pt)),
          let Γm : List (Ty (atomicSig ℓ Pt)) :=
            [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) sTy, .prod fig8PubAdT lctT,
             sTy, .opt sTy, lpubT, (fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt sTy)]
          tightExprLen (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm)
                (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) ≤ 400 ∧
          qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm)
                (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) = true := by
        intro sTy Γm
        refine ⟨?_, ?_⟩
        · rw [tightExprLen_liftStaticE_f8]
          simp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1,
            tightExprLen, tightExprLen_renameM]; omega
        · rw [qFree_liftStaticE_f8]
          simp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1,
            qFree, qFree_renameM, Bool.and_self]
      have hPR := hPubL (sTy := hybSessStTy ℓ Pt)
      have hPS := hPubL (sTy := slotSessStTy ℓ Pt)
      have hMR := hMapL (hybSessStTy ℓ Pt)
      have hMS := hMapL (slotSessStTy ℓ Pt)
      cases stage <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
         dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          toFsTag, routerQLenCapSharp]
         simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
           dynTagQL_f8WithChalLen_inl]
         have hMR' := hMR.1; have hMS' := hMS.1
         have hMQ1 := hMR.2; have hMQ2 := hMS.2
         simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, hMQ1, hMQ2, ↓reduceIte]
         have hqP : ∀ b : Bool, (if b = true then 21 else 33) ≤ 33 := fun b => by cases b <;> simp
         have hqPR := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
           (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
             (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (hybSessStTy ℓ Pt))])
             (.snd (.snd (.var .zero)))))))
         have hqPS := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
           (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
             (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (slotSessStTy ℓ Pt))])
             (.snd (.snd (.var .zero)))))))
         have hQChal : dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
             (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
             (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
             (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
             (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)
             (.inr (.inr FSAEADTag.dl)) = chalLen .dl := rfl
         rw [hQChal]; omega)
  | ij =>
      dsimp only [toFsTag] at hChG
      obtain ⟨hlR, _, _, _, _⟩ := rHyb_inject_qf
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Iprg) (sL := sLP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qSC := fun _ => 1)
        (fun _ => le_rfl) (fun _ => by omega) maxForwardJumps qSim jPosR mSlotR la
        (some (fun _ => .ret .none)) hDecP
      have hRealL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤ 32800 + 50 :=
        hRealLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlR 50))
      obtain ⟨hlS, hqS, hscS, hlcS, hvS⟩ := rHyb_inject_qf
        (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
        (I₀ := Imul) (sL := sLM) (sSC := sSCM) (qL := fun _ => 110) (qW := qWSlot) (qSC := fun _ => 2)
        (fun _ => le_rfl) (fun _ => le_rfl) maxForwardJumps qSim N N la
        (some (fun x => sDecM x)) hDecM
      have hSlotL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (slotIjStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤
            (32800 + 50) + 24000 + 9 * ((650 + 2) + 2 * 105) + 105 * (105 + 2) + 915 * 4 + 300 :=
        hSlotLift _
          ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlS 50))
          ((hWrapQ _ _).le.trans hqS)
          ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
          (Nat.add_le_add ((hWrapLC _).le.trans hlcS)
            ((hWrapSW sLCM (fun _ => 0) _).le.trans
              (le_of_eq (compSQWeight_injectBody_zero
                (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)
                (fun _ => rfl) maxForwardJumps qSim N N la (fun x => sDecM x) (fun _ => rfl)))))
          (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
            ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
      dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
      have hPubL : ∀ {sTy : Ty (atomicSig ℓ Pt)},
          liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (dynOpQL (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
                (f8OpQL (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
                (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
                (.snd (.snd (.var .zero)))))) ≤ 1450 := by
        intro sTy
        have hEqLift : liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
            (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
            (.snd (.snd (.var .zero))))) =
            liftFsExprExt ℓ Pt C Dh encPt encT lam (liftStaticE (lPubOfExpr ℓ Pt C encT
              (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
              (.snd (.snd (.var .zero))))) := rfl
        rw [hEqLift, liftExprLen_liftFsExprExt, liftExprLen_fsExt_eq_qf, qfExprLen_liftStaticE_fs]
        obtain ⟨hqp, htp⟩ := qf_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
          (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)])
          (.snd (.snd (.var .zero))) rfl
        unfold qfExprLen; simp only [hqp, ↓reduceIte]; dsimp only [tightExprLen] at htp; omega
      have hMapL : ∀ (sTy : Ty (atomicSig ℓ Pt)),
          let Γm : List (Ty (atomicSig ℓ Pt)) :=
            [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) sTy, .prod fig8PubAdT lctT,
             sTy, .opt sTy, lpubT, (fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt sTy)]
          tightExprLen (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm)
                (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) ≤ 400 ∧
          qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
              (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm)
                (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) = true := by
        intro sTy Γm
        refine ⟨?_, ?_⟩
        · rw [tightExprLen_liftStaticE_f8]
          simp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1,
            tightExprLen, tightExprLen_renameM]; omega
        · rw [qFree_liftStaticE_f8]
          simp only [mapRrWithPubExpr, Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.exprWk1,
            qFree, qFree_renameM, Bool.and_self]
      have hPR := hPubL (sTy := hybSessStTy ℓ Pt)
      have hPS := hPubL (sTy := slotSessStTy ℓ Pt)
      have hMR := hMapL (hybSessStTy ℓ Pt)
      have hMS := hMapL (slotSessStTy ℓ Pt)
      cases stage <;>
        (simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
         dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt,
          toFsTag, routerQLenCapSharp]
         simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM,
           dynTagQL_f8WithChalLen_inl]
         have hMR' := hMR.1; have hMS' := hMS.1
         have hMQ1 := hMR.2; have hMQ2 := hMS.2
         simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, hMQ1, hMQ2, ↓reduceIte]
         have hqP : ∀ b : Bool, (if b = true then 21 else 33) ≤ 33 := fun b => by cases b <;> simp
         have hqPR := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
           (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
             (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (hybSessStTy ℓ Pt))])
             (.snd (.snd (.var .zero)))))))
         have hqPS := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
           (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT
             (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (slotSessStTy ℓ Pt))])
             (.snd (.snd (.var .zero)))))))
         have hQChal : dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
             (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
             (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
             (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
             (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)
             (.inr (.inr FSAEADTag.ij)) = chalLen .ij := rfl
         rw [hQChal]; omega)

end SharpRouterMacro

/-! ## §6. Exported Sharp Multi-FS DF Transfer (`MultiFsSrcBoundsSharp`, `elimDynRed_compileFsMultiDFAtomicExt_sharp_le`) -/

section SharpMultiFsTransfer

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Sharp 8-tuple of source bounds on a multi-session FS-AEAD shallow reduction `R₀`,
using `routerQLenCapSharp` and exact `compSQWeight 1 1` accounting. -/
structure MultiFsSrcBoundsSharp {κ : Type} {G : OracleSpec κ} {CG : GameCodec _ G}
    (B0 L W QL QW V SC SQ LC : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G CG .unit .unit .bool .bool) : Prop where
  qfLen :
    qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish ≤ L
  opW :
    compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W
  qLen :
    compQWeight routerQLenCapSharp R₀.init + compQWeight routerQLenCapSharp R₀.handle +
      compQWeight routerQLenCapSharp R₀.finish ≤ QL
  qOpW :
    compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ QW
  varC :
    (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V
  smallCtrl :
    2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC
  sqCount :
    2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
      compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
      compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ SQ
  loopCtrl :
    compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle + compLoopCtrlNodes R₀.finish ≤ LC

private theorem compQWeight_le_two {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {w₁ w₂ : I.Tag → ℕ}
    (hw : ∀ g, w₁ g ≤ 2 * w₂ g) :
    ∀ {Γ t} (c : Comp O I Γ t), compQWeight w₁ c ≤ 2 * compQWeight w₂ c
  | _, _, .ret _ | _, _, .sample _ _ => Nat.zero_le _
  | _, _, .query g _ => hw g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      have hc := compQWeight_le_two hw c
      have hk := compQWeight_le_two hw k
      dsimp only [compQWeight]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compQWeight_le_two hw b

omit [Zero Pt] in
theorem MultiFsSrcBoundsSharp.toCoarse {κ : Type} {G : OracleSpec κ} {CG : GameCodec _ G}
    {B0 L W QL QW V SC SQ LC : ℕ}
    {R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G CG .unit .unit .bool .bool}
    (h : MultiFsSrcBoundsSharp B0 L W QL QW V SC SQ LC R₀) :
    MultiFsSrcBounds B0 L W (2 * QL) QW V SC LC R₀ where
  qfLen := h.qfLen
  opW := h.opW
  qLen := by
    have hI := compQWeight_le_two routerQLenCap_le_two_sharp R₀.init
    have hH := compQWeight_le_two routerQLenCap_le_two_sharp R₀.handle
    have hF := compQWeight_le_two routerQLenCap_le_two_sharp R₀.finish
    have := h.qLen; omega
  qOpW := h.qOpW
  varC := h.varC
  smallCtrl := by have := h.smallCtrl; omega
  loopCtrl := h.loopCtrl

private theorem compSmallCtrlNodes_compilePureAuxComp_fsMulti_sharp
    (qep qR B0 : ℕ) :
    ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
      compSmallCtrlNodes (compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c) ≤
      compSmallCtrlNodes c + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) c := by
  intro Γ t c
  rw [compSmallCtrlNodes_compilePureAuxComp]
  have hsq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
      compSQWeight
        (fun s => compSmallCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s) + 1)
        (fun g => compSmallCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g) + 1) c' ≤
      2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) c' := by
    intro Γ' t' c'; induction c' with
    | ret _ => exact Nat.zero_le _
    | sample s _ => cases s <;> (dsimp only [fsMultiPureAuxBundle, fsMultiSampMacro, compSQWeight, compSmallCtrlNodes]; omega)
    | query g _ => cases g <;> (dsimp only [fsMultiPureAuxBundle, compSQWeight, compSmallCtrlNodes]; omega)
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        exact (Nat.add_le_add ih1 ih2).trans (by dsimp only [compSQWeight]; omega)
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  have := hsq c; omega

private theorem compLoopCtrlNodes_compilePureAuxComp_fsMulti
    (qep qR B0 : ℕ) :
    ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
      compLoopCtrlNodes (compilePureAuxComp
        (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c) =
      compLoopCtrlNodes c := by
  intro Γ t c
  rw [compLoopCtrlNodes_compilePureAuxComp]
  have hsq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
      compSQWeight
        (fun s => compLoopCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s))
        (fun g => compLoopCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g)) c' = 0 := by
    intro Γ' t' c'; induction c' with
    | ret _ => rfl
    | sample s _ => cases s <;> rfl
    | query g _ => cases g <;> rfl
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        dsimp only [compSQWeight]; rw [ih1, ih2]
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
  rw [hsq c, Nat.add_zero]

private theorem liftCompLen_elimDynComp_f8 (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) Γ t) :
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) f8OpL 75
        (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) ≤
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) c := by
  refine (liftCompLen_elimDynComp_le (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
    (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
    (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) f8OpL 75
    (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)
    (fun p => by dsimp only [pureOpLiftFig8, qFree]; exact Bool.true_and _)
    (fun e => by
      dsimp only [pureOpLiftFig8, tightExprLen]
      exact Nat.add_le_add_left (by dsimp only [f8OpL, pureOpLenTight, isCompMFTbl0Op]; decide) _)
    (fun e => by
      dsimp only [pureOpLiftFig8, tightExprLen]
      exact Nat.add_le_add_left (by dsimp only [f8OpL, pureOpLenTight, isCompMFTbl0Op]; decide) _) c).trans ?_
  exact Computational.Proofs.WordRAM.Session.TightAdviceMacro.liftCompLen_mono _ _ _ _
    (fun _ => le_rfl) (by decide) (fun _ => le_rfl) c

private theorem liftCompLen_elimDynRed_f8 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out) :
    let E := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen) E.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen) E.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen) E.finish ≤
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) R.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) R.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) R.finish + 400 := by
  have hI := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen R.init
  have hH := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen R.handle
  have hF := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
    (encPt := encPt) (encT := encT) (lam := lam) chalLen R.finish
  dsimp only [elimDynRed, liftCompLen, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  rw [liftCompLen_renameM, liftCompLen_renameM, liftCompLen_renameM]
  simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega

omit [SampleableType Pt] in
private theorem fig8AdaptersDFExt_bounds :
    tightExprLen (dynOpLen f8OpL) (liftStaticE (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)) ≤ 700 ∧
    tightExprLen (dynOpLen f8OpL) (liftStaticE (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)) ≤ 3000 ∧
    exprVarCount (fig8SplitInExt ℓ Pt C Dh encPt encT lam) = 0 ∧
    exprVarCount (liftStaticE (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)) ≤ 25 ∧
    exprVarCount (liftStaticE (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)) ≤ 100 ∧
    qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (fig8AdaptQDF ℓ Pt C Dh encPt encT lam)) = true ∧
    qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (fig8AdaptRDF ℓ Pt C Dh encPt encT lam)) = true := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [tightExprLen_liftStaticE_f8]
    dsimp only [fig8AdaptQDF, Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQ, tightExprLen]; omega
  · rw [tightExprLen_liftStaticE_f8]
    dsimp only [fig8AdaptRDF, Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptR, tightExprLen]; omega
  · rw [exprVarCount_liftStaticE]
    dsimp only [fig8AdaptQDF, Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQ, exprVarCount]; omega
  · rw [exprVarCount_liftStaticE]
    dsimp only [fig8AdaptRDF, Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptR, exprVarCount]; omega
  · rw [qFree_liftStaticE_f8]; rfl
  · rw [qFree_liftStaticE_f8]; rfl

/-! ### §6.1 Unconditional `compOpW` and `RedOps fig8SmallHmacOpB` via `(j, qR)`-Invariance -/

private def dynOpWExact :
    (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)).Op → ℕ
  | .inl o => f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) o
  | .inr (.idKey _) => 0
  | .inr (.lIds66 _) =>
      2 * f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
            (.inl (.inl .idKeySerialize)) +
        f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
            (.inl (.inl (.bytesCat 33 33)))

private def fig8SmallHmacOpExt :
    (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)).Op → Prop
  | .inl o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) o = true
  | .inr _ => True

omit [SampleableType Pt] in
private theorem exprOpW_elimDynExpr_exact :
    ∀ {Γ t} (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t),
      exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) =
      exprOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op (Sum.inl o) a => by
      dsimp only [elimDynExpr, exprOpW, dynOpWExact]; rw [exprOpW_elimDynExpr_exact a]
  | _, _, .op (Sum.inr (.idKey isB)) a => by
      have iha := exprOpW_elimDynExpr_exact a
      cases isB <;>
        (dsimp only [elimDynExpr, exprOpW, dynOpWExact]; rw [iha]
         simp only [Bool.false_eq_true, ↓reduceIte, exprOpW]; omega)
  | _, _, .op (Sum.inr (.lIds66 odd)) a => by
      have iha := exprOpW_elimDynExpr_exact a
      cases odd <;>
        (dsimp only [elimDynExpr, exprOpW, dynOpWExact]; rw [iha]
         dsimp only [pureOpLiftFig8, exprOpW]
         simp only [Bool.false_eq_true, ↓reduceIte, exprOpW]; omega)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprOpW_elimDynExpr_exact a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b => by
      dsimp only [elimDynExpr, exprOpW]; rw [exprOpW_elimDynExpr_exact a, exprOpW_elimDynExpr_exact b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [elimDynExpr, exprOpW]
      rw [exprOpW_elimDynExpr_exact a, exprOpW_elimDynExpr_exact b, exprOpW_elimDynExpr_exact c]

omit [SampleableType Pt] in
private theorem compOpW_elimDynComp_exact {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t),
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) =
      compOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpW_elimDynExpr_exact e
  | _, _, .bind c k => by
      dsimp only [elimDynComp, compOpW]; rw [compOpW_elimDynComp_exact c, compOpW_elimDynComp_exact k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [elimDynComp, compOpW]
      rw [exprOpW_elimDynExpr_exact b, compOpW_elimDynComp_exact c, compOpW_elimDynComp_exact d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [elimDynComp, compOpW]; rw [exprOpW_elimDynExpr_exact e, compOpW_elimDynComp_exact b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [elimDynComp, compOpW]
      rw [exprOpW_elimDynExpr_exact l, compOpW_elimDynComp_exact p, exprOpW_elimDynExpr_exact mk]
  | _, _, .foldM _ l z f => by
      dsimp only [elimDynComp, compOpW]
      rw [exprOpW_elimDynExpr_exact l, exprOpW_elimDynExpr_exact z, compOpW_elimDynComp_exact f]

omit [SampleableType Pt] in
private theorem exprOps_elimDynExpr_smallHmac_iff :
    ∀ {Γ t} (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t),
      ExprOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) o = true)
        (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) ↔
      ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => Iff.rfl
  | _, _, .op (Sum.inl o) a =>
      and_congr_right fun _ => exprOps_elimDynExpr_smallHmac_iff a
  | _, _, .op (Sum.inr (.idKey isB)) a => by
      have iha := exprOps_elimDynExpr_smallHmac_iff a
      cases isB <;>
        (dsimp only [elimDynExpr]
         simp only [Bool.false_eq_true, ↓reduceIte, ExprOps, fig8SmallHmacOpExt, iha, true_and, and_true])
  | _, _, .op (Sum.inr (.lIds66 odd)) a => by
      have iha := exprOps_elimDynExpr_smallHmac_iff a
      cases odd <;>
        (dsimp only [elimDynExpr]
         simp only [Bool.false_eq_true, ↓reduceIte, ExprOps, fig8SmallHmacOpExt, iha]
         dsimp only [pureOpLiftFig8, ExprOps, fig8SmallHmacOpB]
         simp only [true_and, and_true])
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprOps_elimDynExpr_smallHmac_iff a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b =>
      and_congr (exprOps_elimDynExpr_smallHmac_iff a) (exprOps_elimDynExpr_smallHmac_iff b)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c =>
      and_congr (exprOps_elimDynExpr_smallHmac_iff a)
        (and_congr (exprOps_elimDynExpr_smallHmac_iff b) (exprOps_elimDynExpr_smallHmac_iff c))

omit [SampleableType Pt] in
private theorem compOps_elimDynComp_smallHmac_iff {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t),
      CompOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) o = true)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) ↔
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOps_elimDynExpr_smallHmac_iff e
  | _, _, .bind c k =>
      and_congr (compOps_elimDynComp_smallHmac_iff c) (compOps_elimDynComp_smallHmac_iff k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      and_congr (exprOps_elimDynExpr_smallHmac_iff b)
        (and_congr (compOps_elimDynComp_smallHmac_iff c) (compOps_elimDynComp_smallHmac_iff d))
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      and_congr (exprOps_elimDynExpr_smallHmac_iff e) (compOps_elimDynComp_smallHmac_iff b)
  | _, _, .consumeFirstM _ l p mk =>
      and_congr (exprOps_elimDynExpr_smallHmac_iff l)
        (and_congr (compOps_elimDynComp_smallHmac_iff p) (exprOps_elimDynExpr_smallHmac_iff mk))
  | _, _, .foldM _ l z f =>
      and_congr (exprOps_elimDynExpr_smallHmac_iff l)
        (and_congr (exprOps_elimDynExpr_smallHmac_iff z) (compOps_elimDynComp_smallHmac_iff f))

omit [SampleableType Pt] in
private theorem exprOpW_liftStaticE_exact :
    ∀ {Γ t} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      exprOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (liftStaticE e) =
      exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op _ a => by dsimp only [liftStaticE, exprOpW, dynOpWExact]; rw [exprOpW_liftStaticE_exact a]
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprOpW_liftStaticE_exact a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b => by
      dsimp only [liftStaticE, exprOpW]; rw [exprOpW_liftStaticE_exact a, exprOpW_liftStaticE_exact b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      dsimp only [liftStaticE, exprOpW]
      rw [exprOpW_liftStaticE_exact a, exprOpW_liftStaticE_exact b, exprOpW_liftStaticE_exact c]

omit [SampleableType Pt] in
private theorem compOpW_liftStaticC_exact {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      compOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (liftStaticC c) =
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpW_liftStaticE_exact e
  | _, _, .bind c k => by dsimp only [liftStaticC, compOpW]; rw [compOpW_liftStaticC_exact c, compOpW_liftStaticC_exact k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE_exact b, compOpW_liftStaticC_exact c, compOpW_liftStaticC_exact d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftStaticC, compOpW]; rw [exprOpW_liftStaticE_exact e, compOpW_liftStaticC_exact b]
  | _, _, .consumeFirstM _ l p mk => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE_exact l, compOpW_liftStaticC_exact p, exprOpW_liftStaticE_exact mk]
  | _, _, .foldM _ l z f => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE_exact l, exprOpW_liftStaticE_exact z, compOpW_liftStaticC_exact f]

omit [SampleableType Pt] in
private theorem exprOps_liftStaticE_smallHmac :
    ∀ {Γ t} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      ExprOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) o = true) e →
      ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)) (liftStaticE e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ a, h => ⟨h.1, exprOps_liftStaticE_smallHmac a h.2⟩
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h | _, _, .fst a, h
  | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h =>
      exprOps_liftStaticE_smallHmac a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .letE a b, h | _, _, .cons a b, h | _, _, .take a b, h | _, _, .appendL _ a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h | _, _, .tget a b, h =>
      ⟨exprOps_liftStaticE_smallHmac a h.1, exprOps_liftStaticE_smallHmac b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h | _, _, .foldrB _ a b c, h
  | _, _, .tset a b c, h =>
      ⟨exprOps_liftStaticE_smallHmac a h.1, exprOps_liftStaticE_smallHmac b h.2.1, exprOps_liftStaticE_smallHmac c h.2.2⟩

omit [SampleableType Pt] in
private theorem compOps_liftStaticC_smallHmac {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      CompOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) o = true) c →
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam)) (liftStaticC c)
  | _, _, .ret e, h | _, _, .sample _ e, h | _, _, .query _ e, h => exprOps_liftStaticE_smallHmac e h
  | _, _, .bind c k, h => ⟨compOps_liftStaticC_smallHmac c h.1, compOps_liftStaticC_smallHmac k h.2⟩
  | _, _, .ite b c d, h | _, _, .caseOpt b c d, h | _, _, .caseSum b c d, h =>
      ⟨exprOps_liftStaticE_smallHmac b h.1, compOps_liftStaticC_smallHmac c h.2.1, compOps_liftStaticC_smallHmac d h.2.2⟩
  | _, _, .iter _ e b, h | _, _, .findM _ e b, h | _, _, .anyM _ e b, h | _, _, .mapM _ e b, h =>
      ⟨exprOps_liftStaticE_smallHmac e h.1, compOps_liftStaticC_smallHmac b h.2⟩
  | _, _, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_liftStaticE_smallHmac l h.1, compOps_liftStaticC_smallHmac p h.2.1, exprOps_liftStaticE_smallHmac mk h.2.2⟩
  | _, _, .foldM _ l z f, h =>
      ⟨exprOps_liftStaticE_smallHmac l h.1, exprOps_liftStaticE_smallHmac z h.2.1, compOps_liftStaticC_smallHmac f h.2.2⟩

private theorem routerQueryMacroExt_opW_and_ops (hℓ : ℓ < 10 ^ 6)
    (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    compOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤ routerQOpWCap g ∧
    CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) := by
  have h := TightAdviceRouterMacros.routerQueryMacroExt_opW_and_ops (ℓ := ℓ) (Pt := Pt)
    (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hℓ stage la j qR g
  refine ⟨(TightAdviceCore.compOpW_mono (fun o => ?_) _).trans h.1, h.2⟩
  rcases o with o | (_ | _)
  · exact le_rfl
  · exact le_rfl
  · dsimp only [dynOpWExact, f8OpW, TightAdviceCore.pureOpWTight, ReductionDsl.AtomicPureOp.cost, PNat.val_ofNat]; omega

set_option maxHeartbeats 1200000 in
/-- Unconditional sharp `qFree`-aware multi-FS DF transfer for `B_fs` (`M2`) and `B_fs_u` (`L`)
(requires no `qep < 2 ^ 60` or `B0 < 2 ^ 60` assumption). -/
theorem elimDynRed_compileFsMultiDFAtomicExt_sharp_le (hℓ : ℓ < 10 ^ 6) (stage la : Bool)
    (j qep qR B0 : ℕ)
    {L W QL QW V SC SQ LC : ℕ}
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoVerification.E2E.RAM.Fig8DFG Pt ℓ)
      (CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hB : MultiFsSrcBoundsSharp B0 L W QL QW V SC SQ LC R₀) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤
      L + QL + 9 * V + 105 * SC + 210 * SQ + 1000 * LC + 15000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤ W + QW ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
  let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt)
    (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
    (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish)
  by_cases hG : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  · have hDef : compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ =
        substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) Cmid := by
      dsimp only [compileFsMultiDFAtomicExt]; split_ifs; rfl
    have hRtrWO := routerQueryMacroExt_opW_and_ops (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) hℓ stage la j qR
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      rw [hDef, liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]
      refine (liftCompLen_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) (fun _ => 1100) _).trans ?_
      have hRtr := routerQueryMacroExt_liftLen_sharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) stage la j qR (fun _ => 1100) (fun _ => le_rfl)
      let E1 := multiFsPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
      let qL1 : (withOpQ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1
          (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
          (fun _ => none)).Tag → ℕ :=
        fun g => match g with
          | .inl g₁ => f8OpQL (W := FsG Pt ℓ) g₁
          | .inr (.inl s) => nomatch s.2
          | .inr (.inr _) => 100
      have hQFL : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
          liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ))
            (fun _ => none) f8OpL 200 qL1 (compilePureAuxComp M₀ c) ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115) c := fun c =>
        liftCompLen_compilePureAuxComp_le_qf M₀ _ _ _ _ _ _ ckaQOp ckaTOpL ckaOpL (fun _ => 210)
          (fun _ => 115)
          (fun o hq => ckaOpMacro_qFree (W := FsG Pt ℓ) defaultIdOf B0 o hq)
          (fun o hq => ckaOpMacro_tightLen defaultIdOf B0 o hq)
          (fun o => ckaOpMacro_liftLen (W := FsG Pt ℓ) defaultIdOf B0 o)
          (fun s => by
            cases s <;>
              (dsimp only [M₀, fsMultiPureAuxBundle, fsMultiSampMacro, liftCompLen, liftExprLen,
                qFree, tightExprLen, Option.isSome]
               simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; omega))
          (fun g => by
            cases g <;>
              (dsimp only [M₀, fsMultiPureAuxBundle, liftCompLen, liftExprLen, qFree, tightExprLen, qL1]
               simp only [↓reduceIte]; omega)) c
      have hQFV : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
          compVarCount (compilePureAuxComp M₀ c) ≤
            compVarCount c + compOpW ckaVarC c + compQWeight (fun _ => 1) c := by
        intro Γ t c; rw [compVarCount_compilePureAuxComp]
        have h1 : compOpW (fun o => exprVarCount (M₀.opMacro o)) c ≤ compOpW ckaVarC c :=
          Computational.Proofs.WordRAM.Session.TightAdviceCore.compOpW_mono
            (ckaOpMacro_varCount defaultIdOf B0) c
        have h2' : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
            compSQWeight (fun s => compVarCount (M₀.sampMacro s))
              (fun g => compVarCount (M₀.queryMacro g)) c' = compQWeight (fun _ => 1) c' := by
          intro Γ' t' c'; induction c' with
          | ret _ => rfl
          | sample s _ => cases s <;> rfl
          | query g _ => cases g <;> rfl
          | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
              dsimp only [compSQWeight, compQWeight]; rw [ih1, ih2]
          | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
          | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
        have h2 := h2' c; omega
      have hMapSampL : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ}
          (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Δ _),
          liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
            (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
            (Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) ≤
          liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
            (fun g => dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
              (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
              (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
              (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (.inl g)) e + 200 +
            (if qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) e = true then 0 else 12) := by
        intro s Δ e; dsimp only [liftCompLen]
        by_cases hst : (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) s).isSome = true
        · simp only [hst, ↓reduceDIte, dynTagQL, f8WithChalLen]; omega
        · have hf : (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) s).isSome = false := Bool.eq_false_iff.mpr hst
          simp only [hf, Bool.false_eq_true, ↓reduceDIte]; omega
      have hInitRE : liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
          (fun g => dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (.inl g))
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]))) ≤ 100 := by
        change liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
          (dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ))) _ ≤ 100
        rw [liftExprLen_liftStaticE_f8, liftExprLen_of_qFree _ _ _ _ rfl]
        dsimp only [initRouterStExpr, tightExprLen]; omega
      obtain ⟨hQL, hRL, hSpV, hQV, hRV, hQFQ, hQFR⟩ :=
        fig8AdaptersDFExt_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      have hEnvI : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envId1
            (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (a := .unit)) := by
        intro u v; cases v with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var .zero) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w => exact nomatch w
      have hEnvHF : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
            (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
            (a := Cmid.σ) (b := (fig8SmCodecDF ℓ Pt).Q) (r := routerStTy ℓ Pt)) := by
        intro u v; cases v with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w => cases w with
          | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var (.succ .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
          | succ w' => exact nomatch w'
      have hEnvF : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
            (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
            (a := Cmid.σ) (b := .bool) (r := routerStTy ℓ Pt)) := by
        intro u v; cases v with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w => cases w with
          | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var (.succ .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
          | succ w' => exact nomatch w'
      have hSubI := liftCompLen_substQueryComp_sharp E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
        (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) routerQLenCapSharp
        hRtr 100 (by decide) hEnvI hInitRE Cmid.init
      have hSubH := liftCompLen_substQueryComp_sharp E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
        (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) routerQLenCapSharp
        hRtr 15 le_rfl hEnvHF
        (by rw [liftExprLen_of_qFree _ _ _
              (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), (fig8SmCodecDF ℓ Pt).Q]) .zero)) rfl]
            dsimp only [tightExprLen]; omega) Cmid.handle
      have hSubF := liftCompLen_substQueryComp_sharp E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
        (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) routerQLenCapSharp
        hRtr 15 le_rfl hEnvF
        (by rw [liftExprLen_of_qFree _ _ _
              (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero)) rfl]
            dsimp only [tightExprLen]; omega) Cmid.finish
      have hLSI : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
            (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init :=
        (le_of_eq (liftCompLen_liftStaticC_f8 (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (fun _ => none) 200 qL1
          (fun _ => rfl) (compilePureAuxComp M₀ R₀.init))).trans (hQFL R₀.init)
      have hLSH : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
            (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle :=
        (le_of_eq (liftCompLen_liftStaticC_f8 (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (fun _ => none) 200 qL1
          (fun _ => rfl) (compilePureAuxComp M₀ R₀.handle))).trans (hQFL R₀.handle)
      have hLSF : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1)
            (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish :=
        (le_of_eq (liftCompLen_liftStaticC_f8 (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (fun _ => none) 200 qL1
          (fun _ => rfl) (compilePureAuxComp M₀ R₀.finish))).trans (hQFL R₀.finish)
      have hVSI : compVarCount (liftStaticC (compilePureAuxComp M₀ R₀.init)) ≤
          compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init :=
        (le_of_eq (compVarCount_liftStaticC _)).trans (hQFV R₀.init)
      have hVSH : compVarCount (liftStaticC (compilePureAuxComp M₀ R₀.handle)) ≤
          compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle :=
        (le_of_eq (compVarCount_liftStaticC _)).trans (hQFV R₀.handle)
      have hVSF : compVarCount (liftStaticC (compilePureAuxComp M₀ R₀.finish)) ≤
          compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish :=
        (le_of_eq (compVarCount_liftStaticC _)).trans (hQFV R₀.finish)
      have hSCSI := (le_of_eq (compSmallCtrlNodes_liftStaticC (compilePureAuxComp M₀ R₀.init))).trans
        (compSmallCtrlNodes_compilePureAuxComp_fsMulti_sharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.init)
      have hSCSH := (le_of_eq (compSmallCtrlNodes_liftStaticC (compilePureAuxComp M₀ R₀.handle))).trans
        (compSmallCtrlNodes_compilePureAuxComp_fsMulti_sharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.handle)
      have hSCSF := (le_of_eq (compSmallCtrlNodes_liftStaticC (compilePureAuxComp M₀ R₀.finish))).trans
        (compSmallCtrlNodes_compilePureAuxComp_fsMulti_sharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.finish)
      have hLCSI := (compLoopCtrlNodes_liftStaticC (compilePureAuxComp M₀ R₀.init)).trans
        (compLoopCtrlNodes_compilePureAuxComp_fsMulti (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.init)
      have hLCSH := (compLoopCtrlNodes_liftStaticC (compilePureAuxComp M₀ R₀.handle)).trans
        (compLoopCtrlNodes_compilePureAuxComp_fsMulti (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.handle)
      have hLCSF := (compLoopCtrlNodes_liftStaticC (compilePureAuxComp M₀ R₀.finish)).trans
        (compLoopCtrlNodes_compilePureAuxComp_fsMulti (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
          (encPt := encPt) (encT := encT) (lam := lam) qep qR B0 R₀.finish)
      have hQWI : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp
            (liftStaticC (compilePureAuxComp M₀ R₀.init)) = compQWeight routerQLenCapSharp R₀.init :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQLenCapSharp R₀.init)
      have hQWH : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp
            (liftStaticC (compilePureAuxComp M₀ R₀.handle)) = compQWeight routerQLenCapSharp R₀.handle :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQLenCapSharp R₀.handle)
      have hQWF : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp
            (liftStaticC (compilePureAuxComp M₀ R₀.finish)) = compQWeight routerQLenCapSharp R₀.finish :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQLenCapSharp R₀.finish)
      have hCmidI : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.init ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init + 400 ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp Cmid.init =
            compQWeight routerQLenCapSharp R₀.init ∧
          compVarCount Cmid.init ≤ compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init + 10 ∧
          compSmallCtrlNodes Cmid.init ≤ compSmallCtrlNodes R₀.init + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init + 10 ∧
          compLoopCtrlNodes Cmid.init = compLoopCtrlNodes R₀.init := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          ReductionDsl.Expr.wkTop1, callAdaptR, liftCompLen, compQWeight,
          compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [liftCompLen_renameM]
          dsimp only [Expr.renameM, fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, dynOpQTbl, dynOpLen]
          simp only [liftExprLen, qFree, dynOpQTbl, tightExprLen, dynOpLen, Option.isSome,
            Bool.not_false, Bool.and_true, ↓reduceIte]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hLSI _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWI
        · rw [compVarCount_renameM]
          dsimp only [Expr.renameM]; simp only [exprVarCount, hSpV]
          refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hVSI _) _) _) _).trans ?_
          omega
        · rw [compSmallCtrlNodes_renameM]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSCSI _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [compLoopCtrlNodes_renameM]
          simp only [Nat.zero_add, Nat.add_zero]; exact hLCSI
      have hCmidH : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.handle ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle + 4200 ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp Cmid.handle =
            compQWeight routerQLenCapSharp R₀.handle ∧
          compVarCount Cmid.handle ≤ compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle + 140 ∧
          compSmallCtrlNodes Cmid.handle ≤ compSmallCtrlNodes R₀.handle + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle + 10 ∧
          compLoopCtrlNodes Cmid.handle = compLoopCtrlNodes R₀.handle := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          ReductionDsl.Expr.wkTop1, callAdaptR, liftCompLen, compQWeight,
          compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [liftCompLen_renameM]
          simp only [liftExprLen, qFree, tightExprLen]
          rw [qFree_renameM, qFree_renameM, hQFQ, hQFR, tightExprLen_renameM, tightExprLen_renameM]
          simp only [Bool.and_true, ↓reduceIte]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hLSH _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWH
        · rw [compVarCount_renameM]
          simp only [exprVarCount]
          rw [exprVarCount_renameM, exprVarCount_renameM]
          refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hVSH _) _) _) _).trans ?_
          omega
        · rw [compSmallCtrlNodes_renameM]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSCSH _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [compLoopCtrlNodes_renameM]
          simp only [Nat.zero_add, Nat.add_zero]; exact hLCSH
      have hCmidF : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
            (fun _ => none) (dynOpLen f8OpL) 200
            (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.finish ≤
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish + 400 ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp Cmid.finish =
            compQWeight routerQLenCapSharp R₀.finish ∧
          compVarCount Cmid.finish ≤ compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish + 20 ∧
          compSmallCtrlNodes Cmid.finish ≤ compSmallCtrlNodes R₀.finish + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish + 10 ∧
          compLoopCtrlNodes Cmid.finish = compLoopCtrlNodes R₀.finish := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          ReductionDsl.Expr.wkTop1, callAdaptR, liftCompLen, compQWeight,
          compVarCount, compSmallCtrlNodes, compLoopCtrlNodes]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [liftCompLen_renameM]
          dsimp only [Expr.renameM]
          simp only [liftExprLen, qFree, tightExprLen, Bool.true_and, ↓reduceIte]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hLSF _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQLenCapSharp]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWF
        · rw [compVarCount_renameM]
          dsimp only [Expr.renameM]; simp only [exprVarCount]
          refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hVSF _) _) _) _).trans ?_
          omega
        · rw [compSmallCtrlNodes_renameM]
          refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSCSF _) _) _) _) _) _) _) _).trans ?_
          omega
        · rw [compLoopCtrlNodes_renameM]
          simp only [Nat.zero_add, Nat.add_zero]; exact hLCSF
      have hB_L := hB.qfLen; have hB_Q := hB.qLen; have hB_V := hB.varC
      have hB_SC := hB.smallCtrl; have hB_SQ := hB.sqCount; have hB_LC := hB.loopCtrl
      dsimp only [substQueryRed, liftCompLen]
      refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_right (Nat.add_le_add_right hSubI _) _)
        (Nat.add_le_add_right (Nat.add_le_add_right hSubH _) _))
        (Nat.add_le_add_right (Nat.add_le_add_right hSubF _) _)) 400).trans ?_
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
      omega
    · dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      rw [hDef, TightAdviceFig8Core.compOpW_inlOpsC, TightAdviceFig8Core.compOpW_inlOpsC,
        TightAdviceFig8Core.compOpW_inlOpsC, TightAdviceFig8Core.compOpW_inlOpsC,
        TightAdviceFig8Core.compOpW_inlOpsC, TightAdviceFig8Core.compOpW_inlOpsC]
      have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
          f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
        funext o; rcases o with (p | (_ | _)) | _ <;> rfl
      rw [hopW]
      have hER : ∀ {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
          {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
          (Rx : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
            (fsaeadHeaderIface ℓ Pt) G Cd rIn aIn aOut out),
          let Ex := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) Rx
          compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Ex.init +
            compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Ex.handle +
            compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Ex.finish =
          compOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Rx.init +
            compOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Rx.handle +
            compOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Rx.finish := by
        intro _ _ _ _ _ _ _ Rx
        dsimp only [elimDynRed, compOpW, exprOpW, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1,
          ReductionDsl.Expr.v2, ReductionDsl.Expr.v3]
        rw [TightAdviceCore.compOpW_renameM, TightAdviceCore.compOpW_renameM, TightAdviceCore.compOpW_renameM,
          compOpW_elimDynComp_exact, compOpW_elimDynComp_exact, compOpW_elimDynComp_exact]
        omega
      rw [hER]
      have hEnvI : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
          (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envId1
            (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (a := .unit)) := by
        intro u v; cases v with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var .zero) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w => exact nomatch w
      have hEnvHF : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
          (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
            (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
            (a := Cmid.σ) (b := (fig8SmCodecDF ℓ Pt).Q) (r := routerStTy ℓ Pt)) := by
        intro u v; cases v with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w => cases w with
          | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var (.succ .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
          | succ w' => exact nomatch w'
      have hEnvF : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
          (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
          (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2
            (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
            (a := Cmid.σ) (b := .bool) (r := routerStTy ℓ Pt)) := by
        intro u v; cases v with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w => cases w with
          | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var (.succ .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
          | succ w' => exact nomatch w'
      have hSubI := TightAdviceMacro.compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvI
        (rExpr := liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])))
        (by rw [exprOpW_liftStaticE_exact]; rfl) Cmid.init
      have hSubH := TightAdviceMacro.compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvHF
        (rExpr := Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), (fig8SmCodecDF ℓ Pt).Q]) .zero))
        le_rfl Cmid.handle
      have hSubF := TightAdviceMacro.compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvF
        (rExpr := Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero))
        le_rfl Cmid.finish
      have hQMono : ∀ {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
            (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t),
          compQWeight (fun g => compOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam))
            (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g)) c ≤
          compQWeight routerQOpWCap c := by
        intro Γ t c; induction c with
        | ret _ | sample _ _ => exact le_rfl
        | query g _ => exact (hRtrWO g).1
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
            exact Nat.add_le_add ih1 ih2
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      have hQFW : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
          compOpW f8OpW (compilePureAuxComp M₀ c) ≤ compOpW ckaOpW c :=
        TightAdviceFig8Macros.compOpW_compilePureAuxComp_le M₀ f8OpW ckaOpW
          (TightAdviceFig8Macros.ckaOpMacro_opW hℓ defaultIdOf B0)
          (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl)
      have hWI := (le_of_eq (compOpW_liftStaticC_exact (compilePureAuxComp M₀ R₀.init))).trans (hQFW R₀.init)
      have hWH := (le_of_eq (compOpW_liftStaticC_exact (compilePureAuxComp M₀ R₀.handle))).trans (hQFW R₀.handle)
      have hWF := (le_of_eq (compOpW_liftStaticC_exact (compilePureAuxComp M₀ R₀.finish))).trans (hQFW R₀.finish)
      have hQWI : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap
            (liftStaticC (compilePureAuxComp M₀ R₀.init)) = compQWeight routerQOpWCap R₀.init :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.init)
      have hQWH : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap
            (liftStaticC (compilePureAuxComp M₀ R₀.handle)) = compQWeight routerQOpWCap R₀.handle :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.handle)
      have hQWF : compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap
            (liftStaticC (compilePureAuxComp M₀ R₀.finish)) = compQWeight routerQOpWCap R₀.finish :=
        (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans
          (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.finish)
      have hCmidWI : compOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Cmid.init ≤
          compOpW ckaOpW R₀.init ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.init =
            compQWeight routerQOpWCap R₀.init := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          ReductionDsl.Expr.wkTop1, callAdaptR, compOpW, exprOpW, compQWeight]
        refine ⟨?_, ?_⟩
        · rw [TightAdviceCore.compOpW_renameM, TightAdviceCore.exprOpW_renameM]
          dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, exprOpW, dynOpWExact]
          simp only [Nat.zero_add, Nat.add_zero]; exact hWI
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWI
      have hCmidWH : compOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Cmid.handle ≤
          compOpW ckaOpW R₀.handle ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.handle =
            compQWeight routerQOpWCap R₀.handle := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          ReductionDsl.Expr.wkTop1, callAdaptR, compOpW, exprOpW, compQWeight]
        refine ⟨?_, ?_⟩
        · rw [TightAdviceCore.compOpW_renameM, TightAdviceCore.exprOpW_renameM, TightAdviceCore.exprOpW_renameM,
            exprOpW_liftStaticE_exact, exprOpW_liftStaticE_exact]
          have hQW : exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
              (fig8AdaptQDF ℓ Pt C Dh encPt encT lam) = 0 := rfl
          have hRW : exprOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
              (fig8AdaptRDF ℓ Pt C Dh encPt encT lam) = 0 := rfl
          rw [hQW, hRW]; simp only [Nat.zero_add, Nat.add_zero]; exact hWH
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWH
      have hCmidWF : compOpW (dynOpWExact (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Cmid.finish ≤
          compOpW ckaOpW R₀.finish ∧
          compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.finish =
            compQWeight routerQOpWCap R₀.finish := by
        dsimp only [Cmid, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3,
          ReductionDsl.Expr.wkTop1, callAdaptR, compOpW, exprOpW, compQWeight]
        refine ⟨?_, ?_⟩
        · rw [TightAdviceCore.compOpW_renameM, TightAdviceCore.exprOpW_renameM, TightAdviceCore.exprOpW_renameM]
          dsimp only [exprOpW]; simp only [Nat.zero_add, Nat.add_zero]; exact hWF
        · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]
          simp only [Nat.zero_add, Nat.add_zero]; exact hQWF
      have hQI := hQMono Cmid.init; have hQH := hQMono Cmid.handle; have hQF := hQMono Cmid.finish
      have hB_W := hB.opW; have hB_QW := hB.qOpW
      dsimp only [substQueryRed, compOpW, exprOpW]
      simp only [Nat.add_zero]
      refine (Nat.add_le_add (Nat.add_le_add hSubI hSubH) hSubF).trans ?_
      simp only [Nat.mul_zero, Nat.add_zero]
      exact (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add hCmidWI.1 (hQI.trans (le_of_eq hCmidWI.2)))
        (Nat.add_le_add hCmidWH.1 (hQH.trans (le_of_eq hCmidWH.2))))
        (Nat.add_le_add hCmidWF.1 (hQF.trans (le_of_eq hCmidWF.2)))).trans (by omega)
    · rw [hDef]
      have hCmidOps : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
            (encT := encT) (lam := lam)) (liftStaticC (compilePureAuxComp M₀ c)) := fun c =>
        compOps_liftStaticC_smallHmac _
          (Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_compilePureAuxComp M₀
            (P := fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
              (encPt := encPt) (encT := encT) (lam := lam) o = true)
            (TightAdviceFig8Macros.exprOps_ckaOpMacro_smallHmac defaultIdOf B0)
            (fun s => by cases s <;> trivial)
            (fun g => by cases g <;> trivial) c)
      have hRedOps : ∀ {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
          {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
          (Rx : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
            (fsaeadHeaderIface ℓ Pt) G Cd rIn aIn aOut out),
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Rx.init →
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Rx.handle →
          CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) Rx.finish →
          RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
            (encPt := encPt) (encT := encT) (lam := lam) o = true)
            (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) Rx) := by
        intro _ _ _ _ _ _ _ Rx hI hH hF
        refine ⟨?_, ?_, ?_⟩
        · exact ⟨trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2
            ((compOps_elimDynComp_smallHmac_iff _).2 hI), by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
        · exact ⟨trivial, trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2
            ((compOps_elimDynComp_smallHmac_iff _).2 hH), by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
        · exact ⟨trivial, trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2
            ((compOps_elimDynComp_smallHmac_iff _).2 hF)⟩
      refine hRedOps _ ?_ ?_ ?_
      · dsimp only [substQueryRed]
        exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtrWO g).2)
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])))
          (fun _ v => by cases v with | zero => trivial | succ w => exact nomatch w)
          (by dsimp only [initRouterStExpr, liftStaticE, ExprOps]; repeat' constructor) Cmid.init
          ⟨by dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, ExprOps]; trivial,
           trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
           by dsimp only [CompOps, ExprOps]; repeat' constructor⟩,
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
      · dsimp only [substQueryRed]
        exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtrWO g).2)
          (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), (fig8SmCodecDF ℓ Pt).Q]) .zero))
          (fun _ v => by cases v with | zero => dsimp only [ExprOps]; trivial | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
          (by dsimp only [ExprOps]) Cmid.handle
          ⟨trivial, ⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2
              (exprOps_liftStaticE_smallHmac _ (by dsimp only [fig8AdaptQDF, Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptQ, ExprOps]; repeat' constructor))⟩,
           trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
           ⟨⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2
              (exprOps_liftStaticE_smallHmac _ (by dsimp only [fig8AdaptRDF, Computational.Proofs.SessionCostedFig8.BundlesAdapters.fig8AdaptR, ExprOps]; repeat' constructor))⟩,
            by dsimp only [CompOps, ExprOps]; repeat' constructor⟩⟩,
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
      · dsimp only [substQueryRed]
        exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp
          (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
          (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtrWO g).2)
          (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero))
          (fun _ v => by cases v with | zero => trivial | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
          (by dsimp only [ExprOps]) Cmid.finish
          ⟨trivial, by dsimp only [ckaDFToFig8AdaptersExt, ReductionDsl.Expr.wkTop1, CompOps, ExprOps]; repeat' constructor,
           trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
           by dsimp only [ckaDFToFig8AdaptersExt, ReductionDsl.Expr.wkTop1, CompOps, ExprOps]; repeat' constructor⟩,
          by dsimp only [CompOps, ExprOps]⟩
  · let R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
        (fsaeadHeaderIface ℓ Pt) (CryptoVerification.E2E.RAM.Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
        .unit .unit .bool .bool :=
      { σ := .unit
        init := .ret (.pair .unit .unit)
        handle := .ret (.pair (.inl .none) .unit)
        finish := .ret (.bool false) }
    have hDef : compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ = R_fb := by
      dsimp only [compileFsMultiDFAtomicExt]; split_ifs; rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      rw [hDef, liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
        liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]
      refine (liftCompLen_elimDynRed_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
        (encPt := encPt) (encT := encT) (lam := lam) (fun _ => 1100) R_fb).trans ?_
      dsimp only [R_fb, liftCompLen]
      simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
    · dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      rw [hDef, TightAdviceFig8Core.compOpW_inlOpsC, TightAdviceFig8Core.compOpW_inlOpsC,
        TightAdviceFig8Core.compOpW_inlOpsC, TightAdviceFig8Core.compOpW_inlOpsC,
        TightAdviceFig8Core.compOpW_inlOpsC, TightAdviceFig8Core.compOpW_inlOpsC]
      have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
          f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
        funext o; rcases o with (p | (_ | _)) | _ <;> rfl
      rw [hopW]
      dsimp only [elimDynRed, R_fb, compOpW, exprOpW]
      rw [TightAdviceCore.compOpW_renameM, TightAdviceCore.compOpW_renameM, TightAdviceCore.compOpW_renameM,
        compOpW_elimDynComp_exact, compOpW_elimDynComp_exact, compOpW_elimDynComp_exact]
      dsimp only [compOpW, exprOpW]; exact Nat.zero_le _
    · rw [hDef]
      refine ⟨?_, ?_, ?_⟩
      · exact ⟨trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2
          ((compOps_elimDynComp_smallHmac_iff _).2 (by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor)),
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
      · exact ⟨trivial, trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2
          ((compOps_elimDynComp_smallHmac_iff _).2 (by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor)),
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
      · exact ⟨trivial, trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2
          ((compOps_elimDynComp_smallHmac_iff _).2 (by dsimp only [R_fb, CompOps, ExprOps]))⟩

end SharpMultiFsTransfer

end Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter
