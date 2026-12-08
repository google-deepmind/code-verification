/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import compileFsMulti{,DF}AtomicExt / dummyFsStage2AtomicProgExt appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros  -- proof-setup: allow-public-import ckaQOp / ckaTOpL / ckaOpL / ckaOpW / ckaSampL / ckaVarC appear in exported theorems
public import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core  -- proof-setup: allow-public-import qfCompLen / compSmallCtrlNodes / compLoopCtrlNodes appear in exported theorems
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire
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
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceSharp
import Computational.Proofs.WordRAM.Session.TightAdviceWeight

/-!
# Tight Multi-FS Router Macro Bounds & Transfers (`TightAdviceRouterMacros`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Proves sharp `qFree`-aware length bounds, `compOpW` bounds, and small-HMAC `CompOps` bounds on
`routerQueryMacroExt` across all 6 `FSHdrTag`s, and exports unified tight/sharp transfers for
`compileFsMulti{,DF}AtomicExt`, `dummyFsStage2AtomicProgExt`, and `dummyFig8Sm{,DF}Red`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag prngSMCodec prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicBaseUnif AtomicPureOp B BV256 Comp CostedReduction Expr FSAEADTag
  GameCodec IdKey Iface OTCCATag Ops PlainT PtT Sig Ty U32 U64 Var atomicFig8Ops atomicFsOps
  atomicSessionOps atomicSig bits coinOnlyBaseIface derivedMsgKeysT fig8PubAdT fsRecvStT fsRrT
  fsSendStT fig8SmCodec fig8SmCodecDF fsaeadHeaderIface lctT lpubT slotAdT
  slotOtccaTargetIface wireSaltCtT wireSignalHdrT)
open SessionPrim (sessPrimSpec)
open CryptoGames.PRG.Costed (prgOps)
open CryptoGames.OTCCA.Costed (otccaOps)

namespace Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros

open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy multiMacroBundle
  prgZeroMacroBundle slotSwMacroBundle swBaseTy)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1 compilePureComp
  compilePureExpr)
open Computational.Proofs.ReductionDsl.FsAtomicOps (chainGenExpr clampedProtoSignalCodec
  eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr
  eqWireSignalHdrExpr fitPlainExpr idKeyLitExpr lHeaderExpr lPubOfExpr
  optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp
  sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb)
open Computational.Proofs.ReductionDsl.OpQuerySess (fig8Tbl fsTbl sessTblL)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  callAdaptR compilePureAuxComp)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow fSortCKA)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fig8AdaptQ fig8AdaptQDF fig8AdaptR
  fig8AdaptRDF)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (callBinaryComp emptySaltSlotAtomExpr
  exprWk1 fsMultiPureAuxBundle fsMultiSampMacro fsaeadMultiAtomicIface hybSessStTy initRouterStExpr
  liftEnvMk3 liftFsExpr mapRrWithPubExpr realCrStep routerStTy saltSlotStAtomTy slotCrStep
  slotSessStTy substExpr substNoQueryComp substQueryComp substQueryRed toFsTag)
open Computational.Proofs.SessionCostedHalt (dummyFig8SmDFRed dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdOf dynExtOps dynIdKeyE
  dynPartyIdKeyE elimDynComp elimDynExpr elimDynRed liftStaticC liftStaticE pureOpLiftFig8
  pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt ckaDFToFig8AdaptersExt ckaToFig8AdaptersExt
  compileFsMultiAtomicExt compileFsMultiDFAtomicExt compilePureAuxRedLift
  dummyFsStage2AtomicProgExt ensureSessInitExt fig8SplitInExt
  hybOpMacroExt initHybSessStExprExt initRealSessCompExt initSlotSessCompExt liftBaseSampExt
  liftFsCoinCompExt liftFsExprExt liftFsSlotCompExt liftNoQuerySlotCompExt liftSlotHybStepExt
  liftStaticRed multiMacroBundleExt prgZeroMacroBundleExt realChStepExt
  realCsStepExt realDlStepExt realIjStepExt realTrStepExt routerQueryMacroExt runLazyPubSessExt
  slotChStepExt slotCsStepExt slotDlStepExt slotIjStepExt slotOtccaImplExt slotSwMacroBundleExt
  slotTrStepExt swOpMacroExt)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps ptStbl withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (fig8SmallHmacOpB)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (compOpW_elimDynComp_le compOpW_renameM
  dynOpLen dynOpW exprOpW_elimDynExpr_le exprOpW_mono exprOpW_renameM
  isCompMFTbl0Op liftCompLen liftExprLen liftExprLen_of_qFree pureOpLenTight pureOpWTight
  sessOpLenTight sessOpWTight tightExprLen tightExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (SmallEnvMap compCtrlNodes
  compOpW_substQueryComp_le compQWeight compSQWeight compVarCount compVarCount_compilePureAuxComp
  compVarCount_renameM dynOpQL dynOpQTbl dynTagQL exprVarCount exprVarCount_renameM
  liftCompLen_elimDynComp_le liftCompLen_mono liftCompLen_renameM
  liftCompLen_substNoQueryComp_le liftExprLen_elimDynExpr_le liftExprLen_mono liftExprLen_renameM
  liftExprLen_substExpr_le qFree_renameM qFree_substExpr smallEnvMap_envId1 smallEnvMap_liftEnv1
  smallEnvMap_liftEnvFold smallEnvMap_liftEnvFst smallEnvMap_liftEnvMk3 smallEnvMap_liftEnvPred2)
open Computational.Proofs.WordRAM.Session.TightAdviceSharp (sessBaseTagLenSharp
  sessGrpTagLenSharp sessSymTagLenSharp)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (compCtrlNodes_eq_small_add_loop
  compLoopCtrlNodes compLoopCtrlNodes_compilePureAuxComp compLoopCtrlNodes_renameM compOpW_inlOpsC
  compSmallCtrlNodes compSmallCtrlNodes_compilePureAuxComp compSmallCtrlNodes_renameM
  exprQFree exprQFree_renameM liftCompLen_compilePureAuxComp_le_qf liftCompLen_substQueryComp_sharp
  qfCompLen qfExprLen qfExprLen_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Macros (ckaOpL ckaOpMacro_liftLen
  ckaOpMacro_opW ckaOpMacro_qFree ckaOpMacro_tightLen ckaOpMacro_varCount ckaOpW ckaQOp ckaSampL
  ckaTOpL ckaVarC compOpW_compilePureAuxComp_le exprOps_ckaOpMacro_smallHmac f8OpL f8OpQL f8OpW
  f8Tbl f8WithChalLen liftCompLen_fig8ToSessOps)

/-! ## §1. `PureMacroBundle` `qFree`-Aware Transfers & Ext-Lift Structural Lemmas -/

section ExtHelpers

private theorem qFree_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (tbl : OpQTbl O₂ T')
    (qOp : O₁.Op → Bool) (hOp : ∀ o, qOp o = true → qFree tbl (M.opMacro o) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprQFree qOp e = true → qFree tbl (compilePureExpr M e) = true := by
  intro _ _ e; induction e with
  | op o _ ih =>
    intro h; obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
    dsimp only [compilePureExpr, ReductionDsl.Expr.wkTop1, qFree]
    rw [qFree_renameM, hOp o ho, ih ha]; rfl
  | _ => intro h; simp only [compilePureExpr, exprQFree, qFree, Bool.and_eq_true] at h ⊢; try tauto

private theorem tightExprLen_compilePureExpr_le_of_qFree {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opL : O₂.Op → ℕ)
    (qOp : O₁.Op → Bool) (tOpL : O₁.Op → ℕ)
    (htOp : ∀ o, qOp o = true → tightExprLen opL (M.opMacro o) + 6 ≤ tOpL o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprQFree qOp e = true → tightExprLen opL (compilePureExpr M e) ≤ tightExprLen tOpL e := by
  intro _ _ e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; exact le_rfl
  | op o _ ih =>
    intro h; obtain ⟨ho, ha⟩ := Bool.and_eq_true_iff.mp h
    have := ih ha; have := htOp o ho
    dsimp only [compilePureExpr, ReductionDsl.Expr.wkTop1, tightExprLen]
    rw [tightExprLen_renameM]; omega
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    intro h; have := ih h; dsimp only [compilePureExpr, tightExprLen]; omega
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2 | pair _ _ i1 i2
  | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2
  | mapB _ _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2 =>
    intro h; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have := i1 h1; have := i2 h2; dsimp only [compilePureExpr, tightExprLen]; omega
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3
  | foldrB _ _ _ _ i1 i2 i3 | tset _ _ _ i1 i2 i3 =>
    intro h; obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
    have := i1 h1; have := i2 h2; have := i3 h3; dsimp only [compilePureExpr, tightExprLen]; omega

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
  intro _ _ e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o a iha =>
    conv_rhs => unfold qfExprLen
    split_ifs with hq
    · rw [liftExprLen_of_qFree _ _ _ _ (qFree_compilePureExpr M tbl qOp hqOp (.op o a) hq)]
      exact tightExprLen_compilePureExpr_le_of_qFree M opL qOp tOpL htOp (.op o a) hq
    · have := hmOp o; dsimp only [compilePureExpr, ReductionDsl.Expr.wkTop1]
      rw [TightAdviceMacro.liftExprLen_letE, liftExprLen_renameM]; omega
  | _ =>
    conv_rhs => unfold qfExprLen
    split_ifs with hq
    · rw [liftExprLen_of_qFree _ _ _ _ (qFree_compilePureExpr M tbl qOp hqOp _ hq)]
      exact tightExprLen_compilePureExpr_le_of_qFree M opL qOp tOpL htOp _ hq
    · dsimp only [compilePureExpr]
      conv_lhs => unfold liftExprLen
      split_ifs with h2
      · simp only [qFree, Bool.and_eq_true] at h2
        simp only [tightExprLen]
        simp_all only [liftExprLen_of_qFree]; omega
      · dsimp only [ReductionDsl.MacroLift.mapTy]; omega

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
        qfCompLen qOp tOpL mOpL sW qW c := by
  intro _ _ c
  have hE := fun {Γ' t'} (e : Expr O₁ Γ' t') =>
    liftExprLen_compilePureExpr_le_qf M tbl opL (fun g => qL (.inl g)) qOp tOpL mOpL hqOp htOp hmOp e
  induction c with
  | ret e => exact hE e
  | bind _ _ _ _ => dsimp only [compilePureComp, liftCompLen, qfCompLen]; omega
  | sample s e =>
    have := hE e; have := hsW s; dsimp only [compilePureComp, compWkTop1, liftCompLen, qfCompLen]
    rw [liftCompLen_renameM]; omega
  | query g e =>
    have := hE e; have := hqW g; dsimp only [compilePureComp, compWkTop1, liftCompLen, qfCompLen]
    rw [liftCompLen_renameM]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
    have := hE b; dsimp only [compilePureComp, liftCompLen, qfCompLen]
    cases hq : exprQFree qOp b with
    | true => rw [qFree_compilePureExpr M tbl qOp hqOp b hq]; simp only [↓reduceIte]; omega
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
    have := hE l; have := hE mk; dsimp only [compilePureComp, liftCompLen, qfCompLen]
    cases hql : exprQFree qOp l <;> cases hqm : exprQFree qOp mk
    · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
    · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]; split_ifs <;> omega
    · simp only [Bool.false_eq_true, Bool.and_false, ↓reduceIte]; split_ifs <;> omega
    · rw [qFree_compilePureExpr M tbl qOp hqOp l hql, qFree_compilePureExpr M tbl qOp hqOp mk hqm]
      simp only [Bool.and_self, ↓reduceIte]; omega

@[simp] private theorem exprOpW_liftStaticE {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} (opW : (dynExtOps O).Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      exprOpW opW (liftStaticE e) = exprOpW (fun o => opW (.inl o)) e := by
  intro _ _ e; induction e <;> simp only [liftStaticE, exprOpW, *]

@[simp] private theorem exprVarCount_liftStaticE {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      exprVarCount (liftStaticE e) = exprVarCount e := by
  intro _ _ e; induction e <;> simp only [liftStaticE, exprVarCount, *]

@[simp] private theorem compVarCount_liftStaticC {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compVarCount (liftStaticC c) = compVarCount c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compVarCount, exprVarCount_liftStaticE, *]

private theorem compOpW_liftStaticC {ℓ : ℕ} {Pt : Type}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (opW : (dynExtOps O).Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compOpW opW (liftStaticC c) = compOpW (fun o => opW (.inl o)) c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compOpW, exprOpW_liftStaticE, *]

private theorem compQWeight_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (w : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compQWeight w (liftStaticC c) = compQWeight w c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compQWeight, *]

private theorem compSmallCtrlNodes_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compSmallCtrlNodes (liftStaticC c) = compSmallCtrlNodes c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compSmallCtrlNodes, *]

private theorem compLoopCtrlNodes_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compLoopCtrlNodes (liftStaticC c) = compLoopCtrlNodes c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compLoopCtrlNodes, *]

private theorem exprOps_liftStaticE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {P : O.Op → Prop} {Q : (dynExtOps O).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      ExprOps P e → ExprOps Q (liftStaticE e) := by
  intro _ _ e; induction e with
  | op o _ ih => intro ⟨ho, ha⟩; exact ⟨hPQ o ho, ih ha⟩
  | _ => intro h; simp only [liftStaticE, ExprOps] at h ⊢; try tauto

private theorem compOps_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {P : O.Op → Prop} {Q : (dynExtOps O).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      CompOps P c → CompOps Q (liftStaticC c) := by
  intro _ _ c; induction c with
  | ret e | sample _ e | query _ e => exact exprOps_liftStaticE hPQ e
  | _ =>
    intro h; simp only [liftStaticC, CompOps] at h ⊢
    try (refine ⟨?_, ?_⟩ <;> first | exact exprOps_liftStaticE hPQ _ (by tauto) | tauto)
    try (refine ⟨?_, ?_, ?_⟩ <;> first | exact exprOps_liftStaticE hPQ _ (by tauto) | tauto)

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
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

private def fsOpWS (ℓ : ℕ) : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl p => pureOpWTight ℓ p
  | .inr _ => 0

private def fsOpWSExt (ℓ : ℕ) : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsOpWS ℓ o
  | .inr (.idKey _) => 0
  | .inr (.lIds66 _) => 332

omit [DecidableEq Pt] [Zero Pt] in
private theorem fsOpWSExt_eq_dynOpW :
    (fsOpWSExt (Pt := Pt) (C := C) (encT := encT) ℓ) =
      dynOpW (fsOpWS (Pt := Pt) (C := C) (encT := encT) ℓ) := by
  funext o; rcases o with o | (_ | _) <;> rfl

private def fsOpQLS {ι' : Type} {T' : OracleSpec ι'} {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (g : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) : ℕ :=
  match g.1 with
  | .inl _ => 1100
  | .inr (.inl _) => 200
  | .inr (.inr o) => sessSymTagLenSharp o

private def fsSmallHmacOp : (atomicFsOps ℓ Pt C encT).Op → Prop
  | .inr (.inr (.hmacSha256Op w)) => w.1 < 2 ^ 32
  | _ => True

private def fsSmallHmacOpExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → Prop
  | .inl o => fsSmallHmacOp o
  | .inr _ => True

private def fig8SmallHmacOpExt : (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)).Op → Prop
  | .inl o => fig8SmallHmacOpB o = true
  | .inr _ => True

omit [DecidableEq Pt] [Zero Pt] in
private theorem qFree_fsExt_eq {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t),
      qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) e =
        exprQFree (fsQOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) e := by
  intro _ _ e; induction e with
  | op o _ ih => dsimp only [qFree, exprQFree]; rw [ih]; rcases o with (p | (⟨⟩ | o)) | (_ | _) <;> rfl
  | _ => simp only [qFree, exprQFree, *]

omit [DecidableEq Pt] [Zero Pt] in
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
    · change (if (!false && qFree _ a) = true then tightExprLen _ a + pureOpLenTight p
        else liftExprLen _ _ _ a + pureOpLenTight p + 12) =
        (if (true && exprQFree _ a) = true then tightExprLen _ a + pureOpLenTight p
        else qfExprLen _ _ _ a + (pureOpLenTight p + 6) + 6)
      rw [hq, ih]; simp only [Bool.not_false]; split_ifs <;> omega
    · change (if (!true && qFree _ a) = true then tightExprLen _ a + 0
        else liftExprLen _ _ _ a + 200 + 24) =
        (if (false && exprQFree _ a) = true then tightExprLen _ a + 0
        else qfExprLen _ _ _ a + 218 + 6)
      rw [hq, ih]; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · change (if (!true && qFree _ a) = true then tightExprLen _ a + 0
        else liftExprLen _ _ _ a + sessSymTagLenSharp o + 24) =
        (if (false && exprQFree _ a) = true then tightExprLen _ a + 0
        else qfExprLen _ _ _ a + (sessSymTagLenSharp o + 18) + 6)
      rw [hq, ih]; simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
    · change (if (!false && qFree _ a) = true then tightExprLen _ a + 21
        else liftExprLen _ _ _ a + 21 + 12) =
        (if (true && exprQFree _ a) = true then tightExprLen _ a + 21
        else qfExprLen _ _ _ a + 27 + 6)
      rw [hq, ih]; simp only [Bool.not_false]
    · change (if (!false && qFree _ a) = true then tightExprLen _ a + 336
        else liftExprLen _ _ _ a + 336 + 12) =
        (if (true && exprQFree _ a) = true then tightExprLen _ a + 336
        else qfExprLen _ _ _ a + 342 + 6)
      rw [hq, ih]; simp only [Bool.not_false]
  | _ => unfold liftExprLen qfExprLen; dsimp only; simp only [qFree_fsExt_eq pe, *]

omit [DecidableEq Pt] [Zero Pt] in
private theorem exprQFree_liftStaticE_fs :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      exprQFree (fsQOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (liftStaticE e) =
        exprQFree (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) e := by
  intro _ _ e; induction e <;> simp only [liftStaticE, exprQFree, fsQOpExt, *]

omit [DecidableEq Pt] [Zero Pt] in
private theorem tightExprLen_liftStaticE_fs :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      tightExprLen (dynOpLen fsOpLenS) (liftStaticE e) = tightExprLen fsOpLenS e := by
  intro _ _ e; induction e <;> simp only [liftStaticE, tightExprLen, dynOpLen, *]

omit [DecidableEq Pt] [Zero Pt] in
private theorem qfExprLen_liftStaticE_fs
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    qfExprLen (fsQOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (dynOpLen fsOpLenS) fsMOpLExt
        (liftStaticE e) =
      qfExprLen (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) fsOpLenS fsMOpL e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    simp only [liftStaticE, qfExprLen, exprQFree, tightExprLen, exprQFree_liftStaticE_fs,
      tightExprLen_liftStaticE_fs, ih]
    rcases o with p | (⟨⟩ | o) <;>
      (dsimp only [fsQOpExt, fsQOp, dynOpLen, fsOpLenS, fsMOpLExt, fsMOpL]; split_ifs <;> rfl)
  | _ =>
    dsimp only [liftStaticE]
    conv_lhs => unfold qfExprLen
    conv_rhs => unfold qfExprLen
    simp only [exprQFree, tightExprLen, exprQFree_liftStaticE_fs, tightExprLen_liftStaticE_fs, *]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

private theorem exprOps_liftFsExprExt {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t)
    (h : ExprOps fsSmallHmacOpExt e) :
    ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam)) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih =>
    rcases o with (p | (⟨⟩ | s)) | (_ | _)
    · exact ⟨rfl, ih h.2⟩
    · exact ⟨rfl, ih h.2⟩
    · refine ⟨?_, ih h.2⟩; cases s with | hmacSha256Op _ => exact decide_eq_true h.1 | _ => rfl
    · exact ⟨trivial, ih h.2⟩
    · exact ⟨trivial, ih h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2 | pair _ _ i1 i2
  | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2
  | mapB _ _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3 | foldrB _ _ _ _ i1 i2 i3
  | tset _ _ _ i1 i2 i3 => exact ⟨i1 h.1, i2 h.2.1, i3 h.2.2⟩

private theorem compOps_liftFsCoinCompExt [SampleableType Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t)
    (h : CompOps fsSmallHmacOpExt c) :
    CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam)) (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) := by
  induction c with
  | ret e => exact exprOps_liftFsExprExt e h
  | sample s e =>
    cases s with
    | bool | index _ => exact exprOps_liftFsExprExt e h
    | base b => cases b <;> exact exprOps_liftFsExprExt e h
  | query g _ => exact nomatch g
  | bind _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 => exact ⟨exprOps_liftFsExprExt b h.1, i1 h.2.1, i2 h.2.2⟩
  | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 => exact ⟨exprOps_liftFsExprExt e h.1, i1 h.2⟩
  | consumeFirstM _ l _ mk i1 => exact ⟨exprOps_liftFsExprExt l h.1, i1 h.2.1, exprOps_liftFsExprExt mk h.2.2⟩
  | foldM _ l z _ i1 => exact ⟨exprOps_liftFsExprExt l h.1, exprOps_liftFsExprExt z h.2.1, i1 h.2.2⟩

private theorem compOps_liftFsSlotCompExt [SampleableType Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (h : CompOps fsSmallHmacOpExt c) :
    CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam)) (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) := by
  induction c with
  | ret e | sample _ e | query _ e => exact exprOps_liftFsExprExt e h
  | bind _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 => exact ⟨exprOps_liftFsExprExt b h.1, i1 h.2.1, i2 h.2.2⟩
  | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 => exact ⟨exprOps_liftFsExprExt e h.1, i1 h.2⟩
  | consumeFirstM _ l _ mk i1 => exact ⟨exprOps_liftFsExprExt l h.1, i1 h.2.1, exprOps_liftFsExprExt mk h.2.2⟩
  | foldM _ l z _ i1 => exact ⟨exprOps_liftFsExprExt l h.1, exprOps_liftFsExprExt z h.2.1, i1 h.2.2⟩

private theorem compOps_liftNoQuerySlotCompExt [SampleableType Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (h : CompOps fsSmallHmacOpExt c) :
    CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam)) (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) := by
  induction c with
  | ret e => exact exprOps_liftFsExprExt e h
  | sample s e =>
    cases s with
    | bool | index _ => exact exprOps_liftFsExprExt e h
    | base b => cases b <;> exact exprOps_liftFsExprExt e h
  | query g _ => cases g <;> trivial
  | bind _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 => exact ⟨exprOps_liftFsExprExt b h.1, i1 h.2.1, i2 h.2.2⟩
  | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 => exact ⟨exprOps_liftFsExprExt e h.1, i1 h.2⟩
  | consumeFirstM _ l _ mk i1 => exact ⟨exprOps_liftFsExprExt l h.1, i1 h.2.1, exprOps_liftFsExprExt mk h.2.2⟩
  | foldM _ l z _ i1 => exact ⟨exprOps_liftFsExprExt l h.1, exprOps_liftFsExprExt z h.2.1, i1 h.2.2⟩

private theorem exprOps_elimDynExpr_smallHmac
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t)
    (h : ExprOps fig8SmallHmacOpExt e) :
    ExprOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true)
      (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e) := by
  induction e with
  | op o _ ih =>
    rcases o with o | (isB | odd)
    · exact ⟨h.1, ih h.2⟩
    · cases isB <;> exact ⟨ih h.2, trivial⟩
    · cases odd <;> exact ⟨ih h.2, ⟨rfl, ⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩⟩
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2 | pair _ _ i1 i2
  | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2
  | mapB _ _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3 | foldrB _ _ _ _ i1 i2 i3
  | tset _ _ _ i1 i2 i3 => exact ⟨i1 h.1, i2 h.2.1, i3 h.2.2⟩

private theorem compOps_elimDynComp_smallHmac {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t)
    (h : CompOps fig8SmallHmacOpExt c) :
    CompOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true)
      (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) := by
  induction c with
  | ret e | sample _ e | query _ e => exact exprOps_elimDynExpr_smallHmac e h
  | bind _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 => exact ⟨exprOps_elimDynExpr_smallHmac b h.1, i1 h.2.1, i2 h.2.2⟩
  | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 => exact ⟨exprOps_elimDynExpr_smallHmac e h.1, i1 h.2⟩
  | consumeFirstM _ l _ mk i1 => exact ⟨exprOps_elimDynExpr_smallHmac l h.1, i1 h.2.1, exprOps_elimDynExpr_smallHmac mk h.2.2⟩
  | foldM _ l z _ i1 => exact ⟨exprOps_elimDynExpr_smallHmac l h.1, exprOps_elimDynExpr_smallHmac z h.2.1, i1 h.2.2⟩

private theorem qFree_liftStaticE_f8 {ιW : Type} {W : OracleSpec ιW} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      qFree (dynOpQTbl (f8Tbl (W := W))) (liftStaticE e) = qFree (f8Tbl (W := W)) e := by
  intro _ _ e; induction e with
  | op _ _ ih => dsimp only [liftStaticE, qFree, dynOpQTbl]; rw [Option.isSome_map, ih]
  | _ => simp only [liftStaticE, qFree, *]

private theorem tightExprLen_liftStaticE_f8 :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      tightExprLen (dynOpLen f8OpL) (liftStaticE e) = tightExprLen f8OpL e := by
  intro _ _ e; induction e <;> simp only [liftStaticE, tightExprLen, dynOpLen, *]

private theorem liftExprLen_liftStaticE_f8 {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
        (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W))) (liftStaticE e) =
      liftExprLen (f8Tbl (W := W)) f8OpL (f8OpQL (W := W)) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    simp only [liftStaticE, liftExprLen, qFree, tightExprLen, qFree_liftStaticE_f8,
      tightExprLen_liftStaticE_f8, ih]
    have hmap : (dynOpQTbl (f8Tbl (W := W)) (.inl o)).isSome = (f8Tbl (W := W) o).isSome := by
      dsimp only [dynOpQTbl]; exact Option.isSome_map
    by_cases hs : (f8Tbl (W := W) o).isSome = true
    · have hs' : (dynOpQTbl (f8Tbl (W := W)) (.inl o)).isSome = true := hmap.trans hs
      simp only [hs, hs', ↓reduceDIte, dynOpQL, dynOpLen]
    · have hf : (f8Tbl (W := W) o).isSome = false := Bool.eq_false_iff.mpr hs
      have hf' : (dynOpQTbl (f8Tbl (W := W)) (.inl o)).isSome = false := hmap.trans hf
      simp only [hf, hf', Bool.false_eq_true, ↓reduceDIte, dynOpLen]
  | _ =>
    dsimp only [liftStaticE]
    conv_lhs => unfold liftExprLen
    conv_rhs => unfold liftExprLen
    simp only [qFree, tightExprLen, qFree_liftStaticE_f8, tightExprLen_liftStaticE_f8, *]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

private theorem liftCompLen_liftStaticC_f8 {ι ιW : Type} {T : OracleSpec.{0, 0} ι} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) T) (E : TEmbed T (unifSpec + (sessPrimSpec ℓ Pt + W)))
    (stbl : SampQTbl I (unifSpec + (sessPrimSpec ℓ Pt + W))) (sL : ℕ)
    (qL : (withOpQ I E (f8Tbl (W := W)) stbl).Tag → ℕ)
    (hqOp : ∀ g, qL (.inl g) = f8OpQL (W := W) g) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I Γ t),
      liftCompLen I E (dynOpQTbl (f8Tbl (W := W))) stbl (dynOpLen f8OpL) sL
          (dynTagQL I E (f8Tbl (W := W)) stbl qL) (liftStaticC c) =
        liftCompLen I E (f8Tbl (W := W)) stbl f8OpL sL qL c := by
  have h1 : (fun g => dynTagQL I E (f8Tbl (W := W)) stbl qL (.inl g)) =
      dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)) := funext fun ⟨o, h⟩ => by
    cases o with
    | inl o => dsimp only [dynTagQL, dynOpQL]; exact hqOp _
    | inr o => exact nomatch h
  have h2 : (fun g => qL (.inl g)) = f8OpQL (W := W) := funext hqOp
  intro _ _ c; induction c with
  | bind _ _ i1 i2 => dsimp only [liftStaticC, liftCompLen]; rw [i1, i2]
  | sample s _ =>
    dsimp only [liftStaticC, liftCompLen]; rw [h1, h2, qFree_liftStaticE_f8, liftExprLen_liftStaticE_f8]
    by_cases hs : (stbl s).isSome = true
    · simp only [hs, ↓reduceDIte, dynTagQL]
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceDIte]
  | _ =>
    dsimp only [liftStaticC, liftCompLen]
    rw [h1, h2]
    simp only [qFree_liftStaticE_f8, liftExprLen_liftStaticE_f8, dynTagQL, *]

private theorem qFree_liftFsExprExt {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    qFree (dynOpQTbl (f8Tbl (W := W))) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) e := by
  induction e with
  | op o _ ih => rcases o with (p | (⟨⟩ | o)) | (_ | _) <;> (dsimp only [liftFsExprExt, qFree]; erw [ih]; rfl)
  | _ => simp only [liftFsExprExt, qFree, *]

private theorem tightExprLen_liftFsExprExt
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    tightExprLen (dynOpLen f8OpL) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      tightExprLen (dynOpLen fsOpLenS) e := by
  induction e with
  | op o _ ih => rcases o with (p | (⟨⟩ | o)) | (_ | _) <;> (dsimp only [liftFsExprExt, tightExprLen]; erw [ih]; rfl)
  | _ => simp only [liftFsExprExt, tightExprLen, *]

private theorem liftExprLen_liftFsExprExt {ιW : Type} {W : OracleSpec ιW}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    liftExprLen (dynOpQTbl (f8Tbl (W := W))) (dynOpLen f8OpL)
        (dynOpQL (f8Tbl (W := W)) (f8OpQL (W := W)))
        (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT))
        (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT) fsOpQLS) e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    have hq := qFree_liftFsExprExt (W := W) (Dh := Dh) (encPt := encPt) (lam := lam) a
    have ht := tightExprLen_liftFsExprExt (Dh := Dh) (encPt := encPt) (lam := lam) a
    rcases o with (p | (⟨⟩ | o)) | (_ | _)
    · dsimp only [liftFsExprExt, liftExprLen, qFree, tightExprLen, dynOpQTbl, f8Tbl, fig8Tbl, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none', Option.map, Option.isSome,
        dynOpLen, f8OpL, fsOpLenS]
      simp only [Bool.false_eq_true, ↓reduceDIte]
      exact ite_congr (by erw [hq]; rfl) (fun _ => by erw [ht]) (fun _ => by erw [ih]; rfl)
    · dsimp only [liftFsExprExt, liftExprLen, qFree, tightExprLen, dynOpQTbl, f8Tbl, fig8Tbl, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl, Option.map, Option.isSome,
        dynOpLen, dynOpQL, f8OpL, fsOpLenS, f8OpQL, fsOpQLS]
      simp only [↓reduceDIte]
      exact ite_congr (by erw [hq]; rfl) (fun _ => by erw [ht]) (fun _ => by erw [ih]; rfl)
    · dsimp only [liftFsExprExt, liftExprLen, qFree, tightExprLen, dynOpQTbl, f8Tbl, fig8Tbl, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.symTbl, Option.map, Option.isSome,
        dynOpLen, dynOpQL, f8OpL, fsOpLenS, f8OpQL, fsOpQLS]
      simp only [↓reduceDIte]
      exact ite_congr (by erw [hq]; rfl) (fun _ => by erw [ht]) (fun _ => by erw [ih]; rfl)
    · dsimp only [liftFsExprExt, liftExprLen, qFree, tightExprLen, dynOpQTbl, Option.isSome, dynOpLen]
      simp only [Bool.false_eq_true, ↓reduceDIte]
      exact ite_congr (by erw [hq]) (fun _ => by erw [ht]) (fun _ => by erw [ih])
    · dsimp only [liftFsExprExt, liftExprLen, qFree, tightExprLen, dynOpQTbl, Option.isSome, dynOpLen]
      simp only [Bool.false_eq_true, ↓reduceDIte]
      exact ite_congr (by erw [hq]) (fun _ => by erw [ht]) (fun _ => by erw [ih])
  | _ =>
    dsimp only [liftFsExprExt]
    conv_lhs => unfold liftExprLen
    conv_rhs => unfold liftExprLen
    simp only [qFree, tightExprLen, qFree_liftFsExprExt, tightExprLen_liftFsExprExt, *]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

private theorem exprOpW_liftFsExprExt
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))) (liftFsExprExt ℓ Pt C Dh encPt encT lam e) =
      exprOpW (dynOpW (fsOpWS ℓ)) e := by
  induction e with
  | op o _ ih => rcases o with (p | (⟨⟩ | o)) | (_ | _) <;> (dsimp only [liftFsExprExt, exprOpW]; erw [ih]; rfl)
  | _ => simp only [liftFsExprExt, exprOpW, *]

private theorem exprVarCount_liftFsExprExt
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t) :
    exprVarCount (liftFsExprExt ℓ Pt C Dh encPt encT lam e) = exprVarCount e := by
  induction e with
  | op o _ ih => rcases o with _ | (_ | _) <;> exact ih
  | _ => simp only [liftFsExprExt, exprVarCount, *]

private theorem dynTagQL_f8WithChalLen_inl [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (chalLen : I.Tag → ℕ) :
    (fun g => dynTagQL (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (f8Tbl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (W := W))
      (ptStbl ℓ Pt W I) (f8WithChalLen I chalLen) (.inl g)) =
    dynOpQL (f8Tbl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (W := W))
      (f8OpQL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (W := W)) := rfl

private theorem liftCompLen_liftFsCoinCompExt [SampleableType Pt]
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
            | .inr (.inr g₀) => nomatch g₀) c := by
  intro _ _ c; induction c with
  | sample s e =>
    have h1 := dynTagQL_f8WithChalLen_inl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (W := FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) chalLen
    rcases s with _ | _ | b
    · dsimp only [liftFsCoinCompExt, liftBaseSampExt, liftCompLen]; rw [h1]
      dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
      rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]
    · dsimp only [liftFsCoinCompExt, liftBaseSampExt, liftCompLen]; rw [h1]
      dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
      rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]
    · cases b <;> {
        dsimp only [liftFsCoinCompExt, liftBaseSampExt, liftCompLen]; rw [h1]
        dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
        rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e] }
  | query g _ => exact nomatch g
  | _ => simp only [liftFsCoinCompExt, liftCompLen, dynTagQL_f8WithChalLen_inl, qFree_liftFsExprExt, liftExprLen_liftFsExprExt, *]

private theorem compOpW_liftFsCoinCompExt [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))) (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c) =
      compOpW (dynOpW (fsOpWS ℓ)) c := by
  intro _ _ c; induction c with
  | sample s _ => rcases s with _ | _ | b <;> first | exact exprOpW_liftFsExprExt _ | (cases b <;> exact exprOpW_liftFsExprExt _)
  | query g _ => exact nomatch g
  | _ => simp only [liftFsCoinCompExt, compOpW, exprOpW_liftFsExprExt, *]

private def noQuerySlotQL
    (Eslot : TEmbed (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ))) :
    (withOpQ (slotOtccaTargetIface ℓ Pt) Eslot
      (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT))
      (fun _ => none)).Tag → ℕ
  | .inl g₁ => dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS g₁
  | .inr (.inl s) => nomatch s.2
  | .inr (.inr _) => 50

private theorem liftCompLen_liftNoQuerySlotCompExt_le [SampleableType Pt]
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
          (noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot) c := by
  intro _ _ c; induction c with
  | ret e => dsimp only [liftNoQuerySlotCompExt, liftCompLen]; rw [dynTagQL_f8WithChalLen_inl, liftExprLen_liftFsExprExt e]; exact le_rfl
  | sample s e =>
    have h1 := dynTagQL_f8WithChalLen_inl (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) (W := FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) chalLen
    rcases s with _ | _ | b
    · dsimp only [liftNoQuerySlotCompExt, liftBaseSampExt, liftCompLen]; rw [h1]
      dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
      rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]; exact le_rfl
    · dsimp only [liftNoQuerySlotCompExt, liftBaseSampExt, liftCompLen]; rw [h1]
      dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
      rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]; exact le_rfl
    · cases b <;> {
        dsimp only [liftNoQuerySlotCompExt, liftBaseSampExt, liftCompLen]; rw [h1]
        dsimp only [ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]
        rw [qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]; exact le_rfl }
  | query g _ =>
    cases g <;> {
      dsimp only [liftNoQuerySlotCompExt, liftCompLen, noQuerySlotQL]
      rw [liftExprLen_renameM]; simp only [liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega }
  | bind _ _ i1 i2 =>
    dsimp only [liftNoQuerySlotCompExt, liftCompLen, exprWk1, Expr.renameM]
    exact Nat.add_le_add_right (Nat.add_le_add i1 i2) 6
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 =>
    have hq_eq : (fun g => noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot (.inl g)) =
        dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS := rfl
    dsimp only [liftNoQuerySlotCompExt, liftCompLen, exprWk1, Expr.renameM]
    rw [dynTagQL_f8WithChalLen_inl, hq_eq, qFree_liftFsExprExt b, liftExprLen_liftFsExprExt b]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left i1 _) i2) _
  | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 =>
    have hq_eq : (fun g => noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot (.inl g)) =
        dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS := rfl
    dsimp only [liftNoQuerySlotCompExt, liftCompLen, exprWk1, Expr.renameM]
    rw [dynTagQL_f8WithChalLen_inl, hq_eq, qFree_liftFsExprExt e, liftExprLen_liftFsExprExt e]
    exact Nat.add_le_add_right (Nat.add_le_add_left i1 _) _
  | consumeFirstM _ l _ mk i1 =>
    have hq_eq : (fun g => noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot (.inl g)) =
        dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS := rfl
    dsimp only [liftNoQuerySlotCompExt, liftCompLen, exprWk1, Expr.renameM]
    rw [dynTagQL_f8WithChalLen_inl, hq_eq, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt mk, liftExprLen_liftFsExprExt mk]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left i1 _) _) _
  | foldM _ l z _ i1 =>
    have hq_eq : (fun g => noQuerySlotQL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) Eslot (.inl g)) =
        dynOpQL (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) C encT) fsOpQLS := rfl
    dsimp only [liftNoQuerySlotCompExt, liftCompLen, exprWk1, Expr.renameM]
    rw [dynTagQL_f8WithChalLen_inl, hq_eq, qFree_liftFsExprExt l, liftExprLen_liftFsExprExt l,
        qFree_liftFsExprExt z, liftExprLen_liftFsExprExt z]
    exact Nat.add_le_add_right (Nat.add_le_add_left i1 _) _

private theorem compOpW_liftNoQuerySlotCompExt_le [SampleableType Pt] :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam)))
        (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c) ≤
      compOpW (dynOpW (fsOpWS ℓ)) c := by
  intro _ _ c; induction c with
  | ret e => exact le_of_eq (exprOpW_liftFsExprExt e)
  | sample s _ => rcases s with _ | _ | b <;> first | exact le_of_eq (exprOpW_liftFsExprExt _) | (cases b <;> exact le_of_eq (exprOpW_liftFsExprExt _))
  | query g _ => cases g <;> (dsimp only [liftNoQuerySlotCompExt, compOpW]; rw [exprOpW_renameM]; exact Nat.zero_le _)
  | _ => simp only [liftNoQuerySlotCompExt, compOpW, exprOpW_liftFsExprExt]; omega

private theorem liftCompLen_liftFsSlotCompExt {ιW : Type} {W : OracleSpec ιW}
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
            | .inr (.inr g₀) => qTag g₀) c := by
  intro _ _ c; induction c with
  | sample _ e =>
    dsimp only [liftFsSlotCompExt, liftCompLen, Option.isSome]
    simp only [Bool.false_eq_true, ↓reduceDIte]
    rw [qFree_liftFsExprExt e]
    exact congrArg (fun x => x + sL + if qFree (dynOpQTbl (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT)) e = true then 0 else 12) (liftExprLen_liftFsExprExt e)
  | _ => simp only [liftFsSlotCompExt, liftCompLen, qFree_liftFsExprExt, liftExprLen_liftFsExprExt, *]

private theorem compOpW_liftFsSlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
        (encT := encT) (lam := lam))) (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) =
      compOpW (dynOpW (fsOpWS ℓ)) c := by
  intro _ _ c; induction c <;> simp only [liftFsSlotCompExt, compOpW, exprOpW_liftFsExprExt, *]

private theorem compQWeight_liftFsSlotCompExt (w : OTCCATag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compQWeight w (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compQWeight w c := by
  intro _ _ c; induction c <;> simp only [liftFsSlotCompExt, compQWeight, *]

private theorem compSmallCtrlNodes_liftFsSlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compSmallCtrlNodes (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compSmallCtrlNodes c := by
  intro _ _ c; induction c <;> simp only [liftFsSlotCompExt, compSmallCtrlNodes, *]

private theorem compLoopCtrlNodes_liftFsSlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compLoopCtrlNodes (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compLoopCtrlNodes c := by
  intro _ _ c; induction c <;> simp only [liftFsSlotCompExt, compLoopCtrlNodes, *]

private theorem compVarCount_liftFsSlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      compVarCount (liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c) = compVarCount c := by
  intro _ _ c; induction c <;> simp only [liftFsSlotCompExt, compVarCount, exprVarCount_liftFsExprExt, *]

private theorem compQWeight_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (w : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compQWeight w (compilePureComp M c) =
        compSQWeight (fun s => compQWeight w (M.sampMacro s))
          (fun g => compQWeight w (M.queryMacro g)) c := by
  intro _ _ c; induction c <;> simp only [compilePureComp, compWkTop1, compQWeight, compSQWeight,
    TightAdviceMacro.compQWeight_renameM, Nat.zero_add, *]

private theorem compSmallCtrlNodes_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compSmallCtrlNodes (compilePureComp M c) =
        compSmallCtrlNodes c +
          compSQWeight (fun s => compSmallCtrlNodes (M.sampMacro s) + 1)
            (fun g => compSmallCtrlNodes (M.queryMacro g) + 1) c := by
  intro _ _ c; induction c <;> simp only [compilePureComp, compWkTop1, compSmallCtrlNodes,
    compSQWeight, compSmallCtrlNodes_renameM] <;> omega

private theorem compLoopCtrlNodes_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compLoopCtrlNodes (compilePureComp M c) =
        compLoopCtrlNodes c +
          compSQWeight (fun s => compLoopCtrlNodes (M.sampMacro s))
            (fun g => compLoopCtrlNodes (M.queryMacro g)) c := by
  intro _ _ c; induction c <;> simp only [compilePureComp, compWkTop1, compLoopCtrlNodes,
    compSQWeight, compLoopCtrlNodes_renameM] <;> omega

private theorem exprVarCount_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprVarCount (compilePureExpr M e) = exprVarCount e + exprOpW (fun o => exprVarCount (M.opMacro o)) e := by
  intro _ _ e; induction e <;> simp only [compilePureExpr, ReductionDsl.Expr.wkTop1, exprVarCount,
    exprOpW, exprVarCount_renameM] <;> omega

private theorem compVarCount_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compVarCount (compilePureComp M c) =
        compVarCount c + compOpW (fun o => exprVarCount (M.opMacro o)) c +
          compSQWeight (fun s => compVarCount (M.sampMacro s))
            (fun g => compVarCount (M.queryMacro g)) c := by
  intro _ _ c; induction c <;> simp only [compilePureComp, compWkTop1, compVarCount, compOpW,
    compSQWeight, exprVarCount_compilePureExpr, compVarCount_renameM] <;> omega

private theorem compQWeight_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) (w : I₂.Tag → ℕ) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compQWeight w (compilePureAuxComp M c) =
        compSQWeight (fun s => compQWeight w (M.sampMacro s))
          (fun g => compQWeight w (M.queryMacro g)) c := by
  intro _ _ c; induction c <;> simp only [compilePureAuxComp, callMacroAux, compQWeight,
    compSQWeight, TightAdviceMacro.compQWeight_renameM, Nat.zero_add, *]

private theorem compSQWeight_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {s₁ s₂ : I.smp.Samp → ℕ} {q₁ q₂ : I.Tag → ℕ} (hs : ∀ s, s₁ s ≤ s₂ s) (hq : ∀ g, q₁ g ≤ q₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compSQWeight s₁ q₁ c ≤ compSQWeight s₂ q₂ c := by
  intro _ _ c; induction c <;> (dsimp only [compSQWeight]; first | exact le_rfl | exact hs _ | exact hq _ | omega)

private theorem compSQWeight_eq_qWeight {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {sW : I.smp.Samp → ℕ} {qW : I.Tag → ℕ} (hs : ∀ s, sW s = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), compSQWeight sW qW c = compQWeight qW c := by
  intro _ _ c; induction c with
  | sample s _ => dsimp only [compSQWeight, compQWeight]; exact hs s
  | _ => simp only [compSQWeight, compQWeight, *]

private theorem compQWeight_compilePureAuxComp_fsMulti [SampleableType Pt]
    (idOf : Party → IdentityKey) (qep qR B0 : ℕ) (w : FSHdrTag → ℕ)
    {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) _ Γ t) :
    compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) w
        (compilePureAuxComp
          (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) c) =
      compQWeight w c := by
  erw [compQWeight_compilePureAuxComp]
  have hS : (fun s => compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) w
      ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s)) = fun _ => 0 :=
    funext fun s => by cases s <;> rfl
  have hQ : (fun g => compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) w
      ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g)) = w :=
    funext fun g => by cases g <;> rfl
  rw [hS, hQ]
  exact compSQWeight_eq_qWeight (fun _ => rfl) c

private theorem compOpW_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW₂ : O₂.Op → ℕ)
    (opW₁ : O₁.Op → ℕ) (sW : I₁.smp.Samp → ℕ) (qW : I₁.Tag → ℕ)
    (hOp : ∀ o, exprOpW opW₂ (M.opMacro o) ≤ opW₁ o)
    (hS : ∀ s, compOpW opW₂ (M.sampMacro s) ≤ sW s)
    (hQ : ∀ g, compOpW opW₂ (M.queryMacro g) ≤ qW g) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compOpW opW₂ (compilePureComp M c) ≤ compOpW opW₁ c + compSQWeight sW qW c := by
  have hE : ∀ {Γ t} (e : Expr O₁ Γ t), exprOpW opW₂ (compilePureExpr M e) ≤ exprOpW opW₁ e := by
    intro _ _ e; induction e with
    | op o _ ih => dsimp only [compilePureExpr, ReductionDsl.Expr.wkTop1, exprOpW]; rw [exprOpW_renameM]; have := hOp o; omega
    | _ => dsimp only [compilePureExpr, exprOpW]; try omega
  intro _ _ c; induction c with
  | ret e => exact (hE e).trans (Nat.le_add_right _ _)
  | sample s e => dsimp only [compilePureComp, compOpW, compSQWeight, compWkTop1]; rw [compOpW_renameM]; have := hE e; have := hS s; omega
  | query g e => dsimp only [compilePureComp, compOpW, compSQWeight, compWkTop1]; rw [compOpW_renameM]; have := hE e; have := hQ g; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ => have := hE b; dsimp only [compilePureComp, compOpW, compSQWeight]; omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ => have := hE l; have := hE mk; dsimp only [compilePureComp, compOpW, compSQWeight]; omega
  | bind _ _ _ _ => dsimp only [compilePureComp, compOpW, compSQWeight]; omega

private theorem compOps_compilePureComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (P : O₂.Op → Prop)
    (hOp : ∀ o, ExprOps P (M.opMacro o))
    (hS : ∀ s, CompOps P (M.sampMacro s))
    (hQ : ∀ g, CompOps P (M.queryMacro g)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t), CompOps P (compilePureComp M c) := by
  have hE : ∀ {Γ t} (e : Expr O₁ Γ t), ExprOps P (compilePureExpr M e) := by
    intro _ _ e; induction e with
    | op o _ ih => exact ⟨ih, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2 (hOp o)⟩
    | _ => simp only [compilePureExpr, ExprOps]; try tauto
  intro _ _ c; induction c with
  | ret e => exact hE e
  | sample s e => exact ⟨hE e, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hS s)⟩
  | query g e => exact ⟨hE e, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hQ g)⟩
  | bind _ _ i1 i2 => exact ⟨i1, i2⟩
  | ite b _ _ i1 i2 | caseOpt b _ _ i1 i2 | caseSum b _ _ i1 i2 => exact ⟨hE b, i1, i2⟩
  | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 => exact ⟨hE e, i1⟩
  | consumeFirstM _ l _ mk i1 => exact ⟨hE l, i1, hE mk⟩
  | foldM _ l z _ i1 => exact ⟨hE l, hE z, i1⟩

end ExtHelpers

/-! ## §2. Sharp Macro Caps (`hybOpMacroExt`, `swOpMacroExt`, `sampleIdeal`, `sampleMsgKey`) -/

section SharpFsMacros

variable {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}

private def fsSmallHmacBad : (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inr (.inr (.hmacSha256Op w)) => if w.1 < 2 ^ 32 then 0 else 1
  | _ => 0

private def fsSmallHmacBadExt : (dynExtOps (atomicFsOps ℓ Pt C encT)).Op → ℕ
  | .inl o => fsSmallHmacBad o
  | .inr _ => 0

private theorem compOps_fsSmallHmac_of_zero {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t)
    (h : Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec I
          (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) c ≤ 0) :
    CompOps fsSmallHmacOp c :=
  TightAdviceAstBridge.compOps_of_opW_zero (I := I) (fun o ho => by
    rcases o with _ | (⟨⟩ | s)
    · trivial
    · trivial
    · cases s with
      | hmacSha256Op _ => dsimp only [fsSmallHmacBad] at ho; split_ifs at ho with hlt; exact hlt
      | _ => trivial) h

private theorem exprOps_fsSmallHmacExt_of_zero {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ t)
    (h : Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
          (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e ≤ 0) :
    ExprOps fsSmallHmacOpExt e :=
  TightAdviceAstBridge.exprOps_of_opW_zero (I := coinOnlyBaseIface ℓ Pt) (fun o ho => by
    rcases o with (_ | (⟨⟩ | s)) | _
    · trivial
    · trivial
    · cases s with
      | hmacSha256Op _ => dsimp only [fsSmallHmacBadExt, fsSmallHmacBad] at ho; split_ifs at ho with hlt; exact hlt
      | _ => trivial
    · trivial) h

private theorem astExprM_liftStaticE_fsW ⦃Γ t⦄ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
        (fsOpWSExt ℓ (Pt := Pt) (C := C) (encT := encT))) (liftStaticE e) =
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
        (fsOpWS ℓ (Pt := Pt) (C := C) (encT := encT))) e := by
  rw [← TightAdviceAstBridge.exprOpW_eq_ast, ← TightAdviceAstBridge.exprOpW_eq_ast]
  exact exprOpW_liftStaticE (fsOpWSExt ℓ) e

private theorem astExprM_liftStaticE_fsV ⦃Γ t⦄ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec
        (atomicSig ℓ Pt) (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt)) (liftStaticE e) =
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec
        (atomicSig ℓ Pt) (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)) e := by
  rw [← TightAdviceAstBridge.exprVarCount_eq_ast, ← TightAdviceAstBridge.exprVarCount_eq_ast]
  exact exprVarCount_liftStaticE e

private theorem astExprM_liftStaticE_fsBad ⦃Γ t⦄ (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
        (fsSmallHmacBadExt (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) (liftStaticE e) =
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (coinOnlyBaseIface ℓ Pt)
        (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e := by
  rw [← TightAdviceAstBridge.exprOpW_eq_ast, ← TightAdviceAstBridge.exprOpW_eq_ast]
  exact exprOpW_liftStaticE fsSmallHmacBadExt e

private def hybOpQ :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → Bool
  | .inl () | .inr .enc | .inr .dec | .inr .eqAD => false
  | _ => true

private def hybOpT :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inr .saltOf | .inr .eqSalt => 20
  | .inr .eqM => 120
  | .inr .eqC => 500
  | _ => 0

private def hybOpM :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 1400 | .inr .enc => 4750 | .inr .dec => 6450 | .inr .saltOf => 20
  | .inr .eqAD => 1800 | .inr .eqM => 120 | .inr .eqC => 500 | .inr .eqSalt => 20

private def hybOpWS :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 14000 | .inr .enc => 12500 | .inr .dec => 20000 | .inr .saltOf => 0
  | .inr .eqAD => 500 | .inr .eqM => 100 | .inr .eqC => 300 | .inr .eqSalt => 0

private def hybOpVarS :
    (Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp) → ℕ
  | .inl () => 5 | .inr .enc => 40 | .inr .dec => 90 | .inr .saltOf => 0
  | .inr .eqAD => 30 | .inr .eqM => 5 | .inr .eqC => 10 | .inr .eqSalt => 0

private def swOpQ :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → Bool
  | .inl .enc | .inl .dec | .inl .eqAD | .inr (.inl .enc) | .inr (.inl .dec)
  | .inr (.inl .eqAD) | .inr (.inr .hdrOf) => false
  | _ => true

private def swOpT :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inl .saltOf | .inr (.inl .saltOf) => 70
  | .inl .eqM | .inr (.inl .eqM) | .inl .eqSalt | .inr (.inl .eqSalt) | .inr (.inr .fitPlainOp) => 120
  | .inl .eqC | .inr (.inl .eqC) => 500
  | .inr (.inr .idsOf) => 800
  | .inr (.inr .eqHdr) => 1160
  | _ => 0

private def swOpM :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inl .enc => 3850 | .inl .dec => 5350 | .inl .saltOf => 70 | .inl .eqAD => 2000
  | .inl .eqM => 120 | .inl .eqC => 500 | .inl .eqSalt => 120
  | .inr (.inl .enc) => 4750 | .inr (.inl .dec) => 6450 | .inr (.inl .saltOf) => 70
  | .inr (.inl .eqAD) => 2000 | .inr (.inl .eqM) => 120 | .inr (.inl .eqC) => 500
  | .inr (.inl .eqSalt) => 120 | .inr (.inr .idsOf) => 800 | .inr (.inr .hdrOf) => 1050
  | .inr (.inr .eqHdr) => 1160 | .inr (.inr .fitPlainOp) => 120

private def swOpWS :
    (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
      (Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp ⊕
        Computational.Proofs.SpecLemmas.Reductions.Primitives.AEAD.CostedTables.WireOp)) → ℕ
  | .inl .enc => 10500 | .inl .dec => 18000 | .inl .saltOf => 0 | .inl .eqAD => 500
  | .inl .eqM => 100 | .inl .eqC => 300 | .inl .eqSalt => 100
  | .inr (.inl .enc) => 12500 | .inr (.inl .dec) => 20000 | .inr (.inl .saltOf) => 0
  | .inr (.inl .eqAD) => 500 | .inr (.inl .eqM) => 100 | .inr (.inl .eqC) => 300
  | .inr (.inl .eqSalt) => 100 | .inr (.inr .idsOf) => 700 | .inr (.inr .hdrOf) => 9000
  | .inr (.inr .eqHdr) => 600 | .inr (.inr .fitPlainOp) => 65000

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
    rcases o with (p | (⟨⟩ | s)) | (_ | _) <;>
      (dsimp only [TightAdviceAstBridge.liftOpCost, dynOpQTbl, fsTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
        Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
        Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl,
        Computational.Proofs.ReductionDsl.OpQuerySess.symTbl,
        Option.map, Option.isSome, dynOpLen, fsOpLenS, dynOpQL, fsOpQLS]
       simp only [Bool.false_eq_true, ↓reduceDIte]; omega))

private theorem hybOpMacroExt_qf [DecidableEq Pt] {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ o,
      let e := hybOpMacroExt ℓ (Pt := Pt) C encT o
      (hybOpQ o = true → qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) e = true) ∧
      (hybOpQ o = true → tightExprLen (dynOpLen fsOpLenS) e + 6 ≤ hybOpT o) ∧
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) e ≤ hybOpM o ∧
      exprOpW (dynOpW (fsOpWS ℓ)) e ≤ hybOpWS o ∧
      exprVarCount e ≤ hybOpVarS o ∧
      ExprOps fsSmallHmacOpExt e := by
  intro o
  have hTM := fsExt_tight_compLe_lift (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe
  have hW := astExprM_liftStaticE_fsW (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hV := astExprM_liftStaticE_fsV (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hBad := astExprM_liftStaticE_fsBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  refine ⟨?_, ?_, ?_, ?_, ?_, exprOps_fsSmallHmacExt_of_zero _ ?_⟩
  · rcases o with ⟨⟩ | o
    · exact Bool.noConfusion
    · cases o <;> first | exact Bool.noConfusion | (intro _; rw [TightAdviceAstBridge.qFree_eq_ast]; auto_ast)
  · rcases o with ⟨⟩ | o
    · exact Bool.noConfusion
    · cases o <;> first | exact Bool.noConfusion | (intro _; dsimp only [hybOpT]; rw [TightAdviceAstBridge.tightExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim]; auto_ast)
  · rcases o with ⟨⟩ | o
    · dsimp only [hybOpM]; rw [TightAdviceAstBridge.liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0) Empty.elim Empty.elim]; auto_ast
    · cases o <;> (dsimp only [hybOpM]; rw [TightAdviceAstBridge.liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0) Empty.elim Empty.elim]; auto_ast)
  · rcases o with ⟨⟩ | o
    · dsimp only [hybOpWS]; rw [← fsOpWSExt_eq_dynOpW, TightAdviceAstBridge.exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast
    · cases o <;> (dsimp only [hybOpWS]; rw [← fsOpWSExt_eq_dynOpW, TightAdviceAstBridge.exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with ⟨⟩ | o
    · dsimp only [hybOpVarS]; rw [TightAdviceAstBridge.exprVarCount_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast
    · cases o <;> (dsimp only [hybOpVarS]; rw [TightAdviceAstBridge.exprVarCount_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with ⟨⟩ | o
    · auto_ast
    · cases o <;> auto_ast

private theorem swOpMacroExt_qf [DecidableEq Pt] {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ o,
      let e := swOpMacroExt ℓ (Pt := Pt) C encT o
      (swOpQ o = true → qFree (dynOpQTbl (fsTbl ℓ Pt pe C encT)) e = true) ∧
      (swOpQ o = true → tightExprLen (dynOpLen fsOpLenS) e + 6 ≤ swOpT o) ∧
      liftExprLen (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (dynOpLen fsOpLenS)
        (dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS) e ≤ swOpM o := by
  intro o
  have hTM := fsExt_tight_compLe_lift (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) pe
  refine ⟨?_, ?_, ?_⟩
  · rcases o with o | o | o <;> cases o <;>
      first | exact Bool.noConfusion | (intro _; rw [TightAdviceAstBridge.qFree_eq_ast]; auto_ast)
  · rcases o with o | o | o <;> cases o <;>
      first | exact Bool.noConfusion | (intro _; dsimp only [swOpT]; rw [TightAdviceAstBridge.tightExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ (fun _ => 0) Empty.elim]; auto_ast)
  · rcases o with o | o | o <;> cases o <;>
      (dsimp only [swOpM]; rw [TightAdviceAstBridge.liftExprLen_eq_ast (coinOnlyBaseIface ℓ Pt) _ _ _ (fun _ => 0) (fun _ => 0) Empty.elim Empty.elim]; auto_ast)

private theorem swOpMacroExt_opW_ops [DecidableEq Pt] (hℓ : ℓ < 10 ^ 6) :
    ∀ o,
      let e := swOpMacroExt ℓ (Pt := Pt) C encT o
      exprOpW (dynOpW (fsOpWS ℓ)) e ≤ swOpWS o ∧ ExprOps fsSmallHmacOpExt e := by
  intro o
  have hW := astExprM_liftStaticE_fsW (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hBad := astExprM_liftStaticE_fsBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  refine ⟨?_, exprOps_fsSmallHmacExt_of_zero _ ?_⟩
  · rcases o with o | o | o <;> cases o <;>
      (dsimp only [swOpWS]; rw [← fsOpWSExt_eq_dynOpW, TightAdviceAstBridge.exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)
  · rcases o with o | o | o <;> cases o <;> auto_ast

private theorem rMacro_lPubOf {Γ : List (Ty (atomicSig ℓ Pt))}
    (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hqc : exprQFree (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) cV = true)
    (hH : ExprOps fsSmallHmacOp cV) :
    exprQFree (fsQOp (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (lPubOfExpr ℓ Pt C encT cV) = true ∧
    tightExprLen (fsOpLenS (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) (lPubOfExpr ℓ Pt C encT cV) ≤
      tightExprLen fsOpLenS cV + 1400 ∧
    exprOpW (fsOpWS ℓ) (lPubOfExpr ℓ Pt C encT cV) ≤ exprOpW (fsOpWS ℓ) cV + 7200 ∧
    ExprOps fsSmallHmacOp (lPubOfExpr ℓ Pt C encT cV) := by
  refine ⟨by dsimp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, exprQFree, fsQOp]; rw [hqc]; rfl,
    ?_, ?_, ⟨hH, ⟨trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩⟩
  · simp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, tightExprLen,
      fsOpLenS, pureOpLenTight, isCompMFTbl0Op, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [lPubOfExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure, exprOpW,
      fsOpWS, pureOpWTight]; omega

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
  simp only [qfExprLen, exprQFree, tightExprLen, exprQFree_renameM, qfExprLen_renameM,
    fsQOp, fsOpLenS, fsMOpL, sessSymTagLenSharp, pureOpLenTight, isCompMFTbl0Op,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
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

private theorem opW_ops_sampleIdeal (_hℓ : ℓ < 10 ^ 6)
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsW : ∀ {Γ} (b : AtomicBaseUnif), compOpW (fsOpWS ℓ) (sampU (Γ := Γ) b) = 0)
    (hsH : ∀ {Γ} (b : AtomicBaseUnif), CompOps fsSmallHmacOp (sampU (Γ := Γ) b)) :
    compOpW (fsOpWS ℓ) (sampleIdealComp ℓ Pt C encT sampU) ≤ 34000 ∧
    CompOps fsSmallHmacOp (sampleIdealComp ℓ Pt C encT sampU) := by
  have hsW1 : Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec I (fsOpWS ℓ))
      (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← TightAdviceAstBridge.compOpW_eq_ast]; exact (hsW .bv128).le
  have hE : ∀ {Δ u} (e : Expr (atomicFsOps ℓ Pt C encT) Δ u), ExprOps fsSmallHmacOp e → exprOpW fsSmallHmacBad e = 0 := by
    intro _ _ e; induction e with
    | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
    | op o _ ih =>
      intro ⟨ho, ha⟩; dsimp only [exprOpW]; rw [ih ha, Nat.add_zero]
      rcases o with _ | (⟨⟩ | s)
      · rfl
      · rfl
      · cases s with | hmacSha256Op _ => dsimp only [fsSmallHmacBad, fsSmallHmacOp] at ho ⊢; simp only [ho, ↓reduceIte] | _ => rfl
    | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
    | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
    | add _ _ i1 i2 | sub _ _ i1 i2 | lt _ _ i1 i2 | eqN _ _ i1 i2 | and _ _ i1 i2 | pair _ _ i1 i2
    | cons _ _ i1 i2 | take _ _ i1 i2 | appendL _ _ _ i1 i2 | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2
    | mapB _ _ _ i1 i2 | tget _ _ i1 i2 | letE _ _ i1 i2 =>
      intro ⟨h1, h2⟩; dsimp only [exprOpW]; rw [i1 h1, i2 h2]
    | ite _ _ _ i1 i2 i3 | caseOpt _ _ _ i1 i2 i3 | caseSum _ _ _ i1 i2 i3 | foldrB _ _ _ _ i1 i2 i3
    | tset _ _ _ i1 i2 i3 =>
      intro ⟨h1, h2, h3⟩; dsimp only [exprOpW]; rw [i1 h1, i2 h2, i3 h3]
  have hC : ∀ {Δ u} (c : Comp (atomicFsOps ℓ Pt C encT) I Δ u), CompOps fsSmallHmacOp c → compOpW fsSmallHmacBad c = 0 := by
    intro _ _ c; induction c with
    | ret e | sample _ e | query _ e => exact hE e
    | bind _ _ i1 i2 => intro ⟨h1, h2⟩; dsimp only [compOpW]; rw [i1 h1, i2 h2]
    | ite e _ _ i1 i2 | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
      intro ⟨he, h1, h2⟩; dsimp only [compOpW]; rw [hE e he, i1 h1, i2 h2]
    | iter _ e _ i1 | findM _ e _ i1 | anyM _ e _ i1 | mapM _ e _ i1 =>
      intro ⟨he, h1⟩; dsimp only [compOpW]; rw [hE e he, i1 h1]
    | consumeFirstM _ l _ mk i1 => intro ⟨hl, h1, hm⟩; dsimp only [compOpW]; rw [hE l hl, i1 h1, hE mk hm]
    | foldM _ l z _ i1 => intro ⟨hl, hz, h1⟩; dsimp only [compOpW]; rw [hE l hl, hE z hz, i1 h1]
  have hBadOf : Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec I
        (fsSmallHmacBad (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
      (sampU (Γ := [B 32, slotAdT]) .bv128) ≤ 0 := by
    rw [← TightAdviceAstBridge.compOpW_eq_ast]; exact (hC _ (hsH .bv128)).le
  exact ⟨by rw [TightAdviceAstBridge.compOpW_eq_ast]; auto_ast, compOps_fsSmallHmac_of_zero _ (by auto_ast)⟩

private theorem opW_ops_sampleMsgKey
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))}
    (sampU : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Δ (.base b.sort))
    (hsW : ∀ {Δ} (b : AtomicBaseUnif), compOpW (fsOpWS ℓ) (sampU (Δ := Δ) b) = 0)
    (hsH : ∀ {Δ} (b : AtomicBaseUnif), CompOps fsSmallHmacOp (sampU (Δ := Δ) b)) :
    compOpW (fsOpWS ℓ) (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) = 0 ∧
    CompOps fsSmallHmacOp (sampleMsgKeyComp ℓ Pt C encT sampU (Γ := Γ)) :=
  ⟨by dsimp only [sampleMsgKeyComp, compOpW, exprOpW]; rw [hsW, hsW, hsW],
   ⟨hsH _, hsH _, hsH _, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩

end SharpFsMacros

/-! ## §3. Unified Sharp Source Bounds (`HybridCosted` & `slotSalt{Enc,Dec}C`) -/

section SourceBodies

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
private abbrev HT (CK MK AD M C : Type) := Ty (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C)

private def slotOtccaLenSharp : OTCCATag → ℕ
  | .enc => 14400
  | .dec => 12000

omit [SampleableType MK] [SampleableType CK] in
private theorem hybOpT_compLe_hybOpM {ι : Type} {T : OracleSpec ι}
    {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    (sL : I.smp.Samp → ℕ) (qL : I.Tag → ℕ) :
    (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec
        (O := HOps ae G) I hybOpT (fun s => sL s + 6) (fun g => qL g + 6)).CompLe
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec
        (O := HOps ae G) I (fun o => hybOpM o + 6) (fun s => sL s + 6) (fun g => qL g + 6)) :=
  Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec_compLe_macroLenSpec (fun o => by
    rcases o with ⟨⟩ | o
    · dsimp only [hybOpT, hybOpM]; omega
    · cases o <;> (dsimp only [hybOpT, hybOpM]; omega))

local macro "hyb_close6" ae:term "," G:term "," I:term "," sL:term "," sW:term "," sSC:term "," qL:term "," qW:term "," qQ:term "," qSC:term : tactic =>
  `(tactic| (
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps $ae $G) (I := $I) hybOpQ hybOpT hybOpM $sL $qL]; auto_ast
    · rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps $ae $G) (I := $I) hybOpWS,
          TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps $ae $G) (I := $I) $sW $qW,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
    · rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps $ae $G) (I := $I) $qQ]; auto_ast
    · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps $ae $G) (I := $I),
          TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps $ae $G) (I := $I) $sSC $qSC,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast
    · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps $ae $G) (I := $I)]; auto_ast
    · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps $ae $G) (I := $I),
          TightAdviceAstBridge.compOpW_eq_ast (O := HOps $ae $G) (I := $I) hybOpVarS,
          TightAdviceAstBridge.astCompM_addSpec]; auto_ast))

local macro "hyb_to_ast6" h:ident "," ae:term "," G:term "," I:term "," sL:term "," sW:term "," sSC:term "," qL:term "," qW:term "," qQ:term "," qSC:term : tactic =>
  `(tactic| (
    refine ⟨fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_, fun ⦃Δ⦄ => ?_⟩
    · rw [← TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps $ae $G) (I := $I) hybOpQ hybOpT hybOpM $sL $qL]; exact ($h (Δ := Δ)).1
    · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps $ae $G) (I := $I) hybOpWS,
          ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps $ae $G) (I := $I) $sW $qW]; exact ($h (Δ := Δ)).2.1
    · rw [← TightAdviceAstBridge.compQWeight_eq_ast (O := HOps $ae $G) (I := $I) $qQ]; exact ($h (Δ := Δ)).2.2.1
    · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps $ae $G) (I := $I),
          ← TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps $ae $G) (I := $I) $sSC $qSC]; exact ($h (Δ := Δ)).2.2.2.1
    · rw [← TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps $ae $G) (I := $I)]; exact ($h (Δ := Δ)).2.2.2.2.1
    · rw [← TightAdviceAstBridge.astCompM_addSpec, ← TightAdviceAstBridge.compVarCount_eq_ast (O := HOps $ae $G) (I := $I),
          ← TightAdviceAstBridge.compOpW_eq_ast (O := HOps $ae $G) (I := $I) hybOpVarS]; exact ($h (Δ := Δ)).2.2.2.2.2))

private abbrev HybCap {ι : Type} {T : OracleSpec ι}
    {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    (sL sW sSC : I.smp.Samp → ℕ) (qL qW qQ qSC : I.Tag → ℕ)
    (bL bW bQ bSC bLC bV : ℕ) {Γ t} (c : Comp (HOps ae G) I Γ t) : Prop :=
  qfCompLen hybOpQ hybOpT hybOpM sL qL c ≤ bL ∧
  compOpW hybOpWS c + compSQWeight sW qW c ≤ bW ∧
  compQWeight qQ c ≤ bQ ∧
  compSmallCtrlNodes c + compSQWeight sSC qSC c ≤ bSC ∧
  compLoopCtrlNodes c ≤ bLC ∧
  compVarCount c + compOpW hybOpVarS c ≤ bV

private abbrev HybAstCap {ι : Type} {T : OracleSpec ι}
    (I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T)
    (sL sW sSC : I.smp.Samp → ℕ) (qL qW qQ qSC : I.Tag → ℕ)
    (bL bW bQ bSC bLC bV : ℕ) {argTy t : HT CK MK AD M C}
    (f : ∀ ⦃Δ : List (HT CK MK AD M C)⦄, Comp (HOps ae G) I (argTy :: Δ) t) : Prop :=
  (∀ ⦃Δ⦄, Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompQF (fun o => !hybOpQ o)
    (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec (O := HOps ae G) I hybOpT (fun s => sL s + 6) (fun g => qL g + 6))
    (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.macroLenSpec (O := HOps ae G) I (fun o => hybOpM o + 6) (fun s => sL s + 6) (fun g => qL g + 6))
    (f (Δ := Δ)) ≤ bL) ∧
  (∀ ⦃Δ⦄, Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
    (TightAdviceAstBridge.addSpec (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I hybOpWS)
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I sW qW)) (f (Δ := Δ)) ≤ bW) ∧
  (∀ ⦃Δ⦄, Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
    (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.qWeightSpec (O := HOps ae G) I qQ) (f (Δ := Δ)) ≤ bQ) ∧
  (∀ ⦃Δ⦄, Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
    (TightAdviceAstBridge.addSpec (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.smallCtrlSpec _ (HOps ae G) I)
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.sqWeightSpec (O := HOps ae G) I sSC qSC)) (f (Δ := Δ)) ≤ bSC) ∧
  (∀ ⦃Δ⦄, Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
    (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.loopCtrlSpec _ (HOps ae G) I) (f (Δ := Δ)) ≤ bLC) ∧
  (∀ ⦃Δ⦄, Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astCompM
    (TightAdviceAstBridge.addSpec (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.varCountSpec _ (HOps ae G) I)
      (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec (O := HOps ae G) I hybOpVarS)) (f (Δ := Δ)) ≤ bV)

private abbrev DecSpec {ι : Type} {T : OracleSpec ι}
    {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    (sL sW sSC : I.smp.Samp → ℕ) (qL qW qQ qSC : I.Tag → ℕ)
    (specialDec : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) I Δ (.opt (.base .msg)))) : Prop :=
  ∀ sDec, specialDec = some sDec →
    ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))),
      HybCap ae G sL sW sSC qL qW qQ qSC
        (qfExprLen hybOpQ hybOpT hybOpM e + 150) (exprOpW hybOpWS e) 12000 5 0
        (exprVarCount e + exprOpW hybOpVarS e + 5) (sDec e)

private abbrev IdealSpec {ι : Type} {T : OracleSpec ι}
    {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    (sL sW sSC : I.smp.Samp → ℕ) (qL qW qQ qSC : I.Tag → ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) I Δ (.base .ct)) : Prop :=
  ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))),
    HybCap ae G sL sW sSC qL qW qQ qSC
      (qfExprLen hybOpQ hybOpT hybOpM e + 4250) (exprOpW hybOpWS e + 34000) 0 11 0
      (exprVarCount e + exprOpW hybOpVarS e + 20) (sampleIdeal e)

private abbrev EncSpec {ι : Type} {T : OracleSpec ι}
    {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    (sL sW sSC : I.smp.Samp → ℕ) (qL qW qQ qSC : I.Tag → ℕ)
    (specialEnc : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) I Δ (.base .ct))) : Prop :=
  ∀ sEnc, specialEnc = some sEnc →
    ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))),
      HybCap ae G sL sW sSC qL qW qQ qSC
        (2 * qfExprLen hybOpQ hybOpT hybOpM e + 4550) (2 * exprOpW hybOpWS e + 34000) 14400 17 0
        (2 * (exprVarCount e + exprOpW hybOpVarS e) + 30) (sEnc e)

private theorem rHyb_genUpTo_ast {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qQ qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC2 : ∀ b, sSC (.inr (.base b)) ≤ 2) (maxSkip jPos : ℕ) :
    HybAstCap ae G (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      sL sW sSC qL qW qQ qSC 5650 30000 0 30 2 60
      (fun ⦃Δ⦄ => CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hL0 := hs220 false; have hL1 := hs220 true; have hW0 := hsW0 false; have hW1 := hsW0 true
  have hS0 := hsSC2 false; have hS1 := hsSC2 true
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  have hC : ∀ {Δ}, HybCap ae G sL sW sSC qL qW qQ qSC 5650 30000 0 30 2 60
      (CryptoGames.FSAEAD.Thm5.Costed.genUpToBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos) := fun {Δ} => by
    refine ⟨?_, ?_, le_rfl, ?_, ?_, ?_⟩
    · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; auto_ast
    · rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) (I := I') hybOpWS,
          TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW]; auto_ast
    · rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G) (I := I'),
          TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sSC qSC]; auto_ast
    · rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G) (I := I')]; auto_ast
    · rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G) (I := I'),
          TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) (I := I') hybOpVarS]; auto_ast
  hyb_to_ast6 hC, ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC

omit [SampleableType MK] [SampleableType CK] in
private theorem rHyb_decIdx_ast {ι : Type} {T : OracleSpec ι}
    {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : I.smp.Samp → ℕ} {qL qW qQ qSC : I.Tag → ℕ} (mSlot : ℕ)
    (specialDec : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) I Δ (.opt (.base .msg))))
    (hSpec : DecSpec ae G sL sW sSC qL qW qQ qSC specialDec) :
    HybAstCap ae G I sL sW sSC qL qW qQ qSC 8000 21000 12000 15 0 160
      (fun ⦃Δ⦄ => CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot specialDec) := by
  have hTM := hybOpT_compLe_hybOpM ae G (I := I) sL qL
  have hC : ∀ {Δ}, HybCap ae G sL sW sSC qL qW qQ qSC 8000 21000 12000 15 0 160
      (CryptoGames.FSAEAD.Thm5.Costed.decIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot specialDec) := fun {Δ} => by
    cases hsp : specialDec with
    | none => hyb_close6 ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC
    | some sDec =>
      let dTy : HT CK MK AD M C := .prod (.prod (.opt (.base .msg)) (.prod .nat (.prod (.base .ad) (.base .ct)))) CryptoGames.FSAEAD.Thm5.Costed.hsTy
      obtain ⟨hls, hws, hqs, hscs, hlcs, hvs⟩ := hSpec sDec hsp (Δ := dTy :: Δ)
        (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0))))) (.snd (.snd (.snd (.fst .v0)))))
      have hls : qfCompLen hybOpQ hybOpT hybOpM sL qL (sDec _) ≤ 333 :=
        hls.trans (by dsimp only [Expr.v0, qfExprLen, exprQFree, tightExprLen]; simp only [Bool.and_true, ↓reduceIte]; omega)
      have hws : compOpW hybOpWS (sDec _) + compSQWeight sW qW (sDec _) ≤ 0 := hws.trans (by dsimp only [Expr.v0, exprOpW]; omega)
      have hvs : compVarCount (sDec _) + compOpW hybOpVarS (sDec _) ≤ 8 := hvs.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
      rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) hybOpQ hybOpT hybOpM sL qL] at hls
      rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sW qW, TightAdviceAstBridge.astCompM_addSpec] at hws
      rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) qQ] at hqs
      rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC, TightAdviceAstBridge.astCompM_addSpec] at hscs
      rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)] at hlcs
      rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS, TightAdviceAstBridge.astCompM_addSpec] at hvs
      hyb_close6 ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC
  hyb_to_ast6 hC, ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC

omit [SampleableType MK] [SampleableType CK] in
private theorem rHyb_encIdx_ast {ι : Type} {T : OracleSpec ι}
    {I : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : I.smp.Samp → ℕ} {qL qW qQ qSC : I.Tag → ℕ} (mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) I Δ (.base .ct))
    (hId : IdealSpec ae G sL sW sSC qL qW qQ qSC sampleIdeal)
    (specialEnc : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) I Δ (.base .ct)))
    (hSpec : EncSpec ae G sL sW sSC qL qW qQ qSC specialEnc) :
    HybAstCap ae G I sL sW sSC qL qW qQ qSC 19500 120000 14400 45 0 180
      (fun ⦃Δ⦄ => CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) := by
  have hTM := hybOpT_compLe_hybOpM ae G (I := I) sL qL
  have hC : ∀ {Δ}, HybCap ae G sL sW sSC qL qW qQ qSC 19500 120000 14400 45 0 180
      (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := I) (Γ := Δ) ae G 1 1 mSlot sampleIdeal specialEnc) := fun {Δ} => by
    let eTy : HT CK MK AD M C := .prod (.prod .nat (.prod (.base .ad) (.base .msg))) CryptoGames.FSAEAD.Thm5.Costed.hsTy
    obtain ⟨hli1, hwi1, hqi1, hsci1, hlci1, hvi1⟩ := hId (Δ := eTy :: Δ) (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
    dsimp only [] at hli1 hwi1 hqi1 hsci1 hlci1 hvi1
    have hli1 : qfCompLen hybOpQ hybOpT hybOpM sL qL (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) ≤ 4330 :=
      hli1.trans (by dsimp only [Expr.v0, qfExprLen, exprQFree, tightExprLen]; simp only [Bool.and_true, ↓reduceIte]; omega)
    have hwi1 : compOpW hybOpWS (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) + compSQWeight sW qW (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) ≤ 34000 := hwi1.trans (by dsimp only [Expr.v0, exprOpW]; omega)
    have hqi1 : compQWeight qQ (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) ≤ 0 := hqi1
    have hsci1 : compSmallCtrlNodes (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) + compSQWeight sSC qSC (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) ≤ 11 := hsci1
    have hlci1 : compLoopCtrlNodes (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) ≤ 0 := hlci1
    have hvi1 : compVarCount (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) + compOpW hybOpVarS (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))) ≤ 22 := hvi1.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
    rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) hybOpQ hybOpT hybOpM sL qL] at hli1
    rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sW qW, TightAdviceAstBridge.astCompM_addSpec] at hwi1
    rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) qQ] at hqi1
    rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC, TightAdviceAstBridge.astCompM_addSpec] at hsci1
    rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)] at hlci1
    rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS, TightAdviceAstBridge.astCompM_addSpec] at hvi1
    cases hsp : specialEnc with
    | none => hyb_close6 ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC
    | some sEnc =>
      obtain ⟨hls, hws, hqs, hscs, hlcs, hvs⟩ := hSpec sEnc hsp (Δ := eTy :: Δ)
        (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))
      have hls : qfCompLen hybOpQ hybOpT hybOpM sL qL (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) ≤ 4820 :=
        hls.trans (by dsimp only [Expr.v0, qfExprLen, exprQFree, tightExprLen]; simp only [Bool.and_true, ↓reduceIte]; omega)
      have hws : compOpW hybOpWS (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) + compSQWeight sW qW (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) ≤ 34000 := hws.trans (by dsimp only [Expr.v0, exprOpW]; omega)
      have hqs : compQWeight qQ (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) ≤ 14400 := hqs
      have hscs : compSmallCtrlNodes (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) + compSQWeight sSC qSC (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) ≤ 17 := hscs
      have hlcs : compLoopCtrlNodes (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) ≤ 0 := hlcs
      have hvs : compVarCount (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) + compOpW hybOpVarS (sEnc (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))) (.snd (.snd (.fst .v0))))) ≤ 36 := hvs.trans (by dsimp only [Expr.v0, exprVarCount, exprOpW]; omega)
      rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) hybOpQ hybOpT hybOpM sL qL] at hls
      rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sW qW, TightAdviceAstBridge.astCompM_addSpec] at hws
      rw [TightAdviceAstBridge.compQWeight_eq_ast (O := HOps ae G) qQ] at hqs
      rw [TightAdviceAstBridge.compSmallCtrlNodes_eq_ast (O := HOps ae G), TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) sSC qSC, TightAdviceAstBridge.astCompM_addSpec] at hscs
      rw [TightAdviceAstBridge.compLoopCtrlNodes_eq_ast (O := HOps ae G)] at hlcs
      rw [TightAdviceAstBridge.compVarCount_eq_ast (O := HOps ae G), TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) hybOpVarS, TightAdviceAstBridge.astCompM_addSpec] at hvs
      hyb_close6 ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC
  hyb_to_ast6 hC, ae, G, I, sL, sW, sSC, qL, qW, qQ, qSC

private theorem rHyb_receive_ast {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qQ qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC2 : ∀ b, sSC (.inr (.base b)) ≤ 2) (maxSkip jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : DecSpec ae G sL sW sSC qL qW qQ qSC specialDec) :
    HybAstCap ae G (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      sL sW sSC qL qW qQ qSC 24800 85000 24000 90 4 500
      (fun ⦃Δ⦄ => CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) := by
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  obtain ⟨hlg, hwg, hqg, hscg, hlcg, hvg⟩ := rHyb_genUpTo_ast ae G (I₀ := I₀) (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qQ := qQ) (qSC := qSC) hs220 hsW0 hsSC2 maxSkip jPos
  obtain ⟨hld, hwd, hqd, hscd, hlcd, hvd⟩ := rHyb_decIdx_ast ae G (I := I') (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qQ := qQ) (qSC := qSC) mSlot specialDec hSpecD
  dsimp only [] at hlg hwg hqg hscg hlcg hvg hld hwd hqd hscd hlcd hvd
  have hC : ∀ {Δ}, HybCap ae G sL sW sSC qL qW qQ qSC 24800 85000 24000 90 4 500
      (CryptoGames.FSAEAD.Thm5.Costed.receiveBody (I₀ := I₀) (Γ := Δ) ae G 1 1 maxSkip jPos mSlot la specialDec) := fun {Δ} => by
    cases la <;> (hyb_close6 ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC)
  hyb_to_ast6 hC, ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC

private theorem rHyb_trCh_caps {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qQ qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC2 : ∀ b, sSC (.inr (.base b)) ≤ 2) (maxSkip jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (hId : IdealSpec ae G sL sW sSC qL qW qQ qSC sampleIdeal)
    (specialEnc : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct)))
    (hSpecE : EncSpec ae G sL sW sSC qL qW qQ qSC specialEnc) :
    ∀ (Γ : List (HT CK MK AD M C)),
      HybCap ae G sL sW sSC qL qW qQ qSC 27000 155000 14400 85 2 320
        (CryptoGames.FSAEAD.Thm5.Costed.transmitBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc) ∧
      HybCap ae G sL sW sSC qL qW qQ qSC 27500 150000 14400 90 2 320
        (CryptoGames.FSAEAD.Thm5.Costed.challengeBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc) := by
  intro Γ
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  obtain ⟨hlg, hwg, hqg, hscg, hlcg, hvg⟩ := rHyb_genUpTo_ast ae G (I₀ := I₀) (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qQ := qQ) (qSC := qSC) hs220 hsW0 hsSC2 maxSkip jPos
  obtain ⟨hle, hwe, hqe, hsce, hlce, hve⟩ := rHyb_encIdx_ast ae G (I := I') (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qQ := qQ) (qSC := qSC) mSlot sampleIdeal hId specialEnc hSpecE
  dsimp only [] at hlg hwg hqg hscg hlcg hvg hle hwe hqe hsce hlce hve
  exact ⟨by hyb_close6 ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC, by hyb_close6 ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC⟩

private theorem rHyb_corruptSender_caps {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (qR : ℕ) (la : Bool) :
    ∀ (Γ : List (HT CK MK AD M C)),
      let c := CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody (I₀ := I₀) (Γ := Γ) ae G 1 1 qR la
      qfCompLen hybOpQ hybOpT hybOpM sL qL c ≤ 6500 ∧
      compOpW hybOpWS c + compSQWeight sW qW c ≤ 20000 := by
  intro Γ
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hL0 := hs220 false; have hL1 := hs220 true; have hW0 := hsW0 false; have hW1 := hsW0 true
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  cases la <;> refine ⟨?_, ?_⟩ <;> first
    | (rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := HOps ae G) (I := I') hybOpQ hybOpT hybOpM sL qL]; auto_ast)
    | (rw [TightAdviceAstBridge.compOpW_eq_ast (O := HOps ae G) (I := I') hybOpWS, TightAdviceAstBridge.compSQWeight_eq_ast (O := HOps ae G) (I := I') sW qW]; auto_ast)

private theorem rHyb_dlIj_caps {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sL sW sSC : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    {qL qW qQ qSC : I₀.Tag → ℕ}
    (hs220 : ∀ b, sL (.inr (.base b)) ≤ 220) (hsW0 : ∀ b, sW (.inr (.base b)) = 0)
    (hsSC2 : ∀ b, sSC (.inr (.base b)) ≤ 2) (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg))))
    (hSpecD : DecSpec ae G sL sW sSC qL qW qQ qSC specialDec) :
    ∀ (Γ : List (HT CK MK AD M C)),
      HybCap ae G sL sW sSC qL qW qQ qSC 34300 90000 24000 105 4 660
        (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la specialDec) ∧
      HybCap ae G sL sW sSC qL qW qQ qSC 32800 90000 24000 105 4 650
        (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la specialDec) := by
  intro Γ
  let I' := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
  have hTM := hybOpT_compLe_hybOpM ae G (I := I') sL qL
  obtain ⟨hlr, hwr, hqr, hscr, hlcr, hvr⟩ := rHyb_receive_ast ae G (I₀ := I₀) (sL := sL) (sW := sW) (sSC := sSC) (qL := qL) (qW := qW) (qQ := qQ) (qSC := qSC) hs220 hsW0 hsSC2 maxSkip jPos mSlot la specialDec hSpecD
  dsimp only [] at hlr hwr hqr hscr hlcr hvr
  exact ⟨by hyb_close6 ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC, by hyb_close6 ae, G, I', sL, sW, sSC, qL, qW, qQ, qSC⟩

private theorem compSQWeight_trCh_le {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sW : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    (hs0 : ∀ b, sW (.inr (.base b)) = 0) (maxSkip jPos mSlot : ℕ)
    (sIdeal : ∀ {Δ}, Expr (HOps ae G) Δ (.prod .nat (.base .ad)) → Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (sEnc : ∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) → Comp (HOps ae G) (I₀.withSamp _) Δ (.base .ct))
    (hId : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod .nat (.base .ad))), compSQWeight sW (fun _ => 0) (sIdeal e) = 1)
    (hEnc : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), compSQWeight sW (fun _ => 0) (sEnc e) = 1) :
    ∀ (Γ : List (HT CK MK AD M C)),
      compSQWeight sW (fun _ => 0) (CryptoGames.FSAEAD.Thm5.Costed.transmitBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sIdeal (some sEnc)) ≤ 3 ∧
      compSQWeight sW (fun _ => 0) (CryptoGames.FSAEAD.Thm5.Costed.challengeBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip jPos mSlot sIdeal (some sEnc)) ≤ 3 := by
  intro Γ
  constructor <;> (dsimp only [CryptoGames.FSAEAD.Thm5.Costed.transmitBody, CryptoGames.FSAEAD.Thm5.Costed.challengeBody,
    CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.genUpToBody,
    CryptoGames.FSAEAD.Thm5.Costed.genStepKcBody, CryptoGames.FSAEAD.Thm5.Costed.encIdxBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compSQWeight]; simp only [hs0, hId, hEnc]; omega)

private theorem compSQWeight_dlIj_zero {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M C) T}
    {sW : (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ}
    (hs0 : ∀ b, sW (.inr (.base b)) = 0) (maxSkip qR jPos mSlot : ℕ) (la : Bool)
    (sDec : ∀ {Δ}, Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) → Comp (HOps ae G) (I₀.withSamp _) Δ (.opt (.base .msg)))
    (hDec : ∀ {Δ} (e : Expr (HOps ae G) Δ (.prod (.prod .nat (.base .ad)) (.base .ct))), compSQWeight sW (fun _ => 0) (sDec e) = 0) :
    ∀ (Γ : List (HT CK MK AD M C)),
      compSQWeight sW (fun _ => 0) (CryptoGames.FSAEAD.Thm5.Costed.deliverBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la (some sDec)) = 0 ∧
      compSQWeight sW (fun _ => 0) (CryptoGames.FSAEAD.Thm5.Costed.injectBody (I₀ := I₀) (Γ := Γ) ae G 1 1 maxSkip qR jPos mSlot la (some sDec)) = 0 := by
  intro Γ
  constructor <;> (dsimp only [CryptoGames.FSAEAD.Thm5.Costed.deliverBody, CryptoGames.FSAEAD.Thm5.Costed.injectBody,
    CryptoGames.FSAEAD.Thm5.Costed.receiveBody, CryptoGames.FSAEAD.Thm5.Costed.prependNewSkippedBody,
    CryptoGames.FSAEAD.Thm5.Costed.genUpToC, CryptoGames.FSAEAD.Thm5.Costed.genUpToBody,
    CryptoGames.FSAEAD.Thm5.Costed.genStepKcBody, CryptoGames.FSAEAD.Thm5.Costed.decIdxBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compSQWeight]; simp only [hs0, hDec, Nat.add_zero])

end SourceBodies

section SlotSaltBodies

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)

private def slotSwSampLSharp :
    (CryptoGames.AEAD.Costed.slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 4200 | .inr (.base false) => 750 | .inr _ => 220

private def slotSwSampWS :
    (CryptoGames.AEAD.Costed.slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp → ℕ
  | .inl () => 34000 | .inr _ => 0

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

private theorem slotSaltEncC_capsS (qSim : ℕ) :
    let c := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
      (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false qSim
    qfCompLen swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110) c ≤ 13900 ∧
    compOpW swOpWS c + compSQWeight (slotSwSampWS C encT) (fun _ => 0) c ≤ 100000 := by
  have hTM := swOpT_compLe_swOpM (ℓ := ℓ) (Pt := Pt) C encT
  refine ⟨?_, ?_⟩
  · rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) swOpQ swOpT swOpM (slotSwSampLSharp C encT) _]; auto_ast
  · rw [TightAdviceAstBridge.compOpW_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) swOpWS,
        TightAdviceAstBridge.compSQWeight_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) (slotSwSampWS C encT) _]; auto_ast

private theorem slotSaltDecC_capsS (nf : Bool) (qSim : ℕ) :
    let c := CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltDecC (Γ := [])
      (Pt := Pt) C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 nf false qSim
    qfCompLen swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110) c ≤ 11500 ∧
    compOpW swOpWS c + compSQWeight (slotSwSampWS C encT) (fun _ => 0) c ≤ 100000 := by
  have hTM := swOpT_compLe_swOpM (ℓ := ℓ) (Pt := Pt) C encT
  cases nf <;> refine ⟨?_, ?_⟩ <;> first
    | (rw [TightAdviceAstBridge.qfCompLen_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) swOpQ swOpT swOpM (slotSwSampLSharp C encT) _]; auto_ast)
    | (rw [TightAdviceAstBridge.compOpW_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) swOpWS,
          TightAdviceAstBridge.compSQWeight_eq_ast (O := CryptoGames.AEAD.Costed.saltWireOps C clampedProtoSignalCodec ℓ encT defaultIdOf 1) (slotSwSampWS C encT) _]; auto_ast)

end SlotSaltBodies

/-! ## §3b. Leaf-Weighted `substQueryComp` Transfer (`compLeafNodes`, `liftCompLen_substQueryComp_ultra`) -/

section UltraSubst

private def compLeafNodes {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => 1
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => compLeafNodes c + compLeafNodes k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compLeafNodes b

private theorem two_mul_compLeafNodes_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      2 * compLeafNodes c ≤ compSmallCtrlNodes c + compLoopCtrlNodes c + 1 := by
  intro _ _ c; induction c <;> (dsimp only [compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]; omega)

private theorem compLeafNodes_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ρ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compLeafNodes (c.renameM ρ) = compLeafNodes c := by
  intro _ Δ _ ρ c; induction c generalizing Δ <;> simp only [Comp.renameM, compLeafNodes, *]

private theorem compLeafNodes_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compLeafNodes (liftStaticC c) = compLeafNodes c := by
  intro _ _ c; induction c <;> simp only [liftStaticC, compLeafNodes, *]

private theorem compLeafNodes_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compLeafNodes (compilePureAuxComp M c) =
        compLeafNodes c +
          compSQWeight (fun s => compLeafNodes (M.sampMacro s))
            (fun g => compLeafNodes (M.queryMacro g)) c := by
  intro _ _ c; induction c <;> simp only [compilePureAuxComp, callMacroAux, compLeafNodes,
    compSQWeight, compLeafNodes_renameM] <;> omega

private theorem liftExprLen_pair_le' {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ) (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ : List (Ty S)} {a b : Ty S} (ea : Expr O Γ a) (eb : Expr O Γ b) :
    liftExprLen tbl opL qL_op (.pair ea eb) ≤ liftExprLen tbl opL qL_op ea + liftExprLen tbl opL qL_op eb + 42 := by
  cases h : qFree tbl (.pair ea eb) with
  | true =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [liftExprLen_of_qFree _ _ _ _ h, liftExprLen_of_qFree _ _ _ _ ha, liftExprLen_of_qFree _ _ _ _ hb]
    dsimp only [tightExprLen]; omega
  | false => (conv_lhs => unfold liftExprLen); simp only [h, Bool.false_eq_true, ↓reduceIte]; omega

private theorem liftExprLen_cons_le' {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (opL : O.Op → ℕ) (qL_op : {o : O.Op // (tbl o).isSome = true} → ℕ)
    {Γ : List (Ty S)} {a : Ty S} (ea : Expr O Γ a) (eb : Expr O Γ a.list) :
    liftExprLen tbl opL qL_op (.cons ea eb) ≤ liftExprLen tbl opL qL_op ea + liftExprLen tbl opL qL_op eb + 52 := by
  cases h : qFree tbl (.cons ea eb) with
  | true =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    rw [liftExprLen_of_qFree _ _ _ _ h, liftExprLen_of_qFree _ _ _ _ ha, liftExprLen_of_qFree _ _ _ _ hb]
    dsimp only [tightExprLen]; omega
  | false => (conv_lhs => unfold liftExprLen); simp only [h, Bool.false_eq_true, ↓reduceIte]; omega

private theorem liftCompLen_substQueryComp_ultra {S : Sig} {O : Ops S} {ι₁ ι₂ ι' : Type}
    {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂} {T' : OracleSpec ι'}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
    (E₁ : TEmbed T₁ T') (E₂ : TEmbed T₂ T') (tbl : OpQTbl O T')
    (stbl₁ : SampQTbl I₁ T') (stbl₂ : SampQTbl I₂ T')
    (hSt1 : ∀ s, (stbl₁ s).isSome = false)
    (opL opW : O.Op → ℕ) (sL : ℕ)
    (qL₁ : (withOpQ I₁ E₁ tbl stbl₁).Tag → ℕ) (qL₂ : (withOpQ I₂ E₂ tbl stbl₂).Tag → ℕ)
    (hqOp : ∀ g, qL₂ (.inl g) = qL₁ (.inl g))
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)}, Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hMapSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)),
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (mapSamp s e) ≤
        liftExprLen tbl opL (fun g => qL₂ (.inl g)) e + sL + (if qFree tbl e then 0 else 12))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (qCap : I₁.Tag → ℕ) (hqImpl : ∀ g, liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (qImpl g) ≤ qCap g)
    (rCap : ℕ) (hr15 : 15 ≤ rCap) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u} {rExpr : Expr O Δ rStTy},
      SmallEnvMap tbl opL opW envMap →
      liftExprLen tbl opL (fun g => qL₂ (.inl g)) rExpr ≤ rCap →
      (c : Comp O I₁ Γ t) →
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂ (substQueryComp mapSamp qImpl envMap rExpr c) ≤
        liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c + compQWeight qCap c +
          9 * compVarCount c + (78 + rCap) * compLeafNodes c + 12 * compSmallCtrlNodes c +
          (900 + rCap) * compLoopCtrlNodes c := by
  have hfn : (fun g => qL₂ (.inl g)) = (fun g => qL₁ (.inl g)) := funext hqOp
  intro Γ Δ t envMap rExpr hEnv hrL c
  have hNoQ : ∀ {Γ' Δ' : List (Ty S)} {t' : Ty S} {em : ∀ ⦃u⦄, Var Γ' u → Expr O Δ' u}
      {rE : Expr O Δ' rStTy} (hE : SmallEnvMap tbl opL opW em)
      (hR : liftExprLen tbl opL (fun g => qL₂ (.inl g)) rE ≤ rCap)
      (c' : Comp O I₁ Γ' t') (hloop : 1 ≤ compLoopCtrlNodes c')
      (hc0 : c'.queries (fun _ => 1) (fun _ => 0) = 0),
      liftCompLen I₂ E₂ tbl stbl₂ opL sL qL₂
        (.bind (substNoQueryComp mapSamp em c' hc0) (.ret (.pair (.var .zero) (exprWk1 rE)))) ≤
        liftCompLen I₁ E₁ tbl stbl₁ opL sL qL₁ c' + compQWeight qCap c' + 9 * compVarCount c' +
          (78 + rCap) * compLeafNodes c' + 12 * compSmallCtrlNodes c' + (900 + rCap) * compLoopCtrlNodes c' := by
    intro _ _ t' em rE hE hR c' hloop hc0
    have hnq := liftCompLen_substNoQueryComp_le E₁ E₂ tbl stbl₁ stbl₂ hSt1 opL opW sL qL₁ qL₂ hqOp mapSamp hMapSamp hE c' hc0
    have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := t') rE) ≤ rCap := by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hR
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (t' :: _) t') (exprWk1 rE)
    rw [liftExprLen_of_qFree _ _ _ (.var .zero) rfl] at hp
    have h12 : 12 * compCtrlNodes c' + (54 + rCap) ≤ 12 * compSmallCtrlNodes c' + (900 + rCap) * compLoopCtrlNodes c' := by
      rw [compCtrlNodes_eq_small_add_loop c', Nat.mul_add]
      have h3 : 54 + rCap ≤ (888 + rCap) * compLoopCtrlNodes c' := (by omega : 54 + rCap ≤ 888 + rCap).trans (Nat.le_mul_of_pos_right _ hloop)
      have h2 : 12 * compLoopCtrlNodes c' + (888 + rCap) * compLoopCtrlNodes c' = (900 + rCap) * compLoopCtrlNodes c' := by ring
      omega
    dsimp only [liftCompLen]; dsimp only [tightExprLen] at hp; omega
  induction c generalizing Δ rExpr with
  | ret e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    rw [hfn] at hp hrL ⊢; omega
  | bind c k ihc ihk =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    have h1 := ihc hEnv hrL
    have h2 := ihk (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    simp only [Nat.mul_add, Nat.mul_one]; omega
  | sample s e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    have he := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv e
    have hms := hMapSamp s (substExpr envMap e)
    have hwk : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (exprWk1 (a := I₁.smp.sTy s) rExpr) ≤ rCap := by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (I₁.smp.sTy s :: Δ) (I₁.smp.sTy s)) (exprWk1 rExpr)
    have hv : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var .zero : Expr O (I₁.smp.sTy s :: Δ) _) = 6 := by rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    simp only [hSt1 s, Bool.false_eq_true, ↓reduceDIte, hfn, qFree_substExpr tbl hEnv e] at *
    omega
  | query g e =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes, callBinaryComp]
    rw [liftCompLen_renameM]
    have hp := liftExprLen_pair_le' tbl opL (fun g' => qL₂ (.inl g')) (substExpr envMap e) rExpr
    have he := liftExprLen_substExpr_le tbl opL opW (fun g' => qL₁ (.inl g')) hEnv e
    have hq := hqImpl g
    have h1 : liftExprLen tbl opL (fun g' => qL₂ (.inl g')) (.snd (.var .zero) : Expr O (.prod (I₁.dom g) rStTy :: Δ) _) = 15 := by rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    have h2 : liftExprLen tbl opL (fun g' => qL₂ (.inl g')) (.fst (.var (.succ .zero)) : Expr O (rStTy :: .prod (I₁.dom g) rStTy :: Δ) _) = 15 := by rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
    rw [hfn] at hp hrL h1 h2 ⊢; omega
  | ite b c d ihc ihd =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    have hb := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv b
    have h1 := ihc hEnv hrL; have h2 := ihd hEnv hrL
    have hLf : (78 + rCap) * (compLeafNodes c + compLeafNodes d) = (78 + rCap) * compLeafNodes c + (78 + rCap) * compLeafNodes d := by ring
    have hL : (900 + rCap) * (compLoopCtrlNodes c + compLoopCtrlNodes d) = (900 + rCap) * compLoopCtrlNodes c + (900 + rCap) * compLoopCtrlNodes d := by ring
    rw [hfn, qFree_substExpr tbl hEnv b]; omega
  | caseOpt x n s ihn ihs =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    have hx := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv x
    have h1 := ihn hEnv hrL
    have h2 := ihs (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have hLf : (78 + rCap) * (compLeafNodes n + compLeafNodes s) = (78 + rCap) * compLeafNodes n + (78 + rCap) * compLeafNodes s := by ring
    have hL : (900 + rCap) * (compLoopCtrlNodes n + compLoopCtrlNodes s) = (900 + rCap) * compLoopCtrlNodes n + (900 + rCap) * compLoopCtrlNodes s := by ring
    rw [hfn, qFree_substExpr tbl hEnv x]; omega
  | caseSum x n s ihn ihs =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    have hx := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv x
    have h1 := ihn (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have h2 := ihs (smallEnvMap_liftEnv1 hEnv) (rExpr := exprWk1 rExpr) (by dsimp only [exprWk1]; rw [liftExprLen_renameM]; exact hrL)
    have hLf : (78 + rCap) * (compLeafNodes n + compLeafNodes s) = (78 + rCap) * compLeafNodes n + (78 + rCap) * compLeafNodes s := by ring
    have hL : (900 + rCap) * (compLoopCtrlNodes n + compLoopCtrlNodes s) = (900 + rCap) * compLoopCtrlNodes n + (900 + rCap) * compLoopCtrlNodes s := by ring
    rw [hfn, qFree_substExpr tbl hEnv x]; omega
  | iter K x b ih =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap x) rExpr
    have hx := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv x
    have h1 := ih (smallEnvMap_liftEnvFst hEnv) (rExpr := .snd (.var .zero)) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    have hL : (900 + rCap) * (compLoopCtrlNodes b + 1) = (900 + rCap) * compLoopCtrlNodes b + (900 + rCap) := by ring
    rw [hfn] at hp hrL ⊢; split_ifs <;> omega
  | foldM K l z f ih =>
    dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
    have hz := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv z
    have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (substExpr envMap z) rExpr
    have h1 := ih (smallEnvMap_liftEnvFold hEnv) (rExpr := .snd (.var (.succ .zero))) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
    have hL : (900 + rCap) * (compLoopCtrlNodes f + 1) = (900 + rCap) * compLoopCtrlNodes f + (900 + rCap) := by ring
    rw [hfn] at hp hrL ⊢; split_ifs <;> omega
  | @findM _ tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ tElem.opt) rExpr
      rw [liftExprLen_of_qFree _ _ _ .none rfl] at hp; dsimp only [tightExprLen] at hp
      have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) = (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
      omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.findM (K + 1) l p) (by dsimp only [compLoopCtrlNodes]; omega) hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ tElem.opt) rExpr
        let accTy := Ty.prod tElem.opt rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv) (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy)) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        have hn : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.none : Expr O Δ (.opt tElem)) = 4 := by rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hq0 : qFree tbl (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) (.opt tElem)) = true := rfl
        have hc1 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.fst (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) (.opt tElem)) = 15 := by rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc2 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.var (.succ (.succ .zero)) : Expr O (tElem :: tElem :: accTy :: Δ) accTy) = 6 := by rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hc3 : liftExprLen tbl opL (fun g => qL₂ (.inl g)) (.pair (.ite (.fst (.var .zero)) (.some (.var (.succ .zero))) .none) (.snd (.var .zero)) : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) accTy) = 80 := by rw [liftExprLen_of_qFree _ _ _ _ rfl]; rfl
        have hL : (900 + rCap) * (compLoopCtrlNodes p + 1) = (900 + rCap) * compLoopCtrlNodes p + (900 + rCap) := by ring
        rw [hfn] at hp hrL hn; rw [hq0, hc1, hc2, hc3, hfn]; split_ifs <;> omega
  | @anyM _ tElem K l p ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
      rw [liftExprLen_of_qFree _ _ _ (.bool false) rfl] at hp; dsimp only [tightExprLen] at hp
      simp only [Nat.mul_add, Nat.mul_one]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.anyM (K + 1) l p) (by dsimp only [compLoopCtrlNodes]; omega) hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool false : Expr O Δ .bool) rExpr
        let accTy := Ty.prod .bool rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv) (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy)) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        rw [hfn] at hp hrL ⊢; generalize (fun g => qL₁ (.inl g)) = f₁ at hl hp hrL ⊢
        rw [liftExprLen_of_qFree _ _ _ (.bool false) rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ (.fst (.var (.succ .zero))) rfl, liftExprLen_of_qFree _ _ _ (.var (.succ .zero)) rfl]
        simp only [tightExprLen, Nat.mul_add, Nat.mul_one] at hp ⊢; split_ifs <;> omega
  | @mapM _ tElem uElem K l f ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
      rw [liftExprLen_of_qFree _ _ _ .nil rfl] at hp; dsimp only [tightExprLen] at hp
      simp only [Nat.mul_add, Nat.mul_one]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.mapM (K + 1) l f) (by dsimp only [compLoopCtrlNodes]; omega) hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.nil : Expr O Δ uElem.list) rExpr
        let accTy := Ty.prod uElem.list rStTy
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv) (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy)) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        rw [hfn] at hp hrL ⊢; generalize (fun g => qL₁ (.inl g)) = f₁ at hl hp hrL ⊢
        rw [liftExprLen_of_qFree _ _ _ .nil rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ (.fst (.var .zero)) rfl, liftExprLen_of_qFree _ _ _ .nil rfl,
          liftExprLen_of_qFree _ _ _ (.pair (.cons (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))) rfl,
          liftExprLen_of_qFree _ _ _ (.pair (.var .zero) (.snd (.var (.succ .zero)))) rfl,
          liftExprLen_of_qFree _ _ _ (.cons (.var .zero) (.var (.succ .zero))) rfl]
        simp only [tightExprLen, Nat.mul_add, Nat.mul_one] at hp ⊢; split_ifs <;> omega
  | @consumeFirstM _ tElem K l p mk ih =>
    cases K with
    | zero =>
      dsimp only [substQueryComp, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
      have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ (.prod .bool tElem.list)) rExpr
      rw [liftExprLen_of_qFree _ _ _ (.pair (.bool false) .nil) rfl] at hp; dsimp only [tightExprLen] at hp
      simp only [Nat.mul_add, Nat.mul_one]; omega
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact hNoQ hEnv hrL (.consumeFirstM (K + 1) l p mk) (by dsimp only [compLoopCtrlNodes]; omega) hc0
      · dsimp only [liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
        have hl := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) hEnv l
        let innerTy := Ty.prod .bool tElem.list
        let accTy := Ty.prod innerTy rStTy
        have hmk := liftExprLen_substExpr_le tbl opL opW (fun g => qL₁ (.inl g)) (smallEnvMap_liftEnvMk3 (y := .prod .bool rStTy) (x := accTy) hEnv) mk
        have hp := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool false) .nil : Expr O Δ innerTy) rExpr
        have h1 := ih (smallEnvMap_liftEnvPred2 (a := tElem) (x := accTy) hEnv) (rExpr := (.snd (.var (.succ .zero)) : Expr O (tElem :: accTy :: Δ) rStTy)) (by rw [liftExprLen_of_qFree _ _ _ _ rfl]; exact hr15)
        let mk' := substExpr (liftEnvMk3 (a := tElem) (y := .prod .bool rStTy) (x := accTy) envMap) mk
        let tailE : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) tElem.list := .snd (.fst (.var (.succ (.succ .zero))))
        let stE : Expr O (.prod .bool rStTy :: tElem :: accTy :: Δ) rStTy := .snd (.var .zero)
        have hmkP := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.pair (.bool true) (.cons mk' tailE)) stE
        have hmkP2 := liftExprLen_pair_le' tbl opL (fun g => qL₂ (.inl g)) (.bool true) (.cons mk' tailE)
        have hmkC := liftExprLen_cons_le' tbl opL (fun g => qL₂ (.inl g)) mk' tailE
        rw [hfn] at hp hrL hmkP hmkP2 hmkC ⊢
        generalize (fun g => qL₁ (.inl g)) = f₁ at hl hmk hp hrL hmkP hmkP2 hmkC ⊢
        rw [liftExprLen_of_qFree _ _ _ (.pair (.bool false) .nil) rfl] at hp
        rw [liftExprLen_of_qFree _ _ _ stE rfl] at hmkP
        rw [liftExprLen_of_qFree _ _ _ (.bool true) rfl] at hmkP2
        rw [liftExprLen_of_qFree _ _ _ tailE rfl] at hmkC
        rw [liftExprLen_of_qFree _ _ _ (.fst (.fst (.var (.succ .zero)))) rfl,
          liftExprLen_of_qFree _ _ _ (.pair (.pair (.bool true) (.cons (.var .zero) (.snd (.fst (.var (.succ .zero)))))) (.snd (.var (.succ .zero)))) rfl,
          liftExprLen_of_qFree _ _ _ (.fst (.var .zero)) rfl,
          liftExprLen_of_qFree _ _ _ (.pair (.pair (.bool false) (.cons (.var (.succ .zero)) (.snd (.fst (.var (.succ (.succ .zero))))))) (.snd (.var .zero))) rfl,
          liftExprLen_of_qFree _ _ _ (.snd (.fst (.var .zero))) rfl, liftExprLen_of_qFree _ _ _ .nil rfl,
          liftExprLen_of_qFree _ _ _ (.cons (.var .zero) (.var (.succ .zero))) rfl,
          liftExprLen_of_qFree _ _ _ (.pair (.pair (.fst (.fst (.var (.succ .zero)))) (.var .zero)) (.snd (.var (.succ .zero)))) rfl]
        simp only [tightExprLen, Nat.mul_add, Nat.mul_one, mk', tailE, stE] at hp hmkP hmkP2 hmkC ⊢
        split_ifs <;> omega

end UltraSubst

/-! ## §4. Sharp Router Macro Bounds (`routerQueryMacroExt_liftLen_sharp_val`, `routerQueryMacroExt_opW_and_ops`) -/

section RouterMacroBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {lam : Pt}

/-- Sharp per-tag lifted-length cap for `routerQueryMacroExt` (at `sL = 200`, `chalLen = 1100`). -/
@[expose] def routerQLenCap : FSHdrTag → ℕ
  | .tr => 116000 | .ch => 119000 | .cs => 24000 | .cr => 7000 | .dl => 152000 | .ij => 146000

/-- Sharp `qFree`-aware per-tag lifted-length cap values (definitionally equal to
`TightAdviceOuterDFRouter.routerQLenCapSharp`). -/
@[expose] def routerQLenCapSharpVal : FSHdrTag → ℕ
  | .tr => 92000 | .ch => 94000 | .cs => 17000 | .cr => 5000 | .dl => 125000 | .ij => 122000

/-- Sharp per-tag `compOpW` cap for `routerQueryMacroExt`. -/
@[expose] def routerQOpWCap : FSHdrTag → ℕ
  | .tr => 450000 | .ch => 450000 | .cs => 60000 | .cr => 5000 | .dl => 420000 | .ij => 420000

private def slotPhantomTEmbed :
    TEmbed (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)) where
  emb | .inl t => .inl t | .inr _ => .inl 0
  cast | .inl _, a => a | .inr (Sum.inl _), _ => none | .inr (Sum.inr _), _ => none

private def multiFsPhantomTEmbed :
    TEmbed (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ))
      (unifSpec + (sessPrimSpec ℓ Pt + FsG Pt ℓ)) where
  emb | .inl t => .inl t | .inr ⟨_, q⟩ => .inr (.inr q)
  cast | .inl _, a => a | .inr ⟨_, _⟩, a => a

private theorem qfExprLen_of_qFree_eq {S : Sig} {O : Ops S} (qOp : O.Op → Bool)
    (tOpL mOpL : O.Op → ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (hq : exprQFree qOp e = true) :
    qfExprLen qOp tOpL mOpL e = tightExprLen tOpL e := by
  cases e <;> (unfold qfExprLen; simp only [hq, ↓reduceIte])

set_option maxHeartbeats 600000 in
private theorem slotOtccaImplExt_liftLen_sharp (stage : Bool) (qSim : ℕ)
    (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) :
    ∀ (g : OTCCATag),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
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
    intro s; rcases s with ⟨⟩ | s
    · exact qf_sampleIdeal pe _ Eslot qLS (fun _ => rfl) (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit) (fun b => by
        cases b <;> (change 4 + 200 + 0 ≤ 220; decide))
    · rcases s with _ | _ | b
      · change 4 + 200 + 0 ≤ 220; decide
      · change 4 + 200 + 0 ≤ 220; decide
      · cases b
        · exact qf_sampleMsgKey pe _ Eslot qLS (fun _ => rfl) (fun b' => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b') .unit) (fun b' => by
            cases b' <;> (change 4 + 200 + 0 ≤ 220; decide))
        · change 4 + 200 + 0 ≤ 220; decide
  have hQry : ∀ g,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLS
        ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) ≤ 110 := fun g => by
    cases g <;> (dsimp only [slotSwMacroBundleExt, slotSwMacroBundle, liftStaticC, liftStaticE, liftCompLen, qLS, noQuerySlotQL, liftExprLen, qFree, tightExprLen]; simp only [↓reduceIte]; omega)
  have hStep : ∀ {Γ t} (c : Comp _ _ Γ t) (B : ℕ),
      qfCompLen swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110) c ≤ B →
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
        (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) ≤ B :=
    fun c _ hB => (liftCompLen_liftNoQuerySlotCompExt_le Eslot 200 chalLen _).trans
      ((liftCompLen_compilePureComp_le_qf (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLS
        swOpQ swOpT swOpM (slotSwSampLSharp C encT) (fun _ => 110)
        (fun o hq => (swOpMacroExt_qf pe o).1 hq) (fun o hq => (swOpMacroExt_qf pe o).2.1 hq)
        (fun o => (swOpMacroExt_qf pe o).2.2) hSmp hQry c).trans hB)
  intro g; cases g with
  | enc =>
    have hL1' := (le_of_eq (liftCompLen_renameM _ _ _ _ _ _ _ (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.renId2 (Γ := [(saltSlotStAtomTy ℓ Pt).tbl])) _)).trans
      (hStep _ 13900 (slotSaltEncC_capsS (ℓ := ℓ) (Pt := Pt) C encT qSim).1)
    dsimp only [slotOtccaImplExt, slotOtccaLenSharp, liftCompLen]
    refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hL1' _) _) _) _).trans ?_
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
  | dec =>
    have hL1' := (le_of_eq (liftCompLen_renameM _ _ _ _ _ _ _ (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.renId2 (Γ := [(saltSlotStAtomTy ℓ Pt).tbl])) _)).trans
      (hStep _ 11500 (slotSaltDecC_capsS (ℓ := ℓ) (Pt := Pt) C encT stage qSim).1)
    dsimp only [slotOtccaImplExt, slotOtccaLenSharp, liftCompLen]
    refine (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hL1' _) _) _) _).trans ?_
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega

private theorem slotOtccaImplExt_opW_ops (hℓ : ℓ < 10 ^ 6) (stage : Bool) (qSim : ℕ) :
    ∀ (g : OTCCATag),
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g) ≤ 105000 ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g) := by
  have hId := opW_ops_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ
    (I := slotOtccaTargetIface ℓ Pt) (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit) (fun b => by cases b <;> rfl) (fun b => by cases b <;> trivial)
  have hMK := opW_ops_sampleMsgKey (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
    (I := slotOtccaTargetIface ℓ Pt) (Γ := [.unit]) (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit) (fun b => by cases b <;> rfl) (fun b => by cases b <;> trivial)
  have hSmp : ∀ s,
      compOpW (dynOpW (fsOpWS ℓ)) ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ slotSwSampWS C encT s ∧
      CompOps fsSmallHmacOpExt ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) := by
    intro s; rcases s with ⟨⟩ | s
    · exact ⟨(le_of_eq (compOpW_liftStaticC (dynOpW (fsOpWS ℓ)) _)).trans hId.1, compOps_liftStaticC (fun _ h => h) _ hId.2⟩
    · rcases s with _ | _ | b
      · exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
      · exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
      · cases b
        · exact ⟨(le_of_eq (compOpW_liftStaticC (dynOpW (fsOpWS ℓ)) _)).trans hMK.1.le, compOps_liftStaticC (fun _ h => h) _ hMK.2⟩
        · exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
  have hStep : ∀ {Γ t} (c : Comp _ _ Γ t),
      compOpW swOpWS c + compSQWeight (slotSwSampWS C encT) (fun _ => 0) c ≤ 100000 →
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) ≤ 100000 ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) :=
    fun c hW => ⟨(compOpW_liftNoQuerySlotCompExt_le _).trans ((compOpW_compilePureComp_le (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) (dynOpW (fsOpWS ℓ)) swOpWS (slotSwSampWS C encT) (fun _ => 0)
        (fun o => (swOpMacroExt_opW_ops hℓ o).1) (fun s => (hSmp s).1) (fun g => by cases g <;> rfl) c).trans hW),
      compOps_liftNoQuerySlotCompExt _ (compOps_compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) fsSmallHmacOpExt
        (fun o => (swOpMacroExt_opW_ops hℓ o).2) (fun s => (hSmp s).2) (fun g => by cases g <;> exact compOps_liftStaticC (fun _ h => h) _ trivial) c)⟩
  intro g; cases g with
  | enc =>
    obtain ⟨hW, hH⟩ := hStep _ (slotSaltEncC_capsS (ℓ := ℓ) (Pt := Pt) C encT qSim).2
    refine ⟨?_, ?_⟩
    · dsimp only [slotOtccaImplExt, compOpW, exprOpW]; erw [compOpW_renameM]; omega
    · dsimp only [slotOtccaImplExt, CompOps, ExprOps]
      exact ⟨⟨trivial, trivial⟩, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 hH, trivial, trivial, trivial, trivial⟩
  | dec =>
    obtain ⟨hW, hH⟩ := hStep _ (slotSaltDecC_capsS (ℓ := ℓ) (Pt := Pt) C encT stage qSim).2
    refine ⟨?_, ?_⟩
    · dsimp only [slotOtccaImplExt, compOpW, exprOpW]; erw [compOpW_renameM]; omega
    · dsimp only [slotOtccaImplExt, CompOps, ExprOps]
      exact ⟨⟨trivial, trivial⟩, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 hH, trivial, trivial, trivial, trivial⟩

omit [Zero Pt] [SampleableType Pt] in
private theorem routerQueryMacroExt_common_steps :
    let Iprg := (CryptoGames.PRG.Costed.prgIface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)).withSamp
        (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    let Imul := CryptoGames.OTCCA.Costed.otccaIface
        (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
        (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    let sLP : (Iprg.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
      | .inl (.inl e) => nomatch e | .inl (.inr ()) => 4200 | .inr _ => 220
    let sWP : (Iprg.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
      | .inl (.inl e) => nomatch e | .inl (.inr ()) => 34000 | .inr _ => 0
    let sLM : (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
      | .inl () => 4200 | .inr _ => 220
    let sWM : (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
      | .inl () => 34000 | .inr _ => 0
    let sSCM : (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
      | .inl () => 10 | .inr _ => 2
    let qWSlot : Imul.Tag → ℕ := fun | .enc => slotOtccaLenSharp .enc | .dec => slotOtccaLenSharp .dec
    let sIdealP : ∀ {Δ}, Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod .nat (.base .ad)) → Comp _ (Iprg.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.base .ct) :=
      fun a => Comp.sample (I := Iprg.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) (Sum.inl (Sum.inr ())) a
    let sIdealM : ∀ {Δ}, Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod .nat (.base .ad)) → Comp _ (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.base .ct) :=
      fun a => Comp.sample (I := Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) (Sum.inl ()) a
    let sEncM : ∀ {Δ}, Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) → Comp _ (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.base .ct) :=
      fun iam => .bind (Comp.query CryptoGames.OTCCA.Costed.OtccaTag.enc iam) (.caseOpt (.var .zero) (sIdealM (.fst (exprWk1 iam))) (.ret (.var .zero)))
    let sDecM : ∀ {Δ}, Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) → Comp _ (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (.base .msg)) :=
      fun iae => Comp.query (I := Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
    IdealSpec (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) sLP sWP (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) sIdealP ∧
    EncSpec (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) sLP sWP (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (some (fun x => sIdealP (.fst x))) ∧
    DecSpec (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) sLP sWP (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (some (fun _ => .ret .none)) ∧
    IdealSpec (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) sLM sWM sSCM (fun _ => 110) (fun _ => 0) qWSlot (fun _ => 2) sIdealM ∧
    EncSpec (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) sLM sWM sSCM (fun _ => 110) (fun _ => 0) qWSlot (fun _ => 2) (some sEncM) ∧
    DecSpec (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) sLM sWM sSCM (fun _ => 110) (fun _ => 0) qWSlot (fun _ => 2) (some sDecM) := by
  have hFstQf : ∀ {Δ a b} (x : Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod a b)),
      qfExprLen hybOpQ hybOpT hybOpM (.fst x) ≤ qfExprLen hybOpQ hybOpT hybOpM x + 21 := by
    intro _ _ _ x; change (if exprQFree hybOpQ x = true then tightExprLen hybOpT x + 9 else qfExprLen hybOpQ hybOpT hybOpM x + 21) ≤ _
    split_ifs with hq
    · rw [qfExprLen_of_qFree_eq hybOpQ hybOpT hybOpM x hq]; omega
    · omega
  refine ⟨fun e => ⟨by change qfExprLen _ _ _ e + 4200 + 6 ≤ _; omega, by change exprOpW _ e + 34000 ≤ _; exact le_rfl, le_rfl, by show 1 + 1 ≤ 11; decide, le_rfl, Nat.le_add_right _ _⟩,
    ?_, ?_,
    fun e => ⟨by change qfExprLen _ _ _ e + 4200 + 6 ≤ _; omega, by change exprOpW _ e + 34000 ≤ _; exact le_rfl, le_rfl, by show 1 + 10 ≤ 11; decide, le_rfl, Nat.le_add_right _ _⟩,
    ?_, ?_⟩
  · intro _ h _ e; cases h; have := hFstQf e
    exact ⟨by change qfExprLen _ _ _ (.fst e) + 4200 + 6 ≤ _; omega, by change exprOpW _ e + 34000 ≤ _; omega, Nat.zero_le _, by show 1 + 1 ≤ 17; decide, le_rfl, by show exprVarCount e + exprOpW _ e ≤ _; omega⟩
  · intro _ h _ _; cases h
    exact ⟨by show 4 ≤ _ + 150; omega, Nat.zero_le _, Nat.zero_le _, by show 1 + 0 ≤ 5; decide, le_rfl, Nat.zero_le _⟩
  · intro _ h Δ e; cases h
    have hR := qfExprLen_renameM hybOpQ hybOpT hybOpM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e
    have hFst := (hFstQf (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e)).trans (by rw [hR])
    have hRV := exprVarCount_renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e
    have hRO := exprOpW_renameM hybOpVarS (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e
    have hRW := exprOpW_renameM hybOpWS (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e
    refine ⟨?_, ?_, by show 14400 + (0 + 0) ≤ 14400; omega, by show 5 + 12 ≤ 17; decide, le_rfl, ?_⟩
    · dsimp only [qfCompLen, exprWk1]
      have h2 : (qfExprLen hybOpQ hybOpT hybOpM e + 110 + 6) + (6 + (qfExprLen hybOpQ hybOpT hybOpM (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e).fst + 4200 + 6) + 6 + 21) + 6 ≤ 2 * qfExprLen hybOpQ hybOpT hybOpM e + 4550 := by omega
      exact h2
    · dsimp only [compOpW, exprOpW, compSQWeight, exprWk1]
      have h2 : exprOpW hybOpWS e + (0 + exprOpW hybOpWS (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e) + 0) + (0 + (34000 + 0)) ≤ 2 * exprOpW hybOpWS e + 34000 := by rw [hRW]; omega
      exact h2
    · dsimp only [compVarCount, exprVarCount, compOpW, exprOpW, exprWk1]
      have h2 : (exprVarCount e + (1 + exprVarCount (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e) + 1)) + (exprOpW hybOpVarS e + (0 + exprOpW hybOpVarS (Expr.renameM (Δ := .opt (.base CryptoGames.FSAEAD.Costed.FSort.ct) :: Δ) (fun ⦃_⦄ v => Var.succ v) e) + 0)) ≤ 2 * (exprVarCount e + exprOpW hybOpVarS e) + 30 := by rw [hRV, hRO]; omega
      exact h2
  · intro _ h _ e; cases h
    exact ⟨by change qfExprLen _ _ _ e + 110 + 6 ≤ _; omega, by change exprOpW _ e + 0 ≤ _; omega,
      by show 12000 ≤ 12000; exact le_rfl, by show 1 + 2 ≤ 5; decide, le_rfl, Nat.le_add_right _ _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Unconditional sharp `qFree`-aware lifted-length bound on `routerQueryMacroExt` across all 6 tags. -/
theorem routerQueryMacroExt_liftLen_sharp_val (stage la : Bool) (j qR : ℕ)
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
        routerQLenCapSharpVal g := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  let N := authHopCutoff maxForwardJumps qR la
  let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0
  let mSlotR := if stage then N else 0
  let Iprg := (CryptoGames.PRG.Costed.prgIface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)).withSamp
      (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  let Imul := CryptoGames.OTCCA.Costed.otccaIface
      (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  let sLP : (Iprg.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl (.inl e) => nomatch e | .inl (.inr ()) => 4200 | .inr _ => 220
  let sWP : (Iprg.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl (.inl e) => nomatch e | .inl (.inr ()) => 34000 | .inr _ => 0
  let sLM : (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 4200 | .inr _ => 220
  let sWM : (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 34000 | .inr _ => 0
  let sSCM : (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 10 | .inr _ => 2
  let sLCM : (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 1 | .inr _ => 0
  let qWSlot : Imul.Tag → ℕ := fun | .enc => slotOtccaLenSharp .enc | .dec => slotOtccaLenSharp .dec
  let qLCoin : (withOpQ (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ)) (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none)).Tag → ℕ :=
    fun | .inl g₁ => dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g₁ | .inr (.inl s) => nomatch s.2 | .inr (.inr g₀) => nomatch g₀
  let Eslot := slotPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
  let qL100 : (withOpQ (slotOtccaTargetIface ℓ Pt) Eslot (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none)).Tag → ℕ :=
    fun | .inl g₁ => dynOpQL (fsTbl ℓ Pt pe C encT) fsOpQLS g₁ | .inr (.inl s) => nomatch s.2 | .inr (.inr _) => 100
  have hPrgSmp : ∀ s, liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
      (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLCoin
      ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ sLP s := by
    intro s; rcases s with (e | ⟨⟩) | s
    · exact nomatch e
    · exact qf_sampleIdeal pe _ _ qLCoin (fun _ => rfl) (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (.base b) .unit) (fun b => by
        cases b <;> (change 4 + 200 + 0 ≤ 220; decide))
    · rcases s with _ | _ | b
      · change 4 + 200 + 0 ≤ 220; decide
      · change 4 + 200 + 0 ≤ 220; decide
      · cases b <;> (change 4 + 200 + 0 ≤ 220; decide)
  have hMultiSmp : ∀ s,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL100 ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ sLM s ∧
      compQWeight slotOtccaLenSharp ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = 0 ∧
      compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) + 1 ≤ sSCM s ∧
      compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = sLCM s ∧
      compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ 2 * sSCM s := by
    intro s; rcases s with u | s
    · cases u
      refine ⟨qf_sampleIdeal pe _ Eslot qL100 (fun _ => rfl) (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit) (fun b => by
          cases b <;> (change 4 + 200 + 0 ≤ 220; decide)),
        rfl, by dsimp only [multiMacroBundleExt, multiMacroBundle]; erw [compSmallCtrlNodes_liftStaticC]; dsimp only [sampleIdealComp, sampleU64Comp, compSmallCtrlNodes, sSCM]; omega, rfl, ?_⟩
      change compVarCount (liftStaticC (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit))) ≤ 2 * 10
      rw [compVarCount_liftStaticC]
      dsimp only [sampleIdealComp, sampleU64Comp, saltOfSlotAdExpr, lHeaderExpr, pkLitExpr, signalEncodeSerOnlyExpr, idKeyLitExpr,
        Computational.Proofs.ReductionDsl.FsAtomicOps.exprWkTop1, Computational.Proofs.ReductionDsl.FsAtomicOps.opPure,
        Computational.Proofs.ReductionDsl.FsAtomicOps.opSym, Computational.Proofs.ReductionDsl.FsAtomicOps.opPtEncPk]
      simp only [compVarCount, exprVarCount, exprVarCount_renameM]; omega
    · rcases s with _ | _ | b
      · exact ⟨by dsimp only [multiMacroBundleExt, multiMacroBundle, sLM, liftStaticC, liftStaticE, liftCompLen, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega,
          rfl, by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, compSmallCtrlNodes, sSCM]; omega, rfl,
          by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE, compVarCount, exprVarCount, sSCM]; omega⟩
      · exact ⟨by dsimp only [multiMacroBundleExt, multiMacroBundle, sLM, liftStaticC, liftStaticE, liftCompLen, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega,
          rfl, by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, compSmallCtrlNodes, sSCM]; omega, rfl,
          by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE, compVarCount, exprVarCount, sSCM]; omega⟩
      · cases b <;> exact ⟨by dsimp only [multiMacroBundleExt, multiMacroBundle, sLM, liftStaticC, liftStaticE, liftCompLen, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, ↓reduceIte]; omega,
          rfl, by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, compSmallCtrlNodes, sSCM]; omega, rfl,
          by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE, compVarCount, exprVarCount, sSCM]; omega⟩
  have hMultiQry : ∀ g,
      liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL100 ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) ≤ 110 ∧
      compQWeight slotOtccaLenSharp ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = qWSlot g ∧
      compSmallCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) + 1 = 2 ∧
      compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = 0 ∧
      compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = 1 := fun g => by
    cases g <;> exact ⟨by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE, liftCompLen, qL100, liftExprLen, qFree, tightExprLen]; simp only [↓reduceIte]; omega,
      rfl, by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, compSmallCtrlNodes], rfl,
      by dsimp only [multiMacroBundleExt, multiMacroBundle, liftStaticC, liftStaticE, compVarCount, exprVarCount]⟩
  have hSqV : ∀ {O' : Ops _} {Γ t} (c : Comp O' _ Γ t),
      compSQWeight (fun s => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
        (fun g' => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g')) c ≤
      2 * compSQWeight sSCM (fun _ => 2) c := by
    intro _ _ _ c; induction c with
    | ret _ => exact Nat.zero_le _
    | sample s _ => have := (hMultiSmp s).2.2.2.2; simp only [compSQWeight]; omega
    | query g' _ => have := (hMultiQry g').2.2.2.2; simp only [compSQWeight]; omega
    | _ => dsimp only [compSQWeight]; omega
  have hSlotLift : ∀ {qTy rTy : HT (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) CryptoVerification.LibsignalSession.LCt}
      {L0 QL0 SC0 LC0 V0 : ℕ}
      (src : Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        [qTy, CryptoGames.FSAEAD.Thm5.Costed.stTy] (.prod rTy CryptoGames.FSAEAD.Thm5.Costed.stTy)),
      qfCompLen hybOpQ hybOpT hybOpM sLM (fun _ => 110) src ≤ L0 →
      compQWeight (I := Imul.withSamp _) qWSlot src ≤ QL0 →
      compSmallCtrlNodes src + compSQWeight sSCM (fun _ => 2) src ≤ SC0 →
      compLoopCtrlNodes src + compSQWeight sLCM (fun _ => 0) src ≤ LC0 →
      compVarCount src + compOpW hybOpVarS src +
        compSQWeight (fun s => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
          (fun g => compVarCount ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) src ≤ V0 →
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim
            (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤
        L0 + QL0 + 9 * V0 + 105 * SC0 + 915 * LC0 + 300 := by
    intro qTy rTy L0 QL0 SC0 LC0 V0 src hL0 hQ0 hSC0 hLC0 hV0
    let cMid := liftFsSlotCompExt ℓ Pt C Dh encPt encT lam (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)
    have hEnv : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envSwapFst2 (S := atomicSig ℓ Pt)
          (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
          (a := ReductionDsl.MacroLift.mapTy hybBaseTy qTy) (b := hybSessStTy ℓ Pt) (r := .tbl (saltSlotStAtomTy ℓ Pt))) := by
      intro _ v; cases v with
      | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var .zero) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
      | succ w => cases w with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var (.succ .zero))) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w' => exact nomatch w'
    have hSubL := liftCompLen_substQueryComp_sharp (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      Eslot (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ)))
      (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (fun _ => rfl)
      (dynOpLen f8OpL) (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) 200
      (fun | .inl g₁ => dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ)) g₁ | .inr (.inl s) => nomatch s.2 | .inr (.inr _) => 100)
      (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
      (fun _ => rfl) (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
      (fun s _ e => by rcases s with _ | _ | b <;> first | (dsimp only [liftBaseSampExt, liftCompLen, ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]; omega) | (cases b <;> (dsimp only [liftBaseSampExt, liftCompLen, ptStbl, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte]; omega)))
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim) slotOtccaLenSharp (slotOtccaImplExt_liftLen_sharp stage qSim chalLen)
      15 le_rfl hEnv (by rw [liftExprLen_of_qFree _ _ _ (Expr.snd (Expr.var (Γ := [ReductionDsl.MacroLift.mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero))) rfl]; dsimp only [tightExprLen]; omega) cMid
    have hMidL : liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200
        (fun | .inl g₁ => dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ)) g₁ | .inr (.inl s) => nomatch s.2 | .inr (.inr _) => 100) cMid ≤ L0 := by
      dsimp only [cMid]
      have hL1 := liftCompLen_liftFsSlotCompExt (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) Eslot 200 (fun _ => 100) (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)
      refine (le_of_eq ((congrArg (fun f => liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200 f _)
        (funext fun g => by
          rcases g with _ | s | _
          · rfl
          · exact nomatch s.2
          · rfl)).trans hL1)).trans ?_
      exact (le_of_eq (congrArg (fun f => liftCompLen (slotOtccaTargetIface ℓ Pt) Eslot (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 f _)
        (funext fun g => by
          rcases g with _ | s | _
          · rfl
          · exact nomatch s.2
          · rfl))).trans ((liftCompLen_compilePureComp_le_qf (multiMacroBundleExt (Pt := Pt) ℓ C encT) Eslot
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qL100
        hybOpQ hybOpT hybOpM sLM (fun _ => 110)
        (fun o hq => (hybOpMacroExt_qf pe o).1 hq) (fun o hq => (hybOpMacroExt_qf pe o).2.1 hq)
        (fun o => (hybOpMacroExt_qf pe o).2.2.1) (fun s => (hMultiSmp s).1) (fun g => (hMultiQry g).1) src).trans hL0)
    have hMidQ : compQWeight slotOtccaLenSharp cMid ≤ QL0 := by
      dsimp only [cMid]; rw [compQWeight_liftFsSlotCompExt, compQWeight_compilePureComp]
      have h1 : compSQWeight (fun s => compQWeight slotOtccaLenSharp ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
          (fun g => compQWeight slotOtccaLenSharp ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) src =
          compQWeight (I := Imul.withSamp _) qWSlot src := by
        rw [congrArg (fun f => compSQWeight f _ src) (funext fun s => (hMultiSmp s).2.1),
            congrArg (fun f => compSQWeight _ f src) (funext fun g => (hMultiQry g).2.1)]
        exact compSQWeight_eq_qWeight (fun _ => rfl) src
      rw [h1]; exact hQ0
    have hMidSC : compSmallCtrlNodes cMid ≤ SC0 := by
      dsimp only [cMid]; rw [compSmallCtrlNodes_liftFsSlotCompExt, compSmallCtrlNodes_compilePureComp]
      exact (Nat.add_le_add_left (compSQWeight_mono (fun s => (hMultiSmp s).2.2.1) (fun g => le_of_eq (hMultiQry g).2.2.1) src) _).trans hSC0
    have hMidLC : compLoopCtrlNodes cMid ≤ LC0 := by
      dsimp only [cMid]; rw [compLoopCtrlNodes_liftFsSlotCompExt, compLoopCtrlNodes_compilePureComp]
      have h1 : compSQWeight (fun s => compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
          (fun g => compLoopCtrlNodes ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) src =
          compSQWeight sLCM (fun _ => 0) src := by
        rw [congrArg (fun f => compSQWeight f _ src) (funext fun s => (hMultiSmp s).2.2.2.1),
            congrArg (fun f => compSQWeight _ f src) (funext fun g => (hMultiQry g).2.2.2.1)]
      rw [h1]; exact hLC0
    have hMidV : compVarCount cMid ≤ V0 := by
      dsimp only [cMid]; rw [compVarCount_liftFsSlotCompExt, compVarCount_compilePureComp]
      exact (Nat.add_le_add_right (Nat.add_le_add_left (TightAdviceCore.compOpW_mono (fun o => (hybOpMacroExt_qf pe o).2.2.2.2.1) src) _) _).trans hV0
    have hSubLBound := hSubL.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hMidL hMidQ)
      (Nat.mul_le_mul_left 9 hMidV)) (Nat.mul_le_mul_left 105 hMidSC)) (Nat.mul_le_mul_left 915 hMidLC))
    dsimp only [cMid] at hSubLBound
    dsimp only [liftSlotHybStepExt, liftCompLen]; simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]
    refine (Nat.add_le_add_right (Nat.add_le_add_right hSubLBound _) _).trans ?_; omega
  have hRealLift : ∀ {Γ t} {L0 : ℕ}
      (src : Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Iprg.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Γ t),
      qfCompLen hybOpQ hybOpT hybOpM sLP (fun _ => 0) src ≤ L0 →
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (dynOpLen f8OpL) 200
          (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
            (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
            (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
          (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤ L0 := by
    intro _ _ _ src hL0; rw [liftCompLen_liftFsCoinCompExt]
    exact (le_of_eq (congrArg (fun f => liftCompLen (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ))
        (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 f _)
      (funext fun g => by
        rcases g with _ | s | g₀
        · rfl
        · exact nomatch s.2
        · exact nomatch g₀))).trans ((liftCompLen_compilePureComp_le_qf (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT)
      (coinEmb (sessPrimSpec ℓ Pt + FsG Pt ℓ)) (dynOpQTbl (fsTbl ℓ Pt pe C encT)) (fun _ => none) (dynOpLen fsOpLenS) 200 qLCoin
      hybOpQ hybOpT hybOpM sLP (fun _ => 0)
      (fun o hq => (hybOpMacroExt_qf pe o).1 hq) (fun o hq => (hybOpMacroExt_qf pe o).2.1 hq)
      (fun o => (hybOpMacroExt_qf pe o).2.2.1) hPrgSmp (fun g => nomatch g) src).trans hL0)
  have hInitR : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
      (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
      (initRealSessCompExt ℓ Pt C Dh encPt encT lam) ≤ 700 := by
    dsimp only [initRealSessCompExt, initHybSessStExprExt, CryptoGames.FSAEAD.Thm5.Costed.initHSE, compilePureExpr, liftFsExprExt, liftCompLen, ptStbl, Option.isSome]
    simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
  have hInitS : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
      (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen))
      (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) ≤ 700 := by
    dsimp only [initSlotSessCompExt, initHybSessStExprExt, emptySaltSlotAtomExpr, liftStaticE, CryptoGames.FSAEAD.Thm5.Costed.initHSE, compilePureExpr, liftFsExprExt, liftCompLen, ptStbl, Option.isSome]
    simp only [Bool.false_eq_true, ↓reduceDIte, liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
  obtain ⟨hIdP, hSpecP, hDecP, hIdM, hSpecM, hDecM⟩ :=
    routerQueryMacroExt_common_steps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  have hWrapL : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'} {a b t : Ty S'}
      (qOp : O'.Op → Bool) (tOpL mOpL : O'.Op → ℕ) (sL : I'.smp.Samp → ℕ) (qL : I'.Tag → ℕ) (c : Comp O' I' [.prod a b, a, b] t),
      qfCompLen qOp tOpL mOpL sL qL (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) ≤ qfCompLen qOp tOpL mOpL sL qL c + 50 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; dsimp only [qfCompLen]; simp only [qfExprLen, exprQFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
  have hWrap1L : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'} {a b t : Ty S'}
      (qOp : O'.Op → Bool) (tOpL mOpL : O'.Op → ℕ) (sL : I'.smp.Samp → ℕ) (qL : I'.Tag → ℕ) (c : Comp O' I' [b, a, b] t),
      qfCompLen qOp tOpL mOpL sL qL (.bind (.ret (.var (.succ .zero))) c) ≤ qfCompLen qOp tOpL mOpL sL qL c + 20 := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; dsimp only [qfCompLen]; simp only [qfExprLen, exprQFree, tightExprLen, ↓reduceIte]; omega
  have hWrapW : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'} {a b t : Ty S'}
      (opW : O'.Op → ℕ) (c : Comp O' I' [.prod a b, a, b] t), compOpW opW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compOpW opW c := fun _ _ => Nat.zero_add _
  have hWrapSW : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'} {a b t : Ty S'}
      (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ) (c : Comp O' I' [.prod a b, a, b] t), compSQWeight sW qW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compSQWeight sW qW c := fun _ _ _ => Nat.zero_add _
  have hWrapQ : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'} {a b t : Ty S'}
      (qW : I'.Tag → ℕ) (c : Comp O' I' [.prod a b, a, b] t), compQWeight qW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compQWeight qW c := fun _ _ => Nat.zero_add _
  have hWrapSC : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'} {a b t : Ty S'}
      (c : Comp O' I' [.prod a b, a, b] t), compSmallCtrlNodes (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compSmallCtrlNodes c + 2 := by intro _ _ _ _ _ _ _ _ c; dsimp only [compSmallCtrlNodes]; omega
  have hWrapLC : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'} {a b t : Ty S'}
      (c : Comp O' I' [.prod a b, a, b] t), compLoopCtrlNodes (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compLoopCtrlNodes c := fun _ => Nat.zero_add _
  have hWrapV : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'} {a b t : Ty S'}
      (c : Comp O' I' [.prod a b, a, b] t), compVarCount (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compVarCount c + 2 := by intro _ _ _ _ _ _ _ _ c; dsimp only [compVarCount, exprVarCount]; omega
  have hPubL : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT),
      exprQFree fsQOp cV = true → ExprOps fsSmallHmacOp cV → tightExprLen fsOpLenS cV ≤ 50 →
      liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (dynOpQL (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
          (f8OpQL (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT cV))) ≤ 1450 := by
    intro Γ cV hqc hhc htc
    have hEqLift : ∀ {Δ t} (e : Expr (atomicFsOps ℓ Pt C encT) Δ t),
        liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) =
          liftFsExprExt ℓ Pt C Dh encPt encT lam (liftStaticE e) := by
      intro _ _ e; induction e with
      | op o _ ih => rcases o with _ | (_ | _) <;> (dsimp only [liftStaticE, liftFsExpr, liftFsExprExt]; exact congrArg (Expr.op _) ih)
      | _ => simp only [liftStaticE, liftFsExpr, liftFsExprExt, *]
    rw [hEqLift, liftExprLen_liftFsExprExt, liftExprLen_fsExt_eq_qf, qfExprLen_liftStaticE_fs]
    obtain ⟨hqp, htp, _, _⟩ := rMacro_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) cV hqc hhc
    unfold qfExprLen; simp only [hqp, ↓reduceIte]; omega
  have hMapL : ∀ (qTag : FSAEADTag) (sTy : Ty (atomicSig ℓ Pt)),
      let Γm : List (Ty (atomicSig ℓ Pt)) := [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) sTy, .prod fig8PubAdT lctT, sTy, .opt sTy, lpubT, (fsaeadHeaderIface ℓ Pt).dom qTag, .prod .bool (.opt sTy)]
      tightExprLen (dynOpLen (f8OpL (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm) (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) ≤ 400 ∧
      qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm) (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) = true := fun qTag sTy =>
    ⟨by rw [tightExprLen_liftStaticE_f8]; simp only [mapRrWithPubExpr, exprWk1, tightExprLen, tightExprLen_renameM]; omega,
     by rw [qFree_liftStaticE_f8]; simp only [mapRrWithPubExpr, exprWk1, qFree, qFree_renameM, Bool.and_self]⟩
  let sIdealM : ∀ {Δ}, Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod .nat (.base .ad)) → Comp _ (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.base .ct) :=
    fun a => Comp.sample (I := Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) (Sum.inl ()) a
  let sEncM : ∀ {Δ}, Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) → Comp _ (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.base .ct) :=
    fun iam => .bind (Comp.query CryptoGames.OTCCA.Costed.OtccaTag.enc iam) (.caseOpt (.var .zero) (sIdealM (.fst (exprWk1 iam))) (.ret (.var .zero)))
  let sDecM : ∀ {Δ}, Expr (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F)) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) → Comp _ (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Δ (.opt (.base .msg)) :=
    fun iae => Comp.query (I := Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) CryptoGames.OTCCA.Costed.OtccaTag.dec iae
  intro g; have hChG := hCh (toFsTag g)
  cases g with
  | tr | ch =>
    dsimp only [toFsTag] at hChG
    have hR := rHyb_trCh_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Iprg) (sL := sLP) (sW := sWP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qQ := fun _ => 0) (qSC := fun _ => 1) (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps jPosR mSlotR _ hIdP _ hSpecP
    have hS := rHyb_trCh_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Imul) (sL := sLM) (sW := sWM) (sSC := sSCM) (qL := fun _ => 110) (qW := fun _ => 0) (qQ := qWSlot) (qSC := fun _ => 2) (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps N N _ hIdM _ hSpecM
    have hSQ := compSQWeight_trCh_le (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Imul) (sW := sLCM) (fun _ => rfl) maxForwardJumps N N sIdealM sEncM (fun _ => rfl) (fun _ => rfl)
    first
    | (obtain ⟨hlR, _, _, _, _, _⟩ := (hR [.prod (.base .ad) (.base .msg), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1
       obtain ⟨hlS, _, hqS, hscS, hlcS, hvS⟩ := (hS [.prod (.base .ad) (.base .msg), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1
       have hRealL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) _ _ _ _ _ _ (realTrStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 27000 + 50 := hRealLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlR 50))
       have hSlotL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) _ _ _ _ _ _ (slotTrStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤ (27000 + 50) + 14400 + 9 * ((320 + 2) + 2 * 85) + 105 * (85 + 2) + 915 * (2 + 3) + 300 :=
         hSlotLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlS 50)) ((hWrapQ _ _).le.trans hqS)
           ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
           (Nat.add_le_add ((hWrapLC _).le.trans hlcS) ((hWrapSW sLCM (fun _ => 0) _).le.trans (hSQ [.prod (.base .ad) (.base .msg), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1))
           (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
             ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
       dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
       cases stage <;> {
         simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
         dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag, routerQLenCapSharpVal]
         simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM, dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]; omega })
    | (obtain ⟨hlR, _, _, _, _, _⟩ := (hR [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2
       obtain ⟨hlS, _, hqS, hscS, hlcS, hvS⟩ := (hS [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2
       have hRealL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) _ _ _ _ _ _ (realChStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) ≤ 27500 + 50 := hRealLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlR 50))
       have hSlotL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) _ _ _ _ _ _ (slotChStepExt ℓ Pt C Dh encPt encT lam stage qSim N) ≤ (27500 + 50) + 14400 + 9 * ((320 + 2) + 2 * 90) + 105 * (90 + 2) + 915 * (2 + 3) + 300 :=
         hSlotLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlS 50)) ((hWrapQ _ _).le.trans hqS)
           ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
           (Nat.add_le_add ((hWrapLC _).le.trans hlcS) ((hWrapSW sLCM (fun _ => 0) _).le.trans (hSQ [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2))
           (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
             ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
       dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
       cases stage <;> {
         simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
         dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag, routerQLenCapSharpVal]
         simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM, dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]; omega })
  | cs =>
    dsimp only [toFsTag] at hChG
    have hlR := (rHyb_corruptSender_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Iprg) (sL := sLP) (sW := sWP) (qL := fun _ => 0) (qW := fun _ => 0) (fun _ => le_rfl) (fun _ => rfl) qSim la [.unit, CryptoGames.FSAEAD.Thm5.Costed.stTy]).1
    have hRealL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) _ _ _ _ _ _ (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la) ≤ 6500 + 20 := hRealLift _ ((hWrap1L _ _ _ _ _ _).trans (Nat.add_le_add_right hlR 20))
    dsimp only [qSim] at hRealL
    cases stage <;> {
      dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, slotCsStepExt, toFsTag, routerQLenCapSharpVal]
      simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM, dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]; omega }
  | cr =>
    dsimp only [toFsTag] at hChG
    cases stage <;> {
      dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, realCrStep, slotCrStep, liftStaticC, liftStaticE, toFsTag, routerQLenCapSharpVal]
      simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM, dynTagQL, f8WithChalLen, liftExprLen, qFree, tightExprLen, Bool.and_true]; omega }
  | dl | ij =>
    dsimp only [toFsTag] at hChG
    have hR := rHyb_dlIj_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Iprg) (sL := sLP) (sW := sWP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qQ := fun _ => 0) (qSC := fun _ => 1) (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps qSim jPosR mSlotR la _ hDecP
    have hS := rHyb_dlIj_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Imul) (sL := sLM) (sW := sWM) (sSC := sSCM) (qL := fun _ => 110) (qW := fun _ => 0) (qQ := qWSlot) (qSC := fun _ => 2) (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps qSim N N la _ hDecM
    have hSQ := compSQWeight_dlIj_zero (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Imul) (sW := sLCM) (fun _ => rfl) maxForwardJumps qSim N N la sDecM (fun _ => rfl)
    first
    | (obtain ⟨hlR, _, _, _, _, _⟩ := (hR [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1
       obtain ⟨hlS, _, hqS, hscS, hlcS, hvS⟩ := (hS [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1
       have hRealL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) _ _ _ _ _ _ (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤ 34300 + 50 := hRealLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlR 50))
       have hSlotL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) _ _ _ _ _ _ (slotDlStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤ (34300 + 50) + 24000 + 9 * ((660 + 2) + 2 * 105) + 105 * (105 + 2) + 915 * 4 + 300 :=
         hSlotLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlS 50)) ((hWrapQ _ _).le.trans hqS)
           ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
           (Nat.add_le_add ((hWrapLC _).le.trans hlcS) ((hWrapSW sLCM (fun _ => 0) _).le.trans (le_of_eq (hSQ [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1)))
           (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
             ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
       dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
       have hPR := hPubL (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (hybSessStTy ℓ Pt))]) (.snd (.snd (.var .zero))) rfl trivial (by dsimp only [tightExprLen]; omega)
       have hPS := hPubL (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (slotSessStTy ℓ Pt))]) (.snd (.snd (.var .zero))) rfl trivial (by dsimp only [tightExprLen]; omega)
       have hMR := hMapL .dl (hybSessStTy ℓ Pt); have hMS := hMapL .dl (slotSessStTy ℓ Pt)
       cases stage <;> {
         simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
         dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag, routerQLenCapSharpVal]
         simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM, dynTagQL_f8WithChalLen_inl]
         have hMR' := hMR.1; have hMS' := hMS.1; have hMQ1 := hMR.2; have hMQ2 := hMS.2
         simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, hMQ1, hMQ2, ↓reduceIte]
         have hqP : ∀ b : Bool, (if b = true then 21 else 33) ≤ 33 := fun b => by cases b <;> simp
         have := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (hybSessStTy ℓ Pt))]) (.snd (.snd (.var .zero)))))))
         have := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (slotSessStTy ℓ Pt))]) (.snd (.snd (.var .zero)))))))
         have hQChal : dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
             (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
             (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
             (f8WithChalLen (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (fsaeadHeaderIface ℓ Pt) chalLen)
             (.inr (.inr FSAEADTag.dl)) = chalLen .dl := rfl
         rw [hQChal]; omega })
    | (obtain ⟨hlR, _, _, _, _, _⟩ := (hR [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2
       obtain ⟨hlS, _, hqS, hscS, hlcS, hvS⟩ := (hS [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2
       have hRealL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) _ _ _ _ _ _ (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) ≤ 32800 + 50 := hRealLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlR 50))
       have hSlotL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) _ _ _ _ _ _ (slotIjStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) ≤ (32800 + 50) + 24000 + 9 * ((650 + 2) + 2 * 105) + 105 * (105 + 2) + 915 * 4 + 300 :=
         hSlotLift _ ((hWrapL _ _ _ _ _ _).trans (Nat.add_le_add_right hlS 50)) ((hWrapQ _ _).le.trans hqS)
           ((Nat.add_le_add (hWrapSC _).le (hWrapSW _ _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hscS 2)))
           (Nat.add_le_add ((hWrapLC _).le.trans hlcS) ((hWrapSW sLCM (fun _ => 0) _).le.trans (le_of_eq (hSQ [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2)))
           (Nat.add_le_add ((Nat.add_le_add (hWrapV _).le (hWrapW _ _).le).trans ((Nat.add_right_comm _ _ _).le.trans (Nat.add_le_add_right hvS 2)))
             ((hSqV _).trans (Nat.mul_le_mul_left 2 ((hWrapSW _ _ _).le.trans ((Nat.le_add_left _ _).trans hscS)))))
       dsimp only [N, qSim, jPosR, mSlotR] at hRealL hSlotL
       have hPR := hPubL (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (hybSessStTy ℓ Pt))]) (.snd (.snd (.var .zero))) rfl trivial (by dsimp only [tightExprLen]; omega)
       have hPS := hPubL (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (slotSessStTy ℓ Pt))]) (.snd (.snd (.var .zero))) rfl trivial (by dsimp only [tightExprLen]; omega)
       have hMR := hMapL .ij (hybSessStTy ℓ Pt); have hMS := hMapL .ij (slotSessStTy ℓ Pt)
       cases stage <;> {
         simp only [Bool.false_eq_true, ↓reduceIte] at hRealL
         dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag, routerQLenCapSharpVal]
         simp only [Bool.false_eq_true, ↓reduceIte, liftCompLen, liftCompLen_renameM, dynTagQL_f8WithChalLen_inl]
         have hMR' := hMR.1; have hMS' := hMS.1; have hMQ1 := hMR.2; have hMQ2 := hMS.2
         simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, hMQ1, hMQ2, ↓reduceIte]
         have hqP : ∀ b : Bool, (if b = true then 21 else 33) ≤ 33 := fun b => by cases b <;> simp
         have := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (hybSessStTy ℓ Pt))]) (.snd (.snd (.var .zero)))))))
         have := hqP (qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (slotSessStTy ℓ Pt))]) (.snd (.snd (.var .zero)))))))
         have hQChal : dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
             (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
             (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
             (f8WithChalLen (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) (fsaeadHeaderIface ℓ Pt) chalLen)
             (.inr (.inr FSAEADTag.ij)) = chalLen .ij := rfl
         rw [hQChal]; omega })

set_option maxHeartbeats 800000 in
/-- Unconditional `compOpW` and small-HMAC `CompOps` bounds on `routerQueryMacroExt` (independent of
`bits j`, `bits qR`, or `bits N`). -/
theorem routerQueryMacroExt_opW_and_ops (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (j qR : ℕ)
    (g : FSHdrTag) :
    compOpW (fun o : (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)).Op => match o with
        | .inl o => f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) o
        | .inr (.idKey _) => 0
        | .inr (.lIds66 _) => 332)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤ routerQOpWCap g ∧
    CompOps (fun o : (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)).Op => match o with
        | .inl o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) o = true
        | .inr _ => True)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) := by
  let pe := TEmbed.primL (sessPrimSpec ℓ Pt) (FsG Pt ℓ)
  let N := authHopCutoff maxForwardJumps qR la
  let qSim := 2 * qR + 4
  let jPosR := if stage then N else 0
  let mSlotR := if stage then N else 0
  let Iprg := (CryptoGames.PRG.Costed.prgIface (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)).withSamp
      (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  let Imul := CryptoGames.OTCCA.Costed.otccaIface
      (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) CryptoVerification.LibsignalSession.LCt)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  let sLP : (Iprg.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl (.inl e) => nomatch e | .inl (.inr ()) => 4200 | .inr _ => 220
  let sWP : (Iprg.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl (.inl e) => nomatch e | .inl (.inr ()) => 34000 | .inr _ => 0
  let sLM : (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 4200 | .inr _ => 220
  let sWM : (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 34000 | .inr _ => 0
  let sSCM : (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))).smp.Samp → ℕ
    | .inl () => 10 | .inr _ => 2
  let qWSlot : Imul.Tag → ℕ := fun | .enc => slotOtccaLenSharp .enc | .dec => slotOtccaLenSharp .dec
  have hIdC := opW_ops_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ (I := coinOnlyBaseIface ℓ Pt)
    (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (.base b) .unit) (fun b => by cases b <;> rfl) (fun b => by cases b <;> trivial)
  have hIdS := opW_ops_sampleIdeal (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) hℓ (I := slotOtccaTargetIface ℓ Pt)
    (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b) .unit) (fun b => by cases b <;> rfl) (fun b => by cases b <;> trivial)
  have hPrgSmp : ∀ s, compOpW (dynOpW (fsOpWS ℓ)) ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ sWP s ∧
      CompOps fsSmallHmacOpExt ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) := by
    intro s; rcases s with (e | ⟨⟩) | s
    · exact nomatch e
    · exact ⟨(le_of_eq (compOpW_liftStaticC (dynOpW (fsOpWS ℓ)) _)).trans hIdC.1, compOps_liftStaticC (fun _ h => h) _ hIdC.2⟩
    · rcases s with _ | _ | b
      · exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
      · exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
      · cases b <;> exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
  have hMultiSmp : ∀ s, compOpW (dynOpW (fsOpWS ℓ)) ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) ≤ sWM s ∧
      CompOps fsSmallHmacOpExt ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) := by
    intro s; rcases s with ⟨⟩ | s
    · exact ⟨(le_of_eq (compOpW_liftStaticC (dynOpW (fsOpWS ℓ)) _)).trans hIdS.1, compOps_liftStaticC (fun _ h => h) _ hIdS.2⟩
    · rcases s with _ | _ | b
      · exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
      · exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
      · cases b <;> exact ⟨Nat.zero_le _, compOps_liftStaticC (fun _ h => h) _ trivial⟩
  have hRealWO : ∀ {Γ t} {W0 : ℕ}
      (src : Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Iprg.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Γ t),
      compOpW hybOpWS src + compSQWeight sWP (fun _ => 0) src ≤ W0 →
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤ W0 ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) src)) := fun src hW =>
    ⟨(le_of_eq (compOpW_liftFsCoinCompExt _)).trans ((compOpW_compilePureComp_le (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) (dynOpW (fsOpWS ℓ)) hybOpWS sWP (fun _ => 0)
        (fun o => (hybOpMacroExt_qf pe o).2.2.2.1) (fun s => (hPrgSmp s).1) (fun g => nomatch g) src).trans hW),
     compOps_liftFsCoinCompExt _ (compOps_compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) fsSmallHmacOpExt
        (fun o => (hybOpMacroExt_qf pe o).2.2.2.2.2) (fun s => (hPrgSmp s).2) (fun g => nomatch g) src)⟩
  have hSlotWO : ∀ {qTy rTy : HT (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) CryptoVerification.LibsignalSession.LCt}
      {W0 Q0 : ℕ}
      (src : Comp (HOps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F))
        (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        [qTy, CryptoGames.FSAEAD.Thm5.Costed.stTy] (.prod rTy CryptoGames.FSAEAD.Thm5.Costed.stTy)),
      compOpW hybOpWS src + compSQWeight sWM (fun _ => 0) src ≤ W0 →
      compQWeight (I := Imul.withSamp _) qWSlot src ≤ 12000 * Q0 + 11999 →
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)) ≤ W0 + 105000 * Q0 ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam stage qSim (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)) := by
    intro qTy rTy W0 Q0 src hW0 hQ0
    let cMid := liftFsSlotCompExt ℓ Pt C Dh encPt encT lam (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) src)
    have hSlot := slotOtccaImplExt_opW_ops (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hℓ stage qSim
    have hEnv : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envSwapFst2 (S := atomicSig ℓ Pt)
          (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
          (a := ReductionDsl.MacroLift.mapTy hybBaseTy qTy) (b := hybSessStTy ℓ Pt) (r := .tbl (saltSlotStAtomTy ℓ Pt))) := by
      intro _ v; cases v with
      | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var .zero) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
      | succ w => cases w with
        | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var (.succ .zero))) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
        | succ w' => exact nomatch w'
    have hQ1 : compQWeight (I := Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) (fun _ => 1) src ≤ Q0 := by
      have hge : ∀ {O' : Ops _} {Γ' t'} (c : Comp O' (Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) Γ' t'),
          12000 * compQWeight (I := Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) (fun _ => 1) c ≤
          compQWeight (I := Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) qWSlot c := by
        intro _ _ _ c; induction c with
        | query g _ => cases g <;> (dsimp only [compQWeight, qWSlot, slotOtccaLenSharp]; omega)
        | _ => dsimp only [compQWeight]; omega
      have := hge src; omega
    have hSubW := compOpW_substQueryComp_le (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
      (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
      (fun s _ _ => by rcases s with _ | _ | b <;> first | exact le_rfl | (cases b <;> exact le_rfl))
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim) 0 hEnv
      (rExpr := Expr.snd (Expr.var (Γ := [ReductionDsl.MacroLift.mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero))) le_rfl cMid
    have hMidW : compOpW (dynOpW f8OpW) cMid ≤ W0 := (le_of_eq (compOpW_liftFsSlotCompExt _)).trans
      ((compOpW_compilePureComp_le (multiMacroBundleExt (Pt := Pt) ℓ C encT) (dynOpW (fsOpWS ℓ)) hybOpWS sWM (fun _ => 0)
        (fun o => (hybOpMacroExt_qf pe o).2.2.2.1) (fun s => (hMultiSmp s).1) (fun g => by cases g <;> rfl) src).trans hW0)
    have hMidQ : compQWeight (fun g => compOpW (dynOpW f8OpW) (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g)) cMid ≤ 105000 * Q0 := by
      have hle : ∀ {Γ' t'} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (slotOtccaTargetIface ℓ Pt) Γ' t'),
          compQWeight (fun g => compOpW (dynOpW f8OpW) (slotOtccaImplExt ℓ Pt C Dh encPt encT lam stage qSim g)) c ≤ 105000 * compQWeight (fun _ => 1) c := by
        intro _ _ c; induction c with
        | ret _ | sample _ _ => exact Nat.zero_le _
        | query g _ => have := (hSlot g).1; dsimp only [compQWeight]; omega
        | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
          dsimp only [compQWeight]; rw [Nat.mul_add]; exact Nat.add_le_add ih1 ih2
        | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
        | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih
      have hq : compQWeight (fun _ => 1) cMid = compQWeight (I := Imul.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))) (fun _ => 1) src := by
        dsimp only [cMid]; rw [compQWeight_liftFsSlotCompExt, compQWeight_compilePureComp]
        have hS : (fun s => compQWeight (fun _ => 1) ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s)) = fun _ => (0 : ℕ) :=
          funext fun s => by
            rcases s with u | s
            · cases u; rfl
            · rcases s with _ | _ | b <;> first | rfl | (cases b <;> rfl)
        have hQ : (fun g => compQWeight (fun _ => 1) ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) = fun _ => (1 : ℕ) :=
          funext fun g => by cases g <;> rfl
        rw [hS, hQ]
        exact compSQWeight_eq_qWeight (fun _ => rfl) src
      exact (hle cMid).trans (by rw [hq]; exact Nat.mul_le_mul_left 105000 hQ1)
    refine ⟨?_, ?_⟩
    · dsimp only [liftSlotHybStepExt, compOpW, exprOpW]
      simp only [Nat.add_zero, Nat.mul_zero] at hSubW ⊢
      exact hSubW.trans (Nat.add_le_add hMidW hMidQ)
    · refine ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp
        (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := fsaeadHeaderIface ℓ Pt)
        (mapSamp := fun s _ e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
        (fun s _ _ he => by rcases s with _ | _ | b <;> first | exact he | (cases b <;> exact he))
        (fun g => (hSlot g).2)
        (Expr.snd (Expr.var (Γ := [ReductionDsl.MacroLift.mapTy hybBaseTy qTy, slotSessStTy ℓ Pt]) (.succ .zero)))
        (fun _ v => by cases v with | zero => trivial | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
        (by dsimp only [ExprOps]) cMid (compOps_liftFsSlotCompExt _ (compOps_compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) fsSmallHmacOpExt
          (fun o => (hybOpMacroExt_qf pe o).2.2.2.2.2) (fun s => (hMultiSmp s).2) (fun g => by cases g <;> exact compOps_liftStaticC (fun _ h => h) _ trivial) src)),
        by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
  have hInitR : compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) (initRealSessCompExt ℓ Pt C Dh encPt encT lam) = 0 ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (initRealSessCompExt ℓ Pt C Dh encPt encT lam) :=
    ⟨rfl, by dsimp only [initRealSessCompExt, initHybSessStExprExt, CryptoGames.FSAEAD.Thm5.Costed.initHSE, compilePureExpr, liftFsExprExt, CompOps, ExprOps]; repeat' constructor⟩
  have hInitS : compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) = 0 ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (initSlotSessCompExt ℓ Pt C Dh encPt encT lam) :=
    ⟨rfl, by dsimp only [initSlotSessCompExt, initHybSessStExprExt, emptySaltSlotAtomExpr, liftStaticE, CryptoGames.FSAEAD.Thm5.Costed.initHSE, compilePureExpr, liftFsExprExt, CompOps, ExprOps]; repeat' constructor⟩
  obtain ⟨hIdP, hSpecP, hDecP, hIdM, hSpecM, hDecM⟩ :=
    routerQueryMacroExt_common_steps (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
  suffices hMain : compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤ routerQOpWCap g ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) from
    ⟨(TightAdviceCore.compOpW_mono (fun o => by rcases o with o | (_ | _) <;> exact le_rfl) _).trans hMain.1, hMain.2⟩
  have hWrapWS : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'} {a b t : Ty S'}
      (opW : O'.Op → ℕ) (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ) (c : Comp O' I' [.prod a b, a, b] t),
      compOpW opW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) +
        compSQWeight sW qW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) =
      compOpW opW c + compSQWeight sW qW c := by
    intro _ _ _ _ _ _ _ _ _ _ _ _; dsimp only [compOpW, exprOpW, compSQWeight]; simp only [Nat.zero_add]
  have hWrap1WS : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'} {a b t : Ty S'}
      (opW : O'.Op → ℕ) (sW : I'.smp.Samp → ℕ) (qW : I'.Tag → ℕ) (c : Comp O' I' [b, a, b] t),
      compOpW opW (.bind (.ret (.var (.succ .zero))) c) +
        compSQWeight sW qW (.bind (.ret (.var (.succ .zero))) c) =
      compOpW opW c + compSQWeight sW qW c := by
    intro _ _ _ _ _ _ _ _ _ _ _ _; dsimp only [compOpW, exprOpW, compSQWeight]; simp only [Nat.zero_add]
  have hWrapQ : ∀ {S' : Sig} {O' : Ops S'} {ι' : Type} {T' : OracleSpec ι'} {I' : Iface S' T'} {a b t : Ty S'}
      (qW : I'.Tag → ℕ) (c : Comp O' I' [.prod a b, a, b] t),
      compQWeight qW (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) c) = compQWeight qW c := fun _ _ => Nat.zero_add _
  let WO {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) Γ t) (W0 : ℕ) :=
    compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) c ≤ W0 ∧
    CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) c
  have hPubWO : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (cV : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT),
      exprQFree fsQOp cV = true → ExprOps fsSmallHmacOp cV → exprOpW (fsOpWS ℓ) cV = 0 →
      exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT cV))) ≤ 7200 ∧
      ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (lPubOfExpr ℓ Pt C encT cV))) := by
    intro Γ cV hqc hhc hwc
    have hEq : ∀ {Δ t} (e : Expr (atomicFsOps ℓ Pt C encT) Δ t),
        liftStaticE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) e) = liftFsExprExt ℓ Pt C Dh encPt encT lam (liftStaticE e) := by
      intro _ _ e; induction e with
      | op o _ ih => rcases o with _ | (_ | _) <;> (dsimp only [liftStaticE, liftFsExpr, liftFsExprExt]; exact congrArg (Expr.op _) ih)
      | _ => simp only [liftStaticE, liftFsExpr, liftFsExprExt, *]
    obtain ⟨_, _, hwP, hhP⟩ := rMacro_lPubOf (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) cV hqc hhc
    refine ⟨by rw [hEq, exprOpW_liftFsExprExt, exprOpW_liftStaticE]; exact hwP.trans (by omega),
      by rw [hEq]; exact exprOps_liftFsExprExt _ (exprOps_liftStaticE (fun _ h => h) _ hhP)⟩
  have hMapWO : ∀ (qTag : FSAEADTag) (sTy : Ty (atomicSig ℓ Pt)),
      let Γm : List (Ty (atomicSig ℓ Pt)) := [.opt (fsRrT PlainT), .prod (.opt (fsRrT PlainT)) sTy, .prod fig8PubAdT lctT, sTy, .opt sTy, lpubT, (fsaeadHeaderIface ℓ Pt).dom qTag, .prod .bool (.opt sTy)]
      exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)))
        (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm) (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) = 0 ∧
      ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (liftStaticE (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam (Γ := Γm) (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))) := fun qTag sTy =>
    ⟨by rw [exprOpW_liftStaticE]; rfl, exprOps_liftStaticE (fun _ h => h) _ (by dsimp only [mapRrWithPubExpr, exprWk1, ExprOps]; repeat' constructor)⟩
  cases g with
  | tr =>
    have hR := rHyb_trCh_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Iprg) (sL := sLP) (sW := sWP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qQ := fun _ => 0) (qSC := fun _ => 1) (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps jPosR mSlotR _ hIdP _ hSpecP
    have hS := rHyb_trCh_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Imul) (sL := sLM) (sW := sWM) (sSC := sSCM) (qL := fun _ => 110) (qW := fun _ => 0) (qQ := qWSlot) (qSC := fun _ => 2) (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps N N _ hIdM _ hSpecM
    have hReal0 := hRealWO (W0 := 155000) _ ((hWrapWS _ _ _ _).le.trans (hR [.prod (.base .ad) (.base .msg), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1.2.1)
    have hSlot0 := hSlotWO (W0 := 155000) (Q0 := 1) _ ((hWrapWS _ _ _ _).le.trans (hS [.prod (.base .ad) (.base .msg), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1.2.1) ((hWrapQ _ _).le.trans ((hS [.prod (.base .ad) (.base .msg), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1.2.2.1.trans (by decide)))
    obtain ⟨hRW, hRH⟩ : WO (realTrStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) 155000 := hReal0
    obtain ⟨hSW, hSH⟩ : WO (slotTrStepExt ℓ Pt C Dh encPt encT lam stage qSim N) (155000 + 105000 * 1) := hSlot0
    dsimp only [N, qSim, jPosR, mSlotR] at hRW hRH hSW hSH
    refine ⟨by cases stage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hRW; dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag, routerQOpWCap]; simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]; omega),
      by cases stage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hRH; dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag]; simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps, Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM, hInitR.2, hInitS.2, hRH, hSH, and_self])⟩
  | ch =>
    have hR := rHyb_trCh_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Iprg) (sL := sLP) (sW := sWP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qQ := fun _ => 0) (qSC := fun _ => 1) (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps jPosR mSlotR _ hIdP _ hSpecP
    have hS := rHyb_trCh_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Imul) (sL := sLM) (sW := sWM) (sSC := sSCM) (qL := fun _ => 110) (qW := fun _ => 0) (qQ := qWSlot) (qSC := fun _ => 2) (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps N N _ hIdM _ hSpecM
    have hReal0 := hRealWO (W0 := 150000) _ ((hWrapWS _ _ _ _).le.trans (hR [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2.2.1)
    have hSlot0 := hSlotWO (W0 := 150000) (Q0 := 1) _ ((hWrapWS _ _ _ _).le.trans (hS [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2.2.1) ((hWrapQ _ _).le.trans ((hS [.prod (.base .ad) (.prod (.base .msg) (.base .msg)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2.2.2.1.trans (by decide)))
    obtain ⟨hRW, hRH⟩ : WO (realChStepExt ℓ Pt C Dh encPt encT lam jPosR mSlotR) 150000 := hReal0
    obtain ⟨hSW, hSH⟩ : WO (slotChStepExt ℓ Pt C Dh encPt encT lam stage qSim N) (150000 + 105000 * 1) := hSlot0
    dsimp only [N, qSim, jPosR, mSlotR] at hRW hRH hSW hSH
    refine ⟨by cases stage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hRW; dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag, routerQOpWCap]; simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]; omega),
      by cases stage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hRH; dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag]; simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps, Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM, hInitR.2, hInitS.2, hRH, hSH, and_self])⟩
  | cs =>
    have hwR := (rHyb_corruptSender_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Iprg) (sL := sLP) (sW := sWP) (qL := fun _ => 0) (qW := fun _ => 0) (fun _ => le_rfl) (fun _ => rfl) qSim la [.unit, CryptoGames.FSAEAD.Thm5.Costed.stTy]).2
    have hReal0 := hRealWO (W0 := 20000) _ ((hWrap1WS _ _ _ _).le.trans hwR)
    obtain ⟨hRW, hRH⟩ : WO (realCsStepExt ℓ Pt C Dh encPt encT lam qSim la) 20000 := hReal0
    dsimp only [qSim] at hRW hRH
    refine ⟨by cases stage <;> (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, slotCsStepExt, toFsTag, routerQOpWCap]; simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]; omega),
      by cases stage <;> (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, slotCsStepExt, toFsTag]; simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps, Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM, hInitR.2, hInitS.2, hRH, and_self])⟩
  | cr =>
    refine ⟨by cases stage <;> (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, realCrStep, slotCrStep, liftStaticC, liftStaticE, toFsTag, routerQOpWCap]; simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW]; omega),
      by cases stage <;> (dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, realCrStep, slotCrStep, liftStaticC, liftStaticE, toFsTag]; simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps, Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM, hInitR.2, hInitS.2, and_self])⟩
  | dl =>
    have hR := rHyb_dlIj_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Iprg) (sL := sLP) (sW := sWP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qQ := fun _ => 0) (qSC := fun _ => 1) (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps qSim jPosR mSlotR la _ hDecP
    have hS := rHyb_dlIj_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Imul) (sL := sLM) (sW := sWM) (sSC := sSCM) (qL := fun _ => 110) (qW := fun _ => 0) (qQ := qWSlot) (qSC := fun _ => 2) (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps qSim N N la _ hDecM
    have hReal0 := hRealWO (W0 := 90000) _ ((hWrapWS _ _ _ _).le.trans (hR [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1.2.1)
    have hSlot0 := hSlotWO (W0 := 90000) (Q0 := 2) _ ((hWrapWS _ _ _ _).le.trans (hS [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1.2.1) ((hWrapQ _ _).le.trans ((hS [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).1.2.2.1.trans (by decide)))
    obtain ⟨hRW, hRH⟩ : WO (realDlStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) 90000 := hReal0
    obtain ⟨hSW, hSH⟩ : WO (slotDlStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) (90000 + 105000 * 2) := hSlot0
    dsimp only [N, qSim, jPosR, mSlotR] at hRW hRH hSW hSH
    have hPR := hPubWO (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (hybSessStTy ℓ Pt))]) (.snd (.snd (.var .zero))) rfl trivial rfl
    have hPS := hPubWO (Γ := [(fsaeadHeaderIface ℓ Pt).dom .dl, .prod .bool (.opt (slotSessStTy ℓ Pt))]) (.snd (.snd (.var .zero))) rfl trivial rfl
    have hMR := hMapWO .dl (hybSessStTy ℓ Pt); have hMS := hMapWO .dl (slotSessStTy ℓ Pt)
    refine ⟨by cases stage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hRW; dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag, routerQOpWCap]; simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW, hMR.1, hMS.1]; have := hPR.1; have := hPS.1; omega),
      by cases stage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hRH; dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag]; simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps, Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM, hInitR.2, hInitS.2, hRH, hSH, hPR.2, hPS.2, hMR.2, hMS.2, and_self])⟩
  | ij =>
    have hR := rHyb_dlIj_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Iprg) (sL := sLP) (sW := sWP) (sSC := fun _ => 1) (qL := fun _ => 0) (qW := fun _ => 0) (qQ := fun _ => 0) (qSC := fun _ => 1) (fun _ => le_rfl) (fun _ => rfl) (fun _ => by omega) maxForwardJumps qSim jPosR mSlotR la _ hDecP
    have hS := rHyb_dlIj_caps (lAeadR C clampedProtoSignalCodec ℓ encT defaultIdOf) (lChainPRG C.F) (I₀ := Imul) (sL := sLM) (sW := sWM) (sSC := sSCM) (qL := fun _ => 110) (qW := fun _ => 0) (qQ := qWSlot) (qSC := fun _ => 2) (fun _ => le_rfl) (fun _ => rfl) (fun _ => le_rfl) maxForwardJumps qSim N N la _ hDecM
    have hReal0 := hRealWO (W0 := 90000) _ ((hWrapWS _ _ _ _).le.trans (hR [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2.2.1)
    have hSlot0 := hSlotWO (W0 := 90000) (Q0 := 2) _ ((hWrapWS _ _ _ _).le.trans (hS [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2.2.1) ((hWrapQ _ _).le.trans ((hS [.prod (.base .ad) (.prod .nat (.base .ct)), CryptoGames.FSAEAD.Thm5.Costed.stTy]).2.2.2.1.trans (by decide)))
    obtain ⟨hRW, hRH⟩ : WO (realIjStepExt ℓ Pt C Dh encPt encT lam qSim jPosR mSlotR la) 90000 := hReal0
    obtain ⟨hSW, hSH⟩ : WO (slotIjStepExt ℓ Pt C Dh encPt encT lam stage qSim N la) (90000 + 105000 * 2) := hSlot0
    dsimp only [N, qSim, jPosR, mSlotR] at hRW hRH hSW hSH
    have hPR := hPubWO (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (hybSessStTy ℓ Pt))]) (.snd (.snd (.var .zero))) rfl trivial rfl
    have hPS := hPubWO (Γ := [(fsaeadHeaderIface ℓ Pt).dom .ij, .prod .bool (.opt (slotSessStTy ℓ Pt))]) (.snd (.snd (.var .zero))) rfl trivial rfl
    have hMR := hMapWO .ij (hybSessStTy ℓ Pt); have hMS := hMapWO .ij (slotSessStTy ℓ Pt)
    refine ⟨by cases stage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hRW; dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag, routerQOpWCap]; simp only [Bool.false_eq_true, ↓reduceIte, compOpW, compOpW_renameM, exprOpW, hMR.1, hMS.1]; have := hPR.1; have := hPS.1; omega),
      by cases stage <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hRH; dsimp only [routerQueryMacroExt, runLazyPubSessExt, ensureSessInitExt, toFsTag]; simp only [Bool.false_eq_true, ↓reduceIte, CompOps, ExprOps, Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM, hInitR.2, hInitS.2, hRH, hSH, hPR.2, hPS.2, hMR.2, hMS.2, and_self])⟩

end RouterMacroBounds

/-! ## §5. Exported Multi-FS Tight & Sharp Transfers -/

section MultiFsTransfers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Bundled 7-tuple of sharp source bounds on a multi-session FS-AEAD shallow reduction `R₀`. -/
structure MultiFsSrcBounds {κ : Type} {G : OracleSpec κ} {CG : GameCodec _ G}
    (B0 L W QL QW V SC LC : ℕ)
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
  opW : compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W
  qLen : compQWeight routerQLenCap R₀.init + compQWeight routerQLenCap R₀.handle + compQWeight routerQLenCap R₀.finish ≤ QL
  qOpW : compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle + compQWeight routerQOpWCap R₀.finish ≤ QW
  varC :
    (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V
  smallCtrl : compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC
  loopCtrl : compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle + compLoopCtrlNodes R₀.finish ≤ LC

private theorem liftCompLen_elimDynComp_f8 (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) Γ t) :
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) f8OpL 75
        (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) ≤
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) c :=
  (liftCompLen_elimDynComp_le (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
    f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)
    (fun _ => by dsimp only [pureOpLiftFig8, qFree]; exact Bool.true_and _)
    (fun _ => by dsimp only [pureOpLiftFig8, tightExprLen]; exact Nat.add_le_add_left (by dsimp only [f8OpL, pureOpLenTight, isCompMFTbl0Op]; decide) _)
    (fun _ => by dsimp only [pureOpLiftFig8, tightExprLen]; exact Nat.add_le_add_left (by dsimp only [f8OpL, pureOpLenTight, isCompMFTbl0Op]; decide) _) c).trans
    (liftCompLen_mono _ _ _ _ (fun _ => le_rfl) (by decide : 75 ≤ 200) (fun _ => le_rfl) c)

private theorem compOpW_elimDynComp_f8 {Γ t}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) Γ t) :
    compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c) ≤
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) c :=
  compOpW_elimDynComp_le (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) f8OpW
    (fun _ => by dsimp only [pureOpLiftFig8, exprOpW]; rw [Nat.add_comm]; exact Nat.add_le_add_left (by dsimp only [f8OpW, pureOpWTight, AtomicPureOp.cost]; decide) _)
    (fun _ => by dsimp only [pureOpLiftFig8, exprOpW]; rw [Nat.add_comm]; exact Nat.add_le_add_left (by dsimp only [f8OpW, pureOpWTight, AtomicPureOp.cost]; decide) _) c

private theorem compLeafNodes_compilePureAuxComp_fsMulti_le (qep qR B0 : ℕ)
    {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t) :
    compLeafNodes (compilePureAuxComp (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c) ≤
      compSmallCtrlNodes c + compLoopCtrlNodes c + 1 := by
  rw [compLeafNodes_compilePureAuxComp]
  have hsq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
      compSQWeight (fun s => compLeafNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s))
        (fun g => compLeafNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g)) c' ≤
      compLeafNodes c' := by
    intro _ _ c'; induction c' with
    | ret _ => exact Nat.zero_le _
    | sample s _ => cases s <;> (dsimp only [fsMultiPureAuxBundle, fsMultiSampMacro, compSQWeight, compLeafNodes]; omega)
    | query g _ => cases g <;> (dsimp only [fsMultiPureAuxBundle, compSQWeight, compLeafNodes]; omega)
    | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      exact Nat.add_le_add i1 i2
    | iter _ _ _ i1 | findM _ _ _ i1 | anyM _ _ _ i1 | mapM _ _ _ i1
    | consumeFirstM _ _ _ _ i1 | foldM _ _ _ _ i1 => exact i1
  have := hsq c; have := two_mul_compLeafNodes_le c; omega

private theorem compSmallCtrlNodes_compilePureAuxComp_fsMulti_sharp (qep qR B0 : ℕ)
    {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t) :
    compSmallCtrlNodes (compilePureAuxComp (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c) ≤
      compSmallCtrlNodes c + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) c := by
  rw [compSmallCtrlNodes_compilePureAuxComp]
  have hsq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
      compSQWeight (fun s => compSmallCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s) + 1)
        (fun g => compSmallCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g) + 1) c' ≤
      2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) c' := by
    intro _ _ c'; induction c' with
    | ret _ => exact Nat.zero_le _
    | sample s _ => cases s <;> (dsimp only [fsMultiPureAuxBundle, fsMultiSampMacro, compSQWeight, compSmallCtrlNodes]; omega)
    | query g _ => cases g <;> (dsimp only [fsMultiPureAuxBundle, compSQWeight, compSmallCtrlNodes]; omega)
    | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      dsimp only [compSQWeight]; rw [Nat.mul_add]; exact Nat.add_le_add i1 i2
    | iter _ _ _ i1 | findM _ _ _ i1 | anyM _ _ _ i1 | mapM _ _ _ i1
    | consumeFirstM _ _ _ _ i1 | foldM _ _ _ _ i1 => exact i1
  have := hsq c; omega

private theorem compSQWeight_le_smallCtrl {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ t} (c : Comp O I Γ t), compSQWeight (fun _ => 1) (fun _ => 1) c ≤ compSmallCtrlNodes c := by
  intro _ _ c; induction c <;> (dsimp only [compSQWeight, compSmallCtrlNodes]; omega)

private theorem compLoopCtrlNodes_compilePureAuxComp_fsMulti (qep qR B0 : ℕ)
    {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t) :
    compLoopCtrlNodes (compilePureAuxComp (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))) c) =
      compLoopCtrlNodes c := by
  rw [compLoopCtrlNodes_compilePureAuxComp]
  have hsq : ∀ {Γ' t'} (c' : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ' t'),
      compSQWeight (fun s => compLoopCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s))
        (fun g => compLoopCtrlNodes ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).queryMacro g)) c' = 0 := by
    intro _ _ c'; induction c' with
    | ret _ => rfl
    | sample s _ => cases s <;> rfl
    | query g _ => cases g <;> rfl
    | _ => simp only [compSQWeight, *]
  rw [hsq c, Nat.add_zero]

private theorem liftCompLen_elimDynRed_f8 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (chalLen : (fsaeadHeaderIface ℓ Pt).Tag → ℕ)
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out) :
    let E := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen) E.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen) E.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen) E.finish ≤
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) R.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) R.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) chalLen)) R.finish + 400 := by
  have hI := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) chalLen R.init
  have hH := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) chalLen R.handle
  have hF := liftCompLen_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) chalLen R.finish
  dsimp only [elimDynRed, liftCompLen, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  rw [liftCompLen_renameM, liftCompLen_renameM, liftCompLen_renameM]
  simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega

private theorem compOpW_elimDynRed_f8 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) G Cd rIn aIn aOut out) :
    let E := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R
    compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) E.init +
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) E.handle +
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) E.finish ≤
    compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) R.init +
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) R.handle +
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) R.finish := by
  have hI := compOpW_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) R.init
  have hH := compOpW_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) R.handle
  have hF := compOpW_elimDynComp_f8 (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) R.finish
  dsimp only [elimDynRed, compOpW, exprOpW, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  rw [compOpW_renameM, compOpW_renameM, compOpW_renameM]; omega

private theorem redOps_elimDynRed_smallHmac {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) G Cd rIn aIn aOut out)
    (hI : CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.init)
    (hH : CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.handle)
    (hF : CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.finish) :
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) o = true)
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R) :=
  ⟨⟨trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (compOps_elimDynComp_smallHmac _ hI), by dsimp only [CompOps, ExprOps]; repeat' constructor⟩,
   ⟨trivial, trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (compOps_elimDynComp_smallHmac _ hH), by dsimp only [CompOps, ExprOps]; repeat' constructor⟩,
   ⟨trivial, trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (compOps_elimDynComp_smallHmac _ hF)⟩⟩

private theorem fig8ToSessOps_liftLen_eq {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out) :
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish =
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) R.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) R.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) f8OpL 75 (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) R.finish := by
  dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
  rw [liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
      liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100),
      liftCompLen_fig8ToSessOps (W := FsG Pt ℓ) (K := K) (decT := decT) (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)]

private theorem fig8ToSessOps_opW_eq {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) G Cd rIn aIn aOut out) :
    let RS := fig8ToSessOps K decT R
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle + compOpW (sessOpWTight ℓ) RS.finish =
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.init +
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.handle +
      compOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R.finish := by
  dsimp only [fig8ToSessOps, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
  rw [compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC, compOpW_inlOpsC]
  have hopW : (fun o => sessOpWTight (K := K) (decT := decT) ℓ (.inl (.inl o))) =
      f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) := by
    funext o; rcases o with (p | (_ | _)) | _ <;> rfl
  rw [hopW]

private structure AdapterBounds {S₁ : Sig} {fSort : S₁.Base → Ty (atomicSig ℓ Pt)} {κ : Type} {G : OracleSpec κ}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (A : PureAuxAdapters fSort (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool) : Prop where
  splitIn_eq : A.splitIn = fig8SplitInExt ℓ Pt C Dh encPt encT lam
  adaptAIn_eq : A.adaptAIn = .unit
  adaptAOut_eq : A.adaptAOut = .var .zero
  adaptOut_eq : A.adaptOut = .var .zero
  qL : tightExprLen (dynOpLen f8OpL) A.adaptQ ≤ 700
  rL : tightExprLen (dynOpLen f8OpL) A.adaptR ≤ 3000
  qW : exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) A.adaptQ = 0
  rW : exprOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) A.adaptR = 0
  qV : exprVarCount A.adaptQ ≤ 40
  rV : exprVarCount A.adaptR ≤ 100
  qF : qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) A.adaptQ = true
  rF : qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) A.adaptR = true
  qOps : ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) A.adaptQ
  rOps : ExprOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) A.adaptR

omit [SampleableType Pt] in
private theorem ckaToFig8AdaptersExt_bounds :
    AdapterBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) :=
  ⟨rfl, rfl, rfl, rfl,
    by dsimp only [ckaToFig8AdaptersExt]; rw [tightExprLen_liftStaticE_f8]; dsimp only [fig8AdaptQ, tightExprLen]; omega,
    by dsimp only [ckaToFig8AdaptersExt]; rw [tightExprLen_liftStaticE_f8]; dsimp only [fig8AdaptR, tightExprLen]; omega,
    by dsimp only [ckaToFig8AdaptersExt]; rw [exprOpW_liftStaticE]; dsimp only [fig8AdaptQ, exprOpW, dynOpW],
    by dsimp only [ckaToFig8AdaptersExt]; rw [exprOpW_liftStaticE]; dsimp only [fig8AdaptR, exprOpW, dynOpW],
    by dsimp only [ckaToFig8AdaptersExt]; rw [exprVarCount_liftStaticE]; dsimp only [fig8AdaptQ, exprVarCount]; omega,
    by dsimp only [ckaToFig8AdaptersExt]; rw [exprVarCount_liftStaticE]; dsimp only [fig8AdaptR, exprVarCount]; omega,
    by dsimp only [ckaToFig8AdaptersExt]; rw [qFree_liftStaticE_f8]; rfl,
    by dsimp only [ckaToFig8AdaptersExt]; rw [qFree_liftStaticE_f8]; rfl,
    by dsimp only [ckaToFig8AdaptersExt]; exact exprOps_liftStaticE (fun _ h => h) _ (by dsimp only [fig8AdaptQ, ExprOps]; repeat' constructor),
    by dsimp only [ckaToFig8AdaptersExt]; exact exprOps_liftStaticE (fun _ h => h) _ (by dsimp only [fig8AdaptR, ExprOps]; repeat' constructor)⟩

omit [SampleableType Pt] in
private theorem ckaDFToFig8AdaptersExt_bounds :
    AdapterBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) :=
  ⟨rfl, rfl, rfl, rfl,
    by dsimp only [ckaDFToFig8AdaptersExt]; rw [tightExprLen_liftStaticE_f8]; dsimp only [fig8AdaptQDF, fig8AdaptQ, tightExprLen]; omega,
    by dsimp only [ckaDFToFig8AdaptersExt]; rw [tightExprLen_liftStaticE_f8]; dsimp only [fig8AdaptRDF, fig8AdaptR, tightExprLen]; omega,
    by dsimp only [ckaDFToFig8AdaptersExt]; rw [exprOpW_liftStaticE]; dsimp only [fig8AdaptQDF, fig8AdaptQ, exprOpW, dynOpW],
    by dsimp only [ckaDFToFig8AdaptersExt]; rw [exprOpW_liftStaticE]; dsimp only [fig8AdaptRDF, fig8AdaptR, exprOpW, dynOpW],
    by dsimp only [ckaDFToFig8AdaptersExt]; rw [exprVarCount_liftStaticE]; dsimp only [fig8AdaptQDF, fig8AdaptQ, exprVarCount]; omega,
    by dsimp only [ckaDFToFig8AdaptersExt]; rw [exprVarCount_liftStaticE]; dsimp only [fig8AdaptRDF, fig8AdaptR, exprVarCount]; omega,
    by dsimp only [ckaDFToFig8AdaptersExt]; rw [qFree_liftStaticE_f8]; rfl,
    by dsimp only [ckaDFToFig8AdaptersExt]; rw [qFree_liftStaticE_f8]; rfl,
    by dsimp only [ckaDFToFig8AdaptersExt]; exact exprOps_liftStaticE (fun _ h => h) _ (by dsimp only [fig8AdaptQDF, fig8AdaptQ, ExprOps]; repeat' constructor),
    by dsimp only [ckaDFToFig8AdaptersExt]; exact exprOps_liftStaticE (fun _ h => h) _ (by dsimp only [fig8AdaptRDF, fig8AdaptR, ExprOps]; repeat' constructor)⟩

private theorem elimDynRed_multiFs_core {κ : Type} {G : OracleSpec κ} {C₁ : GameCodec _ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (j qep qR B0 L W QL QW V SC SQ LC : ℕ)
    (A : PureAuxAdapters (fSortCKA ℓ Pt) (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hA : AdapterBounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) A)
    (qCap : FSHdrTag → ℕ) (hqCap : ∀ g, routerQLenCapSharpVal g ≤ qCap g)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G C₁ .unit .unit .bool .bool)
    (hQF : qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish ≤ L)
    (hW : compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W)
    (hQL : compQWeight qCap R₀.init + compQWeight qCap R₀.handle + compQWeight qCap R₀.finish ≤ QL)
    (hQW : compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle + compQWeight routerQOpWCap R₀.finish ≤ QW)
    (hV : (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V)
    (hLC : compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle + compLoopCtrlNodes R₀.finish ≤ LC) :
    let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt) A R₀.σ
      (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish)
    let Rraw := substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) Cmid
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) Rraw
    let RS := fig8ToSessOps K decT R
    ((compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC →
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤
        L + QL + 9 * V + 215 * SC + 1180 * LC + 12000) ∧
     (2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC →
      2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
        compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
        compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ SQ →
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
        liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
          sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤
        L + QL + 9 * V + 105 * SC + 210 * SQ + 1000 * LC + 15000)) ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle + compOpW (sessOpWTight ℓ) RS.finish ≤ W + QW ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  intro M₀ Cmid Rraw R RS
  have hRtrL : ∀ g, liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
      (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) ≤ qCap g := fun g =>
    (routerQueryMacroExt_liftLen_sharp_val stage la j qR (fun _ => 1100) (fun _ => le_rfl) g).trans (hqCap g)
  have hRtrWO := routerQueryMacroExt_opW_and_ops (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) hℓ stage la j qR
  let E1 := multiFsPhantomTEmbed (ℓ := ℓ) (Pt := Pt)
  let qL1 : (withOpQ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1
      (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (fun _ => none)).Tag → ℕ :=
    fun (g : (withOpQ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1
      (f8Tbl (ℓ := ℓ) (Pt := Pt) (W := FsG Pt ℓ) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))
      (fun _ => none)).Tag) =>
      match g with
      | .inl g₁ => f8OpQL (W := FsG Pt ℓ) g₁
      | .inr (.inl s) => nomatch s.2
      | .inr (.inr _) => 100
  have hQFL : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
      liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) (liftStaticC (compilePureAuxComp M₀ c)) ≤
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) c := fun c =>
    (le_of_eq (liftCompLen_liftStaticC_f8 _ E1 (fun _ => none) 200 qL1 (fun _ => rfl) _)).trans
      (liftCompLen_compilePureAuxComp_le_qf M₀ _ _ _ _ _ _ ckaQOp ckaTOpL ckaOpL (fun _ => 210) (fun _ => 115)
        (fun o hq => ckaOpMacro_qFree (W := FsG Pt ℓ) defaultIdOf B0 o hq)
        (fun o hq => ckaOpMacro_tightLen defaultIdOf B0 o hq)
        (fun o => ckaOpMacro_liftLen (W := FsG Pt ℓ) defaultIdOf B0 o)
        (fun s => by cases s <;> (dsimp only [M₀, fsMultiPureAuxBundle, fsMultiSampMacro, liftCompLen, liftExprLen, qFree, tightExprLen, Option.isSome]; simp only [Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; omega))
        (fun g => by cases g <;> (dsimp only [M₀, fsMultiPureAuxBundle, liftCompLen, liftExprLen, qFree, tightExprLen, qL1]; simp only [↓reduceIte]; omega)) c)
  have hQFV : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
      compVarCount (liftStaticC (compilePureAuxComp M₀ c)) ≤ compVarCount c + compOpW ckaVarC c + compQWeight (fun _ : FSHdrTag => 1) c := by
    intro _ _ c; rw [compVarCount_liftStaticC, compVarCount_compilePureAuxComp]
    have h1 : compOpW (fun o => exprVarCount (M₀.opMacro o)) c ≤ compOpW ckaVarC c :=
      TightAdviceCore.compOpW_mono (ckaOpMacro_varCount (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) defaultIdOf B0) c
    have h2 : compSQWeight (fun s => compVarCount (M₀.sampMacro s)) (fun g => compVarCount (M₀.queryMacro g)) c = compQWeight (fun _ : FSHdrTag => 1) c := by
      have hS : (fun s => compVarCount (M₀.sampMacro s)) = fun _ => (0 : ℕ) := funext fun s => by cases s <;> rfl
      have hQ : (fun g => compVarCount (M₀.queryMacro g)) = fun _ => (1 : ℕ) := funext fun g => by cases g <;> rfl
      rw [hS, hQ]
      exact compSQWeight_eq_qWeight (fun _ => rfl) c
    omega
  have hMapSampL : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ} (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Δ _),
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)))
        (Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) ≤
      liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
        (fun g => dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (.inl g)) e + 200 +
        (if qFree (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) e = true then 0 else 12) := by
    intro s _ e; dsimp only [liftCompLen]
    by_cases hst : (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) s).isSome = true
    · simp only [hst, ↓reduceDIte, dynTagQL, f8WithChalLen]; omega
    · simp only [Bool.eq_false_iff.mpr hst, Bool.false_eq_true, ↓reduceDIte]; omega
  have hInitRE : liftExprLen (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL)
      (fun g => dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100)) (.inl g))
      (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]))) ≤ 100 := by
    change liftExprLen _ _ (dynOpQL (f8Tbl (W := FsG Pt ℓ)) (f8OpQL (W := FsG Pt ℓ))) _ ≤ 100
    rw [liftExprLen_liftStaticE_f8, liftExprLen_of_qFree _ _ _ _ rfl]; dsimp only [initRouterStExpr, tightExprLen]; omega
  have hEnvI : SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envId1 (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (a := .unit)) := by
    intro _ v; cases v with | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var .zero) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩ | succ w => exact nomatch w
  have hEnvFst : ∀ {b : Ty (atomicSig ℓ Pt)}, SmallEnvMap (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW)
      (Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase.envFst2 (O := dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (a := Cmid.σ) (b := b) (r := routerStTy ℓ Pt)) := by
    intro _ _ v; cases v with
    | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.fst (.var .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
    | succ w => cases w with
      | zero => exact ⟨rfl, by show tightExprLen (dynOpLen f8OpL) (.var (.succ .zero)) ≤ 15; dsimp only [tightExprLen]; omega, rfl, rfl⟩
      | succ w' => exact nomatch w'
  have hCmidI : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.init ≤
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init + 400 ∧
      compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap Cmid.init = compQWeight qCap R₀.init ∧
      compVarCount Cmid.init ≤ compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init + 10 ∧
      compLeafNodes Cmid.init ≤ compSmallCtrlNodes R₀.init + compLoopCtrlNodes R₀.init + 6 ∧
      compSmallCtrlNodes Cmid.init ≤ compSmallCtrlNodes R₀.init + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init + 10 ∧
      compLoopCtrlNodes Cmid.init = compLoopCtrlNodes R₀.init := by
    have hL := hQFL R₀.init; have hV' := hQFV R₀.init
    have hLf := (le_of_eq (compLeafNodes_liftStaticC _)).trans (compLeafNodes_compilePureAuxComp_fsMulti_le qep qR B0 R₀.init)
    have hSC := (le_of_eq (compSmallCtrlNodes_liftStaticC _)).trans (compSmallCtrlNodes_compilePureAuxComp_fsMulti_sharp qep qR B0 R₀.init)
    have hLC' := (compLoopCtrlNodes_liftStaticC _).trans (compLoopCtrlNodes_compilePureAuxComp_fsMulti qep qR B0 R₀.init)
    have hQW' := (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap _).trans (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 qCap R₀.init)
    dsimp only [Cmid, compilePureAuxRedLift, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    rw [hA.splitIn_eq, hA.adaptAIn_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [liftCompLen_renameM]; dsimp only [Expr.renameM, fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE]
      simp only [liftExprLen, qFree, dynOpQTbl, tightExprLen, dynOpLen, Option.isSome, Bool.not_false, Bool.and_true, ↓reduceIte]
      exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hL _) _) _) _) _) _) _) _).trans (by omega)
    · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap]; simp only [Nat.zero_add, Nat.add_zero]; exact hQW'
    · rw [compVarCount_renameM]; dsimp only [Expr.renameM, fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE]; simp only [exprVarCount]
      exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hV' _) _) _) _).trans (by omega)
    · rw [compLeafNodes_renameM]
      exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hLf _) _) _) _).trans (by omega)
    · rw [compSmallCtrlNodes_renameM]
      exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSC _) _) _) _) _) _) _) _).trans (by omega)
    · rw [compLoopCtrlNodes_renameM]; simp only [Nat.zero_add, Nat.add_zero]; exact hLC'
  have hCmidH : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.handle ≤
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle + 4000 ∧
      compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap Cmid.handle = compQWeight qCap R₀.handle ∧
      compVarCount Cmid.handle ≤ compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle + 150 ∧
      compLeafNodes Cmid.handle ≤ compSmallCtrlNodes R₀.handle + compLoopCtrlNodes R₀.handle + 6 ∧
      compSmallCtrlNodes Cmid.handle ≤ compSmallCtrlNodes R₀.handle + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle + 10 ∧
      compLoopCtrlNodes Cmid.handle = compLoopCtrlNodes R₀.handle := by
    have hL := hQFL R₀.handle; have hV' := hQFV R₀.handle
    have hLf := (le_of_eq (compLeafNodes_liftStaticC _)).trans (compLeafNodes_compilePureAuxComp_fsMulti_le qep qR B0 R₀.handle)
    have hSC := (le_of_eq (compSmallCtrlNodes_liftStaticC _)).trans (compSmallCtrlNodes_compilePureAuxComp_fsMulti_sharp qep qR B0 R₀.handle)
    have hLC' := (compLoopCtrlNodes_liftStaticC _).trans (compLoopCtrlNodes_compilePureAuxComp_fsMulti qep qR B0 R₀.handle)
    have hQW' := (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap _).trans (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 qCap R₀.handle)
    have hQLA := hA.qL; have hRLA := hA.rL; have hQVA := hA.qV; have hRVA := hA.rV; have hQFA := hA.qF; have hRFA := hA.rF
    dsimp only [Cmid, compilePureAuxRedLift, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [liftCompLen_renameM]; simp only [liftExprLen, qFree, tightExprLen]
      rw [qFree_renameM, qFree_renameM, hQFA, hRFA, tightExprLen_renameM, tightExprLen_renameM]
      simp only [Bool.and_true, ↓reduceIte]
      exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hL _) _) _) _) _) _) _) _).trans (by omega)
    · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap]; simp only [Nat.zero_add, Nat.add_zero]; exact hQW'
    · rw [compVarCount_renameM]; simp only [exprVarCount]; rw [exprVarCount_renameM, exprVarCount_renameM]
      exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hV' _) _) _) _).trans (by omega)
    · rw [compLeafNodes_renameM]
      exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hLf _) _) _) _).trans (by omega)
    · rw [compSmallCtrlNodes_renameM]
      exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSC _) _) _) _) _) _) _) _).trans (by omega)
    · rw [compLoopCtrlNodes_renameM]; simp only [Nat.zero_add, Nat.add_zero]; exact hLC'
  have hCmidF : liftCompLen (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (dynOpLen f8OpL) 200
        (dynTagQL (fsaeadMultiAtomicIface ℓ Pt qep qR B0) E1 (f8Tbl (W := FsG Pt ℓ)) (fun _ => none) qL1) Cmid.finish ≤
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish + 400 ∧
      compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap Cmid.finish = compQWeight qCap R₀.finish ∧
      compVarCount Cmid.finish ≤ compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish + 20 ∧
      compLeafNodes Cmid.finish ≤ compSmallCtrlNodes R₀.finish + compLoopCtrlNodes R₀.finish + 6 ∧
      compSmallCtrlNodes Cmid.finish ≤ compSmallCtrlNodes R₀.finish + 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish + 10 ∧
      compLoopCtrlNodes Cmid.finish = compLoopCtrlNodes R₀.finish := by
    have hL := hQFL R₀.finish; have hV' := hQFV R₀.finish
    have hLf := (le_of_eq (compLeafNodes_liftStaticC _)).trans (compLeafNodes_compilePureAuxComp_fsMulti_le qep qR B0 R₀.finish)
    have hSC := (le_of_eq (compSmallCtrlNodes_liftStaticC _)).trans (compSmallCtrlNodes_compilePureAuxComp_fsMulti_sharp qep qR B0 R₀.finish)
    have hLC' := (compLoopCtrlNodes_liftStaticC _).trans (compLoopCtrlNodes_compilePureAuxComp_fsMulti qep qR B0 R₀.finish)
    have hQW' := (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap _).trans (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 qCap R₀.finish)
    dsimp only [Cmid, compilePureAuxRedLift, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR, liftCompLen, compQWeight, compVarCount, compLeafNodes, compSmallCtrlNodes, compLoopCtrlNodes]
    rw [hA.adaptAOut_eq, hA.adaptOut_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [liftCompLen_renameM]; dsimp only [Expr.renameM]; simp only [liftExprLen, qFree, tightExprLen, Bool.true_and, ↓reduceIte]
      exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hL _) _) _) _) _) _) _) _).trans (by omega)
    · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) qCap]; simp only [Nat.zero_add, Nat.add_zero]; exact hQW'
    · rw [compVarCount_renameM]; dsimp only [Expr.renameM]; simp only [exprVarCount]
      exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hV' _) _) _) _).trans (by omega)
    · rw [compLeafNodes_renameM]
      exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hLf _) _) _) _).trans (by omega)
    · rw [compSmallCtrlNodes_renameM]
      exact (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right hSC _) _) _) _) _) _) _) _).trans (by omega)
    · rw [compLoopCtrlNodes_renameM]; simp only [Nat.zero_add, Nat.add_zero]; exact hLC'
  refine ⟨⟨fun hSC => ?_, fun hSC hSQ => ?_⟩, ?_, ?_⟩
  · rw [fig8ToSessOps_liftLen_eq]; refine (liftCompLen_elimDynRed_f8 (fun _ => 1100) Rraw).trans ?_
    have hSubI := liftCompLen_substQueryComp_ultra E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200 (dynTagQL _ E1 _ (fun _ => none) qL1) (dynTagQL _ _ _ _ (f8WithChalLen _ (fun _ => 1100))) (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) qCap hRtrL 100 (by decide) hEnvI hInitRE Cmid.init
    have hSubH := liftCompLen_substQueryComp_ultra E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200 (dynTagQL _ E1 _ (fun _ => none) qL1) (dynTagQL _ _ _ _ (f8WithChalLen _ (fun _ => 1100))) (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) qCap hRtrL 100 (by decide) hEnvFst (by rw [liftExprLen_of_qFree _ _ _ (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), C₂.Q]) .zero)) rfl]; dsimp only [tightExprLen]; omega) Cmid.handle
    have hSubF := liftCompLen_substQueryComp_ultra E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200 (dynTagQL _ E1 _ (fun _ => none) qL1) (dynTagQL _ _ _ _ (f8WithChalLen _ (fun _ => 1100))) (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) qCap hRtrL 100 (by decide) hEnvFst (by rw [liftExprLen_of_qFree _ _ _ (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero)) rfl]; dsimp only [tightExprLen]; omega) Cmid.finish
    have hSQI : compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init ≤ compSmallCtrlNodes R₀.init := compSQWeight_le_smallCtrl R₀.init
    have hSQH : compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle ≤ compSmallCtrlNodes R₀.handle := compSQWeight_le_smallCtrl R₀.handle
    have hSQF : compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ compSmallCtrlNodes R₀.finish := compSQWeight_le_smallCtrl R₀.finish
    dsimp only [Rraw, substQueryRed, liftCompLen]
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_right hSubI _) _)
      (Nat.add_le_add_right (Nat.add_le_add_right hSubH _) _))
      (Nat.add_le_add_right (Nat.add_le_add_right hSubF _) _)) 400).trans ?_
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
  · rw [fig8ToSessOps_liftLen_eq]; refine (liftCompLen_elimDynRed_f8 (fun _ => 1100) Rraw).trans ?_
    have hSubI := liftCompLen_substQueryComp_sharp E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200 (dynTagQL _ E1 _ (fun _ => none) qL1) (dynTagQL _ _ _ _ (f8WithChalLen _ (fun _ => 1100))) (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) qCap hRtrL 100 (by decide) hEnvI hInitRE Cmid.init
    have hSubH := liftCompLen_substQueryComp_sharp E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200 (dynTagQL _ E1 _ (fun _ => none) qL1) (dynTagQL _ _ _ _ (f8WithChalLen _ (fun _ => 1100))) (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) qCap hRtrL 15 le_rfl hEnvFst (by rw [liftExprLen_of_qFree _ _ _ (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), C₂.Q]) .zero)) rfl]; dsimp only [tightExprLen]; omega) Cmid.handle
    have hSubF := liftCompLen_substQueryComp_sharp E1 (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (fun _ => none) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (fun _ => rfl) (dynOpLen f8OpL) (dynOpW f8OpW) 200 (dynTagQL _ E1 _ (fun _ => none) qL1) (dynTagQL _ _ _ _ (f8WithChalLen _ (fun _ => 1100))) (fun _ => rfl) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) hMapSampL (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) qCap hRtrL 15 le_rfl hEnvFst (by rw [liftExprLen_of_qFree _ _ _ (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero)) rfl]; dsimp only [tightExprLen]; omega) Cmid.finish
    dsimp only [Rraw, substQueryRed, liftCompLen]
    refine (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add_right hSubI _) _)
      (Nat.add_le_add_right (Nat.add_le_add_right hSubH _) _))
      (Nat.add_le_add_right (Nat.add_le_add_right hSubF _) _)) 400).trans ?_
    simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega
  · rw [fig8ToSessOps_opW_eq]; refine (compOpW_elimDynRed_f8 Rraw).trans ?_
    have hSubI := compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl) (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvI (rExpr := liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]))) (by rw [exprOpW_liftStaticE]; rfl) Cmid.init
    have hSubH := compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl) (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvFst (rExpr := Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), C₂.Q]) .zero)) le_rfl Cmid.handle
    have hSubF := compOpW_substQueryComp_le (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (dynOpLen f8OpL) (dynOpW f8OpW) (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ => le_rfl) (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) 0 hEnvFst (rExpr := Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero)) le_rfl Cmid.finish
    have hQMono : ∀ {Γ t} (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t),
        compQWeight (fun g => compOpW (dynOpW f8OpW) (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g)) c ≤ compQWeight routerQOpWCap c := by
      intro _ _ c; induction c with
      | query g _ => exact (TightAdviceCore.compOpW_mono (fun o => by rcases o with o | (_ | _) <;> exact le_rfl) _).trans (hRtrWO g).1
      | _ => dsimp only [compQWeight]; omega
    have hQFW : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
        compOpW (dynOpW f8OpW) (liftStaticC (compilePureAuxComp M₀ c)) ≤ compOpW ckaOpW c := fun c =>
      (le_of_eq (compOpW_liftStaticC (dynOpW f8OpW) _)).trans
        (compOpW_compilePureAuxComp_le M₀ f8OpW ckaOpW (ckaOpMacro_opW hℓ defaultIdOf B0) (fun s => by cases s <;> rfl) (fun g => by cases g <;> rfl) c)
    have hCmidW : compOpW (dynOpW f8OpW) Cmid.init ≤ compOpW ckaOpW R₀.init ∧
        compOpW (dynOpW f8OpW) Cmid.handle ≤ compOpW ckaOpW R₀.handle ∧
        compOpW (dynOpW f8OpW) Cmid.finish ≤ compOpW ckaOpW R₀.finish ∧
        compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.init = compQWeight routerQOpWCap R₀.init ∧
        compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.handle = compQWeight routerQOpWCap R₀.handle ∧
        compQWeight (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap Cmid.finish = compQWeight routerQOpWCap R₀.finish := by
      have hWI := hQFW R₀.init; have hWH := hQFW R₀.handle; have hWF := hQFW R₀.finish
      have hQI := (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.init)
      have hQH := (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.handle)
      have hQF' := (compQWeight_liftStaticC (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap _).trans (compQWeight_compilePureAuxComp_fsMulti defaultIdOf qep qR B0 routerQOpWCap R₀.finish)
      dsimp only [Cmid, compilePureAuxRedLift, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR, compOpW, exprOpW, compQWeight]
      rw [hA.splitIn_eq, hA.adaptAIn_eq, hA.adaptAOut_eq, hA.adaptOut_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [compOpW_renameM, exprOpW_renameM]; dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, exprOpW, dynOpW]
        exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hWI _) _) _) _).trans (by omega)
      · rw [compOpW_renameM, exprOpW_renameM, exprOpW_renameM, hA.qW, hA.rW]
        exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hWH _) _) _) _).trans (by omega)
      · rw [compOpW_renameM, exprOpW_renameM, exprOpW_renameM]; dsimp only [exprOpW]
        exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right hWF _) _) _) _).trans (by omega)
      · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]; simp only [Nat.zero_add, Nat.add_zero]; exact hQI
      · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]; simp only [Nat.zero_add, Nat.add_zero]; exact hQH
      · rw [TightAdviceMacro.compQWeight_renameM (I := fsaeadMultiAtomicIface ℓ Pt qep qR B0) routerQOpWCap]; simp only [Nat.zero_add, Nat.add_zero]; exact hQF'
    have hQI := hQMono Cmid.init; have hQH := hQMono Cmid.handle; have hQF' := hQMono Cmid.finish
    dsimp only [Rraw, substQueryRed, compOpW, exprOpW]; simp only [Nat.add_zero]
    refine (Nat.add_le_add (Nat.add_le_add hSubI hSubH) hSubF).trans ?_
    simp only [Nat.mul_zero, Nat.add_zero]
    exact (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add hCmidW.1 (hQI.trans (le_of_eq hCmidW.2.2.2.1)))
      (Nat.add_le_add hCmidW.2.1 (hQH.trans (le_of_eq hCmidW.2.2.2.2.1))))
      (Nat.add_le_add hCmidW.2.2.1 (hQF'.trans (le_of_eq hCmidW.2.2.2.2.2)))).trans (by omega)
  · have hCmidOps : ∀ {Γ t} (c : Comp (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ Γ t),
        CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) (liftStaticC (compilePureAuxComp M₀ c)) := fun c =>
      compOps_liftStaticC (fun _ h => h) _ (Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_compilePureAuxComp M₀
        (P := fun o => fig8SmallHmacOpB o = true) (exprOps_ckaOpMacro_smallHmac defaultIdOf B0) (fun s => by cases s <;> trivial) (fun g => by cases g <;> trivial) c)
    refine redOps_elimDynRed_smallHmac Rraw ?_ ?_ ?_
    · dsimp only [Rraw, substQueryRed]
      exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtrWO g).2)
        (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])))
        (fun _ v => by cases v with | zero => trivial | succ w => exact nomatch w)
        (by dsimp only [initRouterStExpr, liftStaticE, ExprOps]; repeat' constructor) Cmid.init
        ⟨by rw [hA.splitIn_eq]; dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, ExprOps]; trivial,
         trivial, trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
         by rw [hA.adaptAIn_eq]; dsimp only [Expr.wkTop1, Expr.renameM, CompOps, ExprOps]; repeat' constructor⟩,
        by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
    · dsimp only [Rraw, substQueryRed]
      exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtrWO g).2)
        (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), C₂.Q]) .zero))
        (fun _ v => by cases v with | zero => dsimp only [ExprOps]; trivial | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
        (by dsimp only [ExprOps]) Cmid.handle
        ⟨trivial, ⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2 hA.qOps⟩, trivial,
         (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
         ⟨⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2 hA.rOps⟩, by dsimp only [CompOps, ExprOps]; repeat' constructor⟩⟩,
        by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
    · dsimp only [Rraw, substQueryRed]
      exact ⟨Computational.Proofs.WordRAM.Session.Fig8AstOps.compOps_substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (mapSamp := fun s _ e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e) (fun _ _ _ he => by dsimp only [CompOps]; exact he) (fun g => (hRtrWO g).2)
        (Expr.snd (Expr.var (Γ := [.prod Cmid.σ (routerStTy ℓ Pt), .bool]) .zero))
        (fun _ v => by cases v with | zero => dsimp only [ExprOps]; trivial | succ w => cases w with | zero => trivial | succ w' => exact nomatch w')
        (by dsimp only [ExprOps]) Cmid.finish
        ⟨trivial, by rw [hA.adaptAOut_eq]; dsimp only [Expr.wkTop1, Expr.renameM, CompOps, ExprOps]; repeat' constructor,
         trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (hCmidOps _),
         by rw [hA.adaptOut_eq]; dsimp only [Expr.wkTop1, Expr.renameM, CompOps, ExprOps]; repeat' constructor⟩,
        by dsimp only [CompOps, ExprOps]⟩

private theorem elimDynRed_fb_tight {κ : Type} {G : OracleSpec κ} {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) G C₂ .unit .unit .bool .bool)
    (hL : liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100))) R_fb.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100))) R_fb.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (dynOpQTbl (f8Tbl (W := FsG Pt ℓ))) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (dynOpLen f8OpL) 200
        (dynTagQL (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (f8Tbl (W := FsG Pt ℓ)) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) (f8WithChalLen (fsaeadHeaderIface ℓ Pt) (fun _ => 1100))) R_fb.finish ≤ 600)
    (hW : compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) R_fb.init +
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) R_fb.handle +
      compOpW (dynOpW (f8OpW (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam))) R_fb.finish = 0)
    (hO : CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R_fb.init ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R_fb.handle ∧
      CompOps (fig8SmallHmacOpExt (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)) R_fb.finish) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_fb
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤ 1000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle + compOpW (sessOpWTight ℓ) RS.finish = 0 ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  refine ⟨?_, ?_, redOps_elimDynRed_smallHmac R_fb hO.1 hO.2.1 hO.2.2⟩
  · rw [fig8ToSessOps_liftLen_eq]; exact (liftCompLen_elimDynRed_f8 (fun _ => 1100) R_fb).trans (by omega)
  · rw [fig8ToSessOps_opW_eq]; exact Nat.eq_zero_of_le_zero ((compOpW_elimDynRed_f8 R_fb).trans hW.le)

/-- Generic tight transfer for `elimDynRed LiftF (compileFsMultiAtomicExt ...)` (`redFSAuth`). -/
theorem elimDynRed_compileFsMultiAtomicExt_tight_le (hℓ : ℓ < 10 ^ 6)
    (stage la : Bool) (j qep qR B0 L W QL QW V SC LC : ℕ)
    (hqep : qep < 2 ^ 95) (hB0 : B0 < 2 ^ 95)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8G Pt ℓ)
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hB : MultiFsSrcBounds B0 L W QL QW V SC LC R₀) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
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
      L + QL + 9 * V + 215 * SC + 1180 * LC + 12000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤ W + QW ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  have _ := hqep; have _ := hB0
  intro R RS
  by_cases hG : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  · let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt)
      (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
      (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish)
    have hDef : compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ =
        substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) Cmid := by
      dsimp only [compileFsMultiAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨⟨hLc, _⟩, hW, hO⟩ := elimDynRed_multiFs_core (K := K) (decT := decT) hℓ stage la j qep qR B0 L W QL QW V SC 0 LC
      (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) ckaToFig8AdaptersExt_bounds routerQLenCap (fun g => by cases g <;> decide)
      R₀ hB.qfLen hB.opW hB.qLen hB.qOpW hB.varC hB.loopCtrl
    exact ⟨hLc hB.smallCtrl, hW, hO⟩
  · let R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
      { σ := .unit, init := .ret (.pair .unit .unit), handle := .ret (.pair (.inl .none) .unit), finish := .ret (.bool false) }
    have hDef : compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ = R_fb := by
      dsimp only [compileFsMultiAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨hL, hW, hO⟩ := elimDynRed_fb_tight (K := K) (decT := decT) R_fb
      (by dsimp only [R_fb, liftCompLen]; simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega)
      rfl ⟨by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor, by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor, by dsimp only [R_fb, CompOps, ExprOps]⟩
    exact ⟨hL.trans (by omega), hW.le.trans (Nat.zero_le _), hO⟩

/-- Generic tight transfer for `elimDynRed LiftF (compileFsMultiDFAtomicExt ...)` (`B_fs` / `B_fs_u`). -/
theorem elimDynRed_compileFsMultiDFAtomicExt_tight_le (hℓ : ℓ < 10 ^ 6)
    (stage la : Bool) (j qep qR B0 L W QL QW V SC LC : ℕ)
    (hqep : qep < 2 ^ 95) (hB0 : B0 < 2 ^ 95)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8DFG Pt ℓ)
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hB : MultiFsSrcBounds B0 L W QL QW V SC LC R₀) :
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
      L + QL + 9 * V + 215 * SC + 1180 * LC + 12000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤ W + QW ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  have _ := hqep; have _ := hB0
  intro R RS
  by_cases hG : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  · let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt)
      (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
      (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish)
    have hDef : compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ =
        substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) Cmid := by
      dsimp only [compileFsMultiDFAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨⟨hLc, _⟩, hW, hO⟩ := elimDynRed_multiFs_core (K := K) (decT := decT) hℓ stage la j qep qR B0 L W QL QW V SC 0 LC
      (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) ckaDFToFig8AdaptersExt_bounds routerQLenCap (fun g => by cases g <;> decide)
      R₀ hB.qfLen hB.opW hB.qLen hB.qOpW hB.varC hB.loopCtrl
    exact ⟨hLc hB.smallCtrl, hW, hO⟩
  · let R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
      { σ := .unit, init := .ret (.pair .unit .unit), handle := .ret (.pair (.inl .none) .unit), finish := .ret (.bool false) }
    have hDef : compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ = R_fb := by
      dsimp only [compileFsMultiDFAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨hL, hW, hO⟩ := elimDynRed_fb_tight (K := K) (decT := decT) R_fb
      (by dsimp only [R_fb, liftCompLen]; simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega)
      rfl ⟨by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor, by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor, by dsimp only [R_fb, CompOps, ExprOps]⟩
    exact ⟨hL.trans (by omega), hW.le.trans (Nat.zero_le _), hO⟩

/-- Unconditional sharp `qFree`-aware DF transfer core (used by `TightAdviceOuterDFRouter`). -/
theorem elimDynRed_compileFsMultiDFAtomicExt_sharp_core (hℓ : ℓ < 10 ^ 6) (stage la : Bool)
    (j qep qR B0 : ℕ) {L W QL QW V SC SQ LC : ℕ}
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (Fig8DFG Pt ℓ)
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hQF : qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.handle +
      qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.finish ≤ L)
    (hW : compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ W)
    (hQL : compQWeight routerQLenCapSharpVal R₀.init + compQWeight routerQLenCapSharpVal R₀.handle +
      compQWeight routerQLenCapSharpVal R₀.finish ≤ QL)
    (hQW : compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
      compQWeight routerQOpWCap R₀.finish ≤ QW)
    (hV : (compVarCount R₀.init + compOpW ckaVarC R₀.init + compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
      (compVarCount R₀.handle + compOpW ckaVarC R₀.handle + compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
      (compVarCount R₀.finish + compOpW ckaVarC R₀.finish + compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ V)
    (hSC : 2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle + compSmallCtrlNodes R₀.finish ≤ SC)
    (hSQ : 2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
      compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
      compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ SQ)
    (hLC : compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle + compLoopCtrlNodes R₀.finish ≤ LC) :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀)
    let RS := fig8ToSessOps K decT R
    liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.init +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.handle +
      liftCompLen (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤
      L + QL + 9 * V + 105 * SC + 210 * SQ + 1000 * LC + 15000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish ≤ W + QW ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  intro R RS
  by_cases hG : ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0
  · let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Cmid := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (fSortCKA ℓ Pt)
      (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀.σ
      (compilePureAuxComp M₀ R₀.init) (compilePureAuxComp M₀ R₀.handle) (compilePureAuxComp M₀ R₀.finish)
    have hDef : compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ =
        substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
          (liftStaticE (initRouterStExpr ℓ Pt C Dh encPt encT lam))
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) Cmid := by
      dsimp only [compileFsMultiDFAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨⟨_, hLs⟩, hW', hO⟩ := elimDynRed_multiFs_core (K := K) (decT := decT) hℓ stage la j qep qR B0 L W QL QW V SC SQ LC
      (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) ckaDFToFig8AdaptersExt_bounds routerQLenCapSharpVal (fun _ => le_rfl)
      R₀ hQF hW hQL hQW hV hLC
    exact ⟨hLs hSC hSQ, hW', hO⟩
  · let R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
      { σ := .unit, init := .ret (.pair .unit .unit), handle := .ret (.pair (.inl .none) .unit), finish := .ret (.bool false) }
    have hDef : compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀ = R_fb := by
      dsimp only [compileFsMultiDFAtomicExt]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨hL, hW', hO⟩ := elimDynRed_fb_tight (K := K) (decT := decT) R_fb
      (by dsimp only [R_fb, liftCompLen]; simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega)
      rfl ⟨by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor, by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor, by dsimp only [R_fb, CompOps, ExprOps]⟩
    exact ⟨hL.trans (by omega), hW'.le.trans (Nat.zero_le _), hO⟩

/-- Tight bound for `elimDynRed LiftF dummyFsStage2AtomicProgExt` (fallback branch). -/
theorem elimDynRed_dummyFsStage2AtomicProgExt_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam)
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
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤ 6000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish = 0 ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R := by
  intro R RS
  by_cases hG : ℓ < 10 ^ 6
  · let R_pos := compilePureAuxRedLift ℓ Pt C Dh encPt encT lam (I₂ := fsaeadHeaderIface ℓ Pt)
      (C₁ := prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      (fSortCKA ℓ Pt) (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) .unit (.ret (.pair .unit .unit))
      (.caseSum (.var (.succ .zero)) (.caseSum (.var .zero) (.caseSum (.var .zero) (.caseSum (.var .zero) (.caseSum (.var .zero)
        (.ret (.pair (.inl (.inl (.inl (.inl (.inl .none))))) .unit)) (.ret (.pair (.inl (.inl (.inl (.inl (.inr .none))))) .unit)))
        (.ret (.pair (.inl (.inl (.inl (.inr .none)))) .unit))) (.ret (.pair (.inl (.inl (.inr .none))) .unit)))
        (.ret (.pair (.inl (.inr .none)) .unit))) (.ret (.pair (.inr .none) .unit))) (.ret (.bool false))
    have hDef : dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam = R_pos := by dsimp only [dummyFsStage2AtomicProgExt, ReductionDsl.MacroLift.guardRed]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    have hA := ckaDFToFig8AdaptersExt_bounds (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
    have hQL := hA.qL; have hRL := hA.rL; have hQFQ := hA.qF; have hQFR := hA.rF
    have hQW := hA.qW; have hRW := hA.rW
    dsimp only [ckaDFToFig8AdaptersExt] at hQL hRL hQFQ hQFR hQW hRW
    refine ⟨?_, ?_, ?_⟩
    · rw [fig8ToSessOps_liftLen_eq]; refine (liftCompLen_elimDynRed_f8 (fun _ => 1100) R_pos).trans ?_
      dsimp only [R_pos, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR, liftStaticC, liftCompLen]
      rw [liftCompLen_renameM, liftCompLen_renameM, liftCompLen_renameM]
      dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, dynOpQTbl, dynOpLen]
      simp only [liftCompLen, liftExprLen, qFree, tightExprLen]
      rw [qFree_renameM, qFree_renameM, qFree_renameM, qFree_renameM, qFree_renameM, hQFQ, hQFR,
        tightExprLen_renameM, tightExprLen_renameM, tightExprLen_renameM, tightExprLen_renameM, tightExprLen_renameM]
      simp only [liftExprLen, qFree, dynOpQTbl, tightExprLen, dynOpLen, liftStaticE, Option.isSome, Bool.not_false, Bool.and_true, ↓reduceIte]; omega
    · rw [fig8ToSessOps_opW_eq]; refine Nat.eq_zero_of_le_zero ((compOpW_elimDynRed_f8 R_pos).trans ?_)
      dsimp only [R_pos, compilePureAuxRedLift, ckaDFToFig8AdaptersExt, Comp.wkTop2, Comp.wkTop3, Expr.wkTop1, callAdaptR, liftStaticC]
      simp only [compOpW, exprOpW, compOpW_renameM, exprOpW_renameM, hQW, hRW]
      dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, liftStaticE, exprOpW, dynOpW]; omega
    · refine redOps_elimDynRed_smallHmac R_pos ?_ ?_ ?_
      · exact ⟨by dsimp only [fig8SplitInExt, dynPartyIdKeyE, dynIdKeyE, ExprOps]; trivial, trivial, trivial,
          (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (by dsimp only [liftStaticC, liftStaticE, CompOps, ExprOps]; repeat' constructor),
          by dsimp only [CompOps, ExprOps]; repeat' constructor⟩
      · exact ⟨trivial, ⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2 hA.qOps⟩, trivial,
          (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (by dsimp only [liftStaticC, liftStaticE, CompOps, ExprOps]; repeat' constructor),
          ⟨⟨trivial, (Computational.Proofs.WordRAM.Compile.LiftOpsOn.exprOps_renameM _ _).2 hA.rOps⟩, by dsimp only [CompOps, ExprOps]; repeat' constructor⟩⟩
      · exact ⟨trivial, by dsimp only [ckaDFToFig8AdaptersExt, Expr.wkTop1, CompOps, ExprOps]; repeat' constructor, trivial,
          (Computational.Proofs.WordRAM.Compile.LiftOpsOn.compOps_renameM _ _).2 (by dsimp only [liftStaticC, liftStaticE, CompOps, ExprOps]),
          by dsimp only [ckaDFToFig8AdaptersExt, Expr.wkTop1, CompOps, ExprOps]; repeat' constructor⟩
  · let R_fb : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (fsaeadHeaderIface ℓ Pt) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool :=
      { σ := .unit, init := .ret (.pair .unit .unit), handle := .ret (.pair (.inl .none) .unit), finish := .ret (.bool false) }
    have hDef : dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam = R_fb := by
      dsimp only [dummyFsStage2AtomicProgExt, ReductionDsl.MacroLift.guardRed]; split_ifs; rfl
    dsimp only [R, RS]; rw [hDef]
    obtain ⟨hL, hW, hO⟩ := elimDynRed_fb_tight (K := K) (decT := decT) R_fb
      (by dsimp only [R_fb, liftCompLen]; simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega)
      rfl ⟨by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor, by dsimp only [R_fb, CompOps, ExprOps]; repeat' constructor, by dsimp only [R_fb, CompOps, ExprOps]⟩
    exact ⟨hL.trans (by omega), hW, hO⟩

/-- Tight bound for `elimDynRed LiftF (liftStaticRed (dummyFig8SmRed ...))`. -/
theorem elimDynRed_liftStaticRed_dummyFig8SmRed_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (liftStaticRed (dummyFig8SmRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))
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
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤ 1000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish = 0 ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R :=
  elimDynRed_fb_tight (K := K) (decT := decT) _
    (by dsimp only [liftStaticRed, dummyFig8SmRed, liftStaticC, liftStaticE, liftCompLen]; simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega)
    rfl
    ⟨by dsimp only [liftStaticRed, dummyFig8SmRed, liftStaticC, liftStaticE, CompOps, ExprOps]; repeat' constructor,
     by dsimp only [liftStaticRed, dummyFig8SmRed, liftStaticC, liftStaticE, CompOps, ExprOps]; repeat' constructor,
     trivial⟩

/-- Tight bound for `elimDynRed LiftF (liftStaticRed (dummyFig8SmDFRed ...))`. -/
theorem elimDynRed_liftStaticRed_dummyFig8SmDFRed_tight_le :
    let R := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (liftStaticRed (dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)))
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
        sessOpLenTight 75 (sessBaseTagLenSharp (fun _ => 1100)) RS.finish ≤ 1000 ∧
    compOpW (sessOpWTight ℓ) RS.init + compOpW (sessOpWTight ℓ) RS.handle +
      compOpW (sessOpWTight ℓ) RS.finish = 0 ∧
    RedOps (fun o => fig8SmallHmacOpB (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh)
      (encPt := encPt) (encT := encT) (lam := lam) o = true) R :=
  elimDynRed_fb_tight (K := K) (decT := decT) _
    (by dsimp only [liftStaticRed, dummyFig8SmDFRed, liftStaticC, liftStaticE, liftCompLen]; simp only [liftExprLen, qFree, tightExprLen, Bool.and_true, ↓reduceIte]; omega)
    rfl
    ⟨by dsimp only [liftStaticRed, dummyFig8SmDFRed, liftStaticC, liftStaticE, CompOps, ExprOps]; repeat' constructor,
     by dsimp only [liftStaticRed, dummyFig8SmDFRed, liftStaticC, liftStaticE, CompOps, ExprOps]; repeat' constructor,
     trivial⟩

end MultiFsTransfers

end Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros
