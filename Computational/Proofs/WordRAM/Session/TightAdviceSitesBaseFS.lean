/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFsCompiledReds appears in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy  -- proof-setup: allow-public-import Red1RelocCap / Red2RelocCap / Red2CoinCap / SessRelocBudget appear in exported theorem types
public import Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy  -- proof-setup: allow-public-import relocTightPolicy / sessRelocBudget_tight33 appear in exported theorem types
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.TightAdviceAstBridge
import Computational.Proofs.WordRAM.Session.TightAdviceBudget
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceS2
import Computational.Proofs.WordRAM.Session.TightAdviceSitesCore

/-!
# Site-Aware `2 ^ 33` (`1 GiB`) Caps for All 9 FS Base Reductions (`TightAdviceSitesBaseFS`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Specifications/` or `Theorems/`).

Proves all 9 FS fields of `SessRedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33` for
`DynIdsTransducers.dynFsCompiledReds`:
* **5 one-stage XS (`100M` bits, `170M` relocBits, zero AST walk):**
  `pubRed` (`≤ 168.55M`), `slotSaltRed m` (`≤ 167.45M`), `lSaltRed` (`≤ 168.26M`),
  `slotWireRed m` (`≤ 167.45M`), `lWireRed` (`≤ 166.98M`).
* **2 two-stage S multi-slot (`180M` bits, `320M` relocBits, exact AST `qSites ≤ 68`):**
  `multiRed la` (`≤ 313.59M`), `multiRedAuth la` (`≤ 313.59M`).
* **2 two-stage S PRG coin-target (`180M` bits, `3,200M` coinBits + bonus `320M` relocBits):**
  `prgRedZero m` (`coinBits ≤ 3,180M`, `qSites ≤ 68`, `hSites ≤ 74`, `relocBits ≤ 313.59M`),
  `prgRedAuth m` (`coinBits ≤ 3,180M`, `qSites ≤ 68`, `hSites ≤ 74`, `relocBits ≤ 313.59M`).
-/

public section

namespace Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseFS

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.E2E.RAM (FsPubG SaltPrfG SlotG WireG fsQ sessionRAMTimeMax)
open _root_.MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (Comp Expr Iface Ops Sig Ty atomicFsOps atomicSig coinOnlyBaseIface
  fsaeadRatchetCodec)
open SessionPrim (sessPrimSpec)

open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy multiMacroBundle
  prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureComp compilePureTwoStageRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadRDecExpr aeadREncExpr chainGenExpr
  eqFig8PubAdExpr eqPlainExpr eqWireSaltCtExpr eqWireSignalHdrExpr lHeaderExpr opPtEncPk opPure
  opSym optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl TEmbed liftRed2)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl ptEncTbl symTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW exprOpW)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR reSampR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynExtOps dynPartyIdKeyE elimDynComp
  elimDynRed2 liftStaticC liftStaticE pureOpLiftFs)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt dynFsLSaltRed dynFsLWireRed dynFsMultiRed dynFsMultiRedAuth
  dynFsMultiRedAuthExt dynFsMultiRedExt dynFsPrgRedAuth dynFsPrgRedAuthExt dynFsPrgRedZero
  dynFsPrgRedZeroExt dynFsSlotSaltRed dynFsSlotWireRed fsMultiRedAtomicExt
  fsMultiRedAuthAtomicExt fsPrgRedAuthAtomicExt fsPrgRedZeroAtomicExt hybOpMacroExt hybOpsOf
  multiMacroBundleExt prgZeroMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsCompileCodeInst
  dynFsCompiledReds dynFsPubCC dynFsSlotCC)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code FsAdv2Code fsLiftRest1
  fsLiftRest2 fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsaeadPubQC fsRatchet2StageRC
  saltPrfQC slotOtccaQC wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsCoinSampCode fsEMF fsEMF0)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR fsLiftCoin2R fsSampFn)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed liftRestRed2)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (Red1StaticCap Red2StaticCap
  SessChainBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy (Red1RelocCap Red2CoinCap
  Red2RelocCap SessRelocBudget)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (compOpW_mono compOpW_renameM
  exprOpW_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compSQWeight)
open Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy (red1HSites red1QSites red2HSites
  red2QSites relocTightPolicy sessRelocBudget_tight33)
open Computational.Proofs.WordRAM.Session.TightAdviceS2 (dynFsCompiledReds_tight36)
open Computational.Proofs.WordRAM.Session.TightAdviceSitesCore (codecCodeNoQHM_dynFsPubCC
  codecCodeNoQHM_dynFsSlotCC compOpW_compilePureComp_eq compOpW_elimDynComp_zero compOpW_reSampC_eq
  compQueries_inlR compQueries_liftC_eq compQueries_reSampC compSQWeight_compilePureComp_eq
  compSQWeight_elimDynComp_eq compSQWeight_zero_one_eq_compQueries compileRed2B_sites_gen
  compileRedB_sites_gen extNoQHM_fsEMF extNoQHM_fsEMF0 fsCoinQC_qhLe fsaeadPubQC_qhLe
  noQHM_atomicSignalMsgParseTbl noQHM_finishPCN noQHM_fsRatchet2StageRC noQHM_handlePCN
  noQHM_initPCN opQInd red1RelocCap_relocTight_of_static_and_lenRatio
  red2RelocCap_relocTight_of_static_and_sites saltPrfQC_qhLe sampNoQHM_fsAdvSampCode
  sampNoQHM_fsCoinSampCode sampQInd slotOtccaQC_qhLe wireOtccaQC_qhLe)

/-! ## §1. Exact Query-Indicator Transfer Helpers for `atomicFsOps` & `HybridCosted` -/

section FsQuerySites

attribute [local irreducible]
  CryptoGames.Ratchet.LibsignalInst.lAeadR
  CryptoGames.Ratchet.LibsignalInst.lChainPRG
  CryptoGames.Ratchet.LibsignalInst.lIdeal
  Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec
  Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf

private def fsOpQInd {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem opQInd_fsTbl_eq {ℓ : ℕ} {Pt : Type} {ι' : Type} {T' : OracleSpec ι'}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T') (C : Crypto) (encT : Pt → PublicKey)
    (o : (atomicFsOps ℓ Pt C encT).Op) :
    opQInd (fsTbl ℓ Pt pe C encT) o = fsOpQInd o := by
  rcases o with p | (⟨⟩ | s)
  · rfl
  · rfl
  · cases s <;> rfl

private def dynZeroOpW {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (opW : O.Op → ℕ) :
    (dynExtOps O).Op → ℕ
  | Sum.inl o => opW o
  | Sum.inr _ => 0

private theorem exprOpW_liftStaticE_zero {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
      exprOpW (dynZeroOpW opW) (liftStaticE e) = exprOpW opW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprOpW_liftStaticE_zero opW a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b => by
      dsimp only [liftStaticE, exprOpW]
      rw [exprOpW_liftStaticE_zero opW a, exprOpW_liftStaticE_zero opW b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => by
      dsimp only [liftStaticE, exprOpW]
      rw [exprOpW_liftStaticE_zero opW a, exprOpW_liftStaticE_zero opW b,
        exprOpW_liftStaticE_zero opW c]
  | _, _, .op o a => by
      dsimp only [liftStaticE, exprOpW, dynZeroOpW]
      rw [exprOpW_liftStaticE_zero opW a]

private theorem compOpW_liftStaticC_zero {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (opW : O.Op → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compOpW (dynZeroOpW opW) (liftStaticC c) = compOpW opW c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpW_liftStaticE_zero opW e
  | _, _, .bind c k => by
      dsimp only [liftStaticC, compOpW]
      rw [compOpW_liftStaticC_zero opW c, compOpW_liftStaticC_zero opW k]
  | _, _, .ite e c k | _, _, .caseOpt e c k | _, _, .caseSum e c k => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE_zero opW e, compOpW_liftStaticC_zero opW c,
        compOpW_liftStaticC_zero opW k]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE_zero opW e, compOpW_liftStaticC_zero opW b]
  | _, _, .consumeFirstM _ l b mk | _, _, .foldM _ l mk b => by
      dsimp only [liftStaticC, compOpW]
      rw [exprOpW_liftStaticE_zero opW l, exprOpW_liftStaticE_zero opW mk,
        compOpW_liftStaticC_zero opW b]

private theorem compSQWeight_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      compSQWeight sW qW (liftStaticC c) = compSQWeight sW qW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [liftStaticC, compSQWeight]
      rw [compSQWeight_liftStaticC sW qW c, compSQWeight_liftStaticC sW qW k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      compSQWeight_liftStaticC sW qW b

private theorem compSQWeight_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {sW₁ sW₂ : I.smp.Samp → ℕ} {qW₁ qW₂ : I.Tag → ℕ}
    (hs : ∀ s, sW₁ s ≤ sW₂ s) (hq : ∀ g, qW₁ g ≤ qW₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compSQWeight sW₁ qW₁ c ≤ compSQWeight sW₂ qW₂ c
  | _, _, .ret _ => le_rfl
  | _, _, .sample s _ => hs s
  | _, _, .query g _ => hq g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      Nat.add_le_add (compSQWeight_mono hs hq c) (compSQWeight_mono hs hq k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSQWeight_mono hs hq b

private theorem compSQWeight_add {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sW₁ sW₂ : I.smp.Samp → ℕ) (qW₁ qW₂ : I.Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compSQWeight sW₁ qW₁ c + compSQWeight sW₂ qW₂ c =
        compSQWeight (fun s => sW₁ s + sW₂ s) (fun g => qW₁ g + qW₂ g) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [compSQWeight]
      rw [← compSQWeight_add sW₁ sW₂ qW₁ qW₂ c, ← compSQWeight_add sW₁ sW₂ qW₁ qW₂ k]; omega
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSQWeight_add sW₁ sW₂ qW₁ qW₂ b

private theorem compSQWeight_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (r : ∀ ⦃u⦄, _root_.ReductionDsl.Var Γ u → _root_.ReductionDsl.Var Δ u)
      (c : Comp O I Γ t),
      compSQWeight sW qW (c.renameM r) = compSQWeight sW qW c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, r, .bind c k | _, _, _, r, .ite _ c k | _, _, _, r, .caseOpt _ c k
  | _, _, _, r, .caseSum _ c k => by
      dsimp only [Comp.renameM, compSQWeight]
      rw [compSQWeight_renameM sW qW _ c, compSQWeight_renameM sW qW _ k]
  | _, _, _, r, .iter _ _ b | _, _, _, r, .findM _ _ b | _, _, _, r, .anyM _ _ b
  | _, _, _, r, .mapM _ _ b | _, _, _, r, .consumeFirstM _ _ b _ | _, _, _, r, .foldM _ _ _ b =>
      compSQWeight_renameM sW qW _ b

private theorem compOpW_fs_elimDyn {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I Γ t) :
    compOpW (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
        (elimDynComp (pureOpLiftFs ℓ Pt C encT) c) =
      compOpW (dynZeroOpW (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) c := by
  rw [compOpW_elimDynComp_zero (pureOpLiftFs ℓ Pt C encT) fsOpQInd
    (fun _ => Nat.zero_add _)
    (fun _ => Nat.zero_add _)]
  rfl

private theorem compQueries_fsLift_raw {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T}
    (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I) (E : TEmbed T T')
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (Rt : Computational.Proofs.ReductionDsl.OpQuery.RestQ (atomicSig ℓ Pt) T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t) :
    compQueries
        (Comp.inlR
          (I' := Computational.Proofs.ReductionDsl.OpQuery.withOpQ
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I f) E (fsTbl ℓ Pt pe C encT)
            (noStbl _))
          (Rt := Rt)
          (Computational.Proofs.ReductionDsl.OpQuery.liftC
            (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I f) E (fsTbl ℓ Pt pe C encT)
            (noStbl _) (reSampC f c))) =
      compOpW (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) c +
        compSQWeight (fun _ => 0) (fun _ => 1) c := by
  rw [compQueries_inlR, compQueries_liftC_eq]
  have hS0 : sampQInd (noStbl (T' := T') (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I f)) =
      fun _ => 0 := by
    funext s; rfl
  have hOpEq : opQInd (fsTbl ℓ Pt pe C encT) = fsOpQInd := by
    funext o; exact opQInd_fsTbl_eq pe C encT o
  rw [hS0, hOpEq, compOpW_reSampC_eq, compSQWeight_zero_one_eq_compQueries, compQueries_reSampC,
    ← compSQWeight_zero_one_eq_compQueries]

private def hybOpQ :
    Unit ⊕ Computational.Proofs.SpecLemmas.Reductions.Primitives.OTCCA.CostedTables.OtccaOp → ℕ
  | .inl () => 2
  | .inr .enc => 4
  | .inr .dec => 4
  | .inr .eqAD => 2
  | .inr .saltOf => 0
  | .inr .eqM => 0
  | .inr .eqC => 0
  | .inr .eqSalt => 0

private theorem astExprM_liftStaticE_fsOpQ {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    ⦃Γ : List (Ty (atomicSig ℓ Pt))⦄ ⦃t : Ty (atomicSig ℓ Pt)⦄
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec
          (coinOnlyBaseIface ℓ Pt)
          (dynZeroOpW (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))))
        (liftStaticE e) =
      Computational.Proofs.WordRAM.Compile.Auto.AstMetric.astExprM
        (Computational.Proofs.WordRAM.Compile.Auto.AstMetric.opWSpec
          (coinOnlyBaseIface ℓ Pt)
          (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))) e := by
  rw [← TightAdviceAstBridge.exprOpW_eq_ast, ← TightAdviceAstBridge.exprOpW_eq_ast]
  exact exprOpW_liftStaticE_zero (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) e

private theorem exprOpW_hybOpMacroExt_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (o : (hybOpsOf (Pt := Pt) ℓ C encT Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf).Op) :
    exprOpW (dynZeroOpW (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)))
      (hybOpMacroExt (Pt := Pt) ℓ C encT o) ≤ hybOpQ o := by
  have hLS := astExprM_liftStaticE_fsOpQ (ℓ := ℓ) (Pt := Pt) C encT
  rcases o with ⟨⟩ | o
  · rw [TightAdviceAstBridge.exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast
  · cases o <;> (rw [TightAdviceAstBridge.exprOpW_eq_ast (coinOnlyBaseIface ℓ Pt)]; auto_ast)

private theorem compOpW_sampleIdealComp_eq {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (mkUnif : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : _root_.ReductionDsl.AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hMk : ∀ {Γ} b, compOpW (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (mkUnif (Γ := Γ) b) = 0) :
    compOpW (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
      (sampleIdealComp ℓ Pt C encT mkUnif) = 2 := by
  dsimp only [sampleIdealComp, Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp, compOpW]
  simp only [hMk]
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.exprWkTop1, exprOpW]
  rw [exprOpW_renameM]
  dsimp only [signalEncodeSerOnlyExpr, lHeaderExpr, saltOfSlotAdExpr,
    Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr, opSym, opPure, opPtEncPk,
    pkLitExpr, exprOpW, fsOpQInd]

private theorem compSQWeight_sampleIdealComp_eq {ℓ : ℕ} {Pt : Type} (C : Crypto)
    (encT : Pt → PublicKey) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (mkUnif : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : _root_.ReductionDsl.AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hMk : ∀ {Γ} b, compSQWeight (fun _ => 0) (fun _ => 1) (mkUnif (Γ := Γ) b) = 0) :
    compSQWeight (fun _ => 0) (fun _ => 1) (sampleIdealComp ℓ Pt C encT mkUnif) = 0 := by
  dsimp only [sampleIdealComp, Computational.Proofs.ReductionDsl.FsAtomicOps.sampleU64Comp, compSQWeight]
  simp only [hMk]

private abbrev HSampLoc (CK MK AD M Ct : Type) [SampleableType CK] [SampleableType MK] :=
  _root_.ReductionDsl.unifSamplers (S := CryptoGames.FSAEAD.Costed.fsSig CK MK AD Unit M Ct)
    CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)

set_option maxHeartbeats 800000 in
private theorem fsMulti_sites_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (la : Bool) :
    let F := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    (red2QSites (F.multiRed la) ≤ 68 ∧ red2HSites (F.multiRed la) ≤ 74) ∧
    (red2QSites (F.multiRedAuth la) ≤ 68 ∧ red2HSites (F.multiRedAuth la) ≤ 74) := by
  let opW0 := dynZeroOpW (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
  let multiIface := Iface.withSamp
    (CryptoGames.OTCCA.Costed.otccaIface
      (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
        (CryptoGames.SM.Construction.Header Pt ×
          CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) Unit
        (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (CryptoGames.Ratchet.LibsignalInst.lIdeal C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT) 1)
    (HSampLoc (BitVec 256) (BitVec 256)
      (CryptoGames.SM.Construction.Header Pt ×
        CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
      (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt)
  have hBundle : ∀ {Γ t}
      (c : Comp (hybOpsOf (Pt := Pt) ℓ C encT
          Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf)
        multiIface Γ t),
      compOpW opW0 (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) +
        compSQWeight (fun _ => 0) (fun _ => 1)
          (compilePureComp (multiMacroBundleExt (Pt := Pt) ℓ C encT) c) ≤
        compOpW hybOpQ c +
          compSQWeight (fun s : multiIface.smp.Samp => match s with | Sum.inl () => 2 | Sum.inr _ => 0)
            (fun _ => 1) c := by
    intro Γ t c
    rw [compOpW_compilePureComp_eq, compSQWeight_compilePureComp_eq]
    have hOp : compOpW (fun o => exprOpW opW0 ((multiMacroBundleExt (Pt := Pt) ℓ C encT).opMacro o)) c ≤
        compOpW hybOpQ c :=
      compOpW_mono (fun o => exprOpW_hybOpMacroExt_le C encT o) c
    have hSQ1 :
        compSQWeight
          (fun s => compOpW opW0 ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
          (fun g => compOpW opW0 ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c ≤
        compSQWeight (fun s : multiIface.smp.Samp => match s with | Sum.inl () => 2 | Sum.inr _ => 0)
          (fun _ => 0) c := by
      refine compSQWeight_mono (fun s => ?_) (fun g => ?_) c
      · cases s with
        | inl u =>
            cases u
            have h1 := compOpW_liftStaticC_zero (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
              (sampleIdealComp ℓ Pt C encT (I := _root_.ReductionDsl.slotOtccaTargetIface ℓ Pt)
                (fun b => Comp.sample (I := _root_.ReductionDsl.slotOtccaTargetIface ℓ Pt)
                  (_root_.ReductionDsl.UniformSamplerTag.base b) .unit))
            have h2 := compOpW_sampleIdealComp_eq C encT
              (I := _root_.ReductionDsl.slotOtccaTargetIface ℓ Pt)
              (fun b => Comp.sample (I := _root_.ReductionDsl.slotOtccaTargetIface ℓ Pt)
                (_root_.ReductionDsl.UniformSamplerTag.base b) .unit)
              (fun _ => rfl)
            exact (h1.trans h2).le
        | inr s => rcases s with _ | _ | (_ | _) <;> exact le_rfl
      · cases g <;> exact le_rfl
    have hSQ2 :
        compSQWeight
          (fun s => compSQWeight (fun _ => 0) (fun _ => 1)
            ((multiMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
          (fun g => compSQWeight (fun _ => 0) (fun _ => 1)
            ((multiMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c ≤
        compSQWeight (fun _ => 0) (fun _ => 1) c := by
      refine compSQWeight_mono (fun s => ?_) (fun g => ?_) c
      · cases s with
        | inl u =>
            cases u
            have h1 := compSQWeight_liftStaticC (fun _ => 0) (fun _ => 1)
              (sampleIdealComp ℓ Pt C encT (I := _root_.ReductionDsl.slotOtccaTargetIface ℓ Pt)
                (fun b => Comp.sample (I := _root_.ReductionDsl.slotOtccaTargetIface ℓ Pt)
                  (_root_.ReductionDsl.UniformSamplerTag.base b) .unit))
            have h2 := compSQWeight_sampleIdealComp_eq C encT
              (I := _root_.ReductionDsl.slotOtccaTargetIface ℓ Pt)
              (fun b => Comp.sample (I := _root_.ReductionDsl.slotOtccaTargetIface ℓ Pt)
                (_root_.ReductionDsl.UniformSamplerTag.base b) .unit)
              (fun _ => rfl)
            exact (h1.trans h2).le
        | inr s => rcases s with _ | _ | (_ | _) <;> exact le_rfl
      · cases g <;> exact le_rfl
    have hSQAdd :
        compSQWeight (fun s : multiIface.smp.Samp => match s with | Sum.inl () => 2 | Sum.inr _ => 0)
          (fun _ => 0) c +
          compSQWeight (fun _ => 0) (fun _ => 1) c ≤
        compSQWeight (fun s : multiIface.smp.Samp => match s with | Sum.inl () => 2 | Sum.inr _ => 0)
          (fun _ => 1) c := by
      rw [compSQWeight_add]
      exact compSQWeight_mono (fun s => by omega) (fun g => le_rfl) c
    omega
  have hPR :
      let ae := CryptoGames.Ratchet.LibsignalInst.lAeadR C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT
        Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf
      let G := CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F
      let idl := CryptoGames.Ratchet.LibsignalInst.lIdeal C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT
      let N := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
      let cP := CryptoGames.FSAEAD.Thm5.Costed.hybHandlePreC ae G 1 1 maxForwardJumps (fsQ q) N N la
        (fun ia => Comp.sample (I := multiIface) (Sum.inl () : Unit ⊕ _) ia)
        (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC ae G 1 1 idl 1))
        (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialDecC ae G 1 1 idl 1))
      let cR := CryptoGames.FSAEAD.Thm5.Costed.hybResumeC
        (I₀ := CryptoGames.OTCCA.Costed.otccaIface
          (S := CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
            (CryptoGames.SM.Construction.Header Pt ×
              CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) Unit
            (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt)
          (.prod .nat (.base .ad)) (.base .msg) (.base .ct) idl 1)
        ae G 1 1 maxForwardJumps (fsQ q) la
      (compOpW hybOpQ cP +
          compSQWeight (fun s : multiIface.smp.Samp => match s with | Sum.inl () => 2 | Sum.inr _ => 0)
            (fun _ => 1) cP) +
        (compOpW hybOpQ cR +
          compSQWeight (fun s : multiIface.smp.Samp => match s with | Sum.inl () => 2 | Sum.inr _ => 0)
            (fun _ => 1) cR) ≤ 68 := by
    intro ae G idl N cP cR
    rw [TightAdviceAstBridge.compOpW_eq_ast hybOpQ cP,
      TightAdviceAstBridge.compOpW_eq_ast hybOpQ cR,
      TightAdviceAstBridge.compSQWeight_eq_ast _ _ cP,
      TightAdviceAstBridge.compSQWeight_eq_ast _ _ cR,
      TightAdviceAstBridge.astCompM_addSpec, TightAdviceAstBridge.astCompM_addSpec]
    dsimp only [cP, cR, ae, G, idl, N]
    auto_ast
  have hRC := noQHM_fsRatchet2StageRC (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
    (I := Computational.Proofs.WordRAM.Session.FsAssembly.fsPadIface ℓ Pt C encT (SlotG Pt ℓ)
      (Computational.Proofs.WordRAM.Session.FsReSamp.slotOtccaTargetIfaceR ℓ Pt w hw0))
    (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩
    w hw0 n q
  constructor
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv2Code.compile, dynFsMultiRed]
    have hEq : dynFsMultiRedExt (Pt := Pt) ℓ C encT (fsQ q) la =
        fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la := by
      unfold dynFsMultiRedExt guardTwoStageRed; simp only [hℓ, ↓reduceIte]
    rw [hEq]
    let E0 := fsEMF ℓ Pt C encT w (Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse.atomicSignalMsgParseTbl ℓ Pt w)
    let EC0 := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0 rfl)
      (slotOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ)
      (Computational.Proofs.WordRAM.Session.FsReSamp.slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0)
        (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
          (fsMultiRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la)))
    have hrc := hRC E0 EC0 RL
    have hSites := compileRed2B_sites_gen 35 w (extNoQHM_fsEMF ℓ Pt C encT w
        (noQHM_atomicSignalMsgParseTbl ℓ Pt w))
      (sampNoQHM_fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0 rfl)
      (slotOtccaQC_qhLe ℓ Pt C encT w hw0 n) RL _
      hrc.1 hrc.2.1 hrc.2.2.1 hrc.2.2.2.1 hrc.2.2.2.2.1 hrc.2.2.2.2.2
    have hQsum :
        compQueries RL.init + compQueries RL.handlePre + compQueries RL.resume +
          compQueries RL.handlePost + compQueries RL.chDone + compQueries RL.finish ≤ 68 := by
      dsimp only [RL, fsLiftRest2, liftRestRed2, liftRed2,
        Computational.Proofs.ReductionDsl.OpQuery.inlRed2, reSampR2]
      rw [compQueries_fsLift_raw, compQueries_fsLift_raw, compQueries_fsLift_raw,
        compQueries_fsLift_raw, compQueries_fsLift_raw, compQueries_fsLift_raw]
      dsimp only [elimDynRed2, compOpW, exprOpW, compSQWeight, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
        Expr.v4]
      simp only [compOpW_renameM, compSQWeight_renameM, compOpW_fs_elimDyn,
        compSQWeight_elimDynComp_eq, Nat.add_zero, Nat.zero_add]
      dsimp only [fsMultiRedAtomicExt, compilePureTwoStageRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
      have h1 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).init
      have h2 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).handlePre
      have h3 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).resume
      have h4 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).handlePost
      have h5 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).chDone
      have h6 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).finish
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC,
        CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.initHSE,
        CryptoGames.FSAEAD.Thm5.Costed.mkHS, CryptoGames.FSAEAD.Thm5.Costed.orE,
        CryptoGames.FSAEAD.Thm5.Costed.beqBoolE, CryptoGames.FSAEAD.Thm5.Costed.hsB,
        CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.hsLf,
        Expr.v0, Expr.v1] at h1 h4 h5 h6
      simp only [compOpW, exprOpW, compSQWeight, Nat.add_zero] at h1 h4 h5 h6
      have h10 : compOpW opW0 (compilePureComp (multiMacroBundleExt ℓ C encT) _) +
          compSQWeight (fun _ => 0) (fun _ => 1) (compilePureComp (multiMacroBundleExt ℓ C encT) _) ≤ 0 := h1
      have h40 : compOpW opW0 (compilePureComp (multiMacroBundleExt ℓ C encT) _) +
          compSQWeight (fun _ => 0) (fun _ => 1) (compilePureComp (multiMacroBundleExt ℓ C encT) _) ≤ 0 := h4
      have h50 : compOpW opW0 (compilePureComp (multiMacroBundleExt ℓ C encT) _) +
          compSQWeight (fun _ => 0) (fun _ => 1) (compilePureComp (multiMacroBundleExt ℓ C encT) _) ≤ 0 := h5
      have h60 : compOpW opW0 (compilePureComp (multiMacroBundleExt ℓ C encT) _) +
          compSQWeight (fun _ => 0) (fun _ => 1) (compilePureComp (multiMacroBundleExt ℓ C encT) _) ≤ 0 := h6
      have h23 :
          (compOpW opW0 (compilePureComp (multiMacroBundleExt ℓ C encT) _) +
            compSQWeight (fun _ => 0) (fun _ => 1) (compilePureComp (multiMacroBundleExt ℓ C encT) _)) +
          (compOpW opW0 (compilePureComp (multiMacroBundleExt ℓ C encT) _) +
            compSQWeight (fun _ => 0) (fun _ => 1) (compilePureComp (multiMacroBundleExt ℓ C encT) _)) ≤ 68 :=
        (Nat.add_le_add h2 h3).trans hPR
      have hComb : ∀ {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℕ},
          a1 + b1 ≤ 0 → (a2 + b2) + (a3 + b3) ≤ 68 → a4 + b4 ≤ 0 → a5 + b5 ≤ 0 → a6 + b6 ≤ 0 →
          a1 + b1 + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) + (a6 + b6) ≤ 68 := by
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
      exact hComb h10 h23 h40 h50 h60
    exact ⟨hSites.1.trans hQsum, hSites.2.1.trans (Nat.add_le_add_right (hSites.1.trans hQsum) 6)⟩
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv2Code.compile, dynFsMultiRedAuth]
    have hEq : dynFsMultiRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) la =
        fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la := by
      unfold dynFsMultiRedAuthExt guardTwoStageRed; simp only [hℓ, ↓reduceIte]
    rw [hEq]
    let E0 := fsEMF ℓ Pt C encT w (Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse.atomicSignalMsgParseTbl ℓ Pt w)
    let EC0 := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0 rfl)
      (slotOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ)
      (Computational.Proofs.WordRAM.Session.FsReSamp.slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0)
        (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
          (fsMultiRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) la)))
    have hrc := hRC E0 EC0 RL
    have hSites := compileRed2B_sites_gen 35 w (extNoQHM_fsEMF ℓ Pt C encT w
        (noQHM_atomicSignalMsgParseTbl ℓ Pt w))
      (sampNoQHM_fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0 rfl)
      (slotOtccaQC_qhLe ℓ Pt C encT w hw0 n) RL _
      hrc.1 hrc.2.1 hrc.2.2.1 hrc.2.2.2.1 hrc.2.2.2.2.1 hrc.2.2.2.2.2
    have hQsum :
        compQueries RL.init + compQueries RL.handlePre + compQueries RL.resume +
          compQueries RL.handlePost + compQueries RL.chDone + compQueries RL.finish ≤ 68 := by
      dsimp only [RL, fsLiftRest2, liftRestRed2, liftRed2,
        Computational.Proofs.ReductionDsl.OpQuery.inlRed2, reSampR2]
      rw [compQueries_fsLift_raw, compQueries_fsLift_raw, compQueries_fsLift_raw,
        compQueries_fsLift_raw, compQueries_fsLift_raw, compQueries_fsLift_raw]
      dsimp only [elimDynRed2, compOpW, exprOpW, compSQWeight, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
        Expr.v4]
      simp only [compOpW_renameM, compSQWeight_renameM, compOpW_fs_elimDyn,
        compSQWeight_elimDynComp_eq, Nat.add_zero, Nat.zero_add]
      dsimp only [fsMultiRedAuthAtomicExt, compilePureTwoStageRed,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
      have h1 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).init
      have h2 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).handlePre
      have h3 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).resume
      have h4 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).handlePost
      have h5 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).chDone
      have h6 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg _ _ 1 1 _ 1 (fsQ q)
        maxForwardJumps (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la).finish
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.multiRedAuthProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC,
        CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, CryptoGames.FSAEAD.Thm5.Costed.initHSE,
        CryptoGames.FSAEAD.Thm5.Costed.mkHS, Expr.v0, Expr.v1] at h1 h4 h5 h6
      simp only [compOpW, exprOpW, compSQWeight, Nat.add_zero] at h1 h4 h5 h6
      have h23 := (Nat.add_le_add h2 h3).trans hPR
      have hComb : ∀ {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℕ},
          a1 + b1 ≤ 0 → (a2 + b2) + (a3 + b3) ≤ 68 → a4 + b4 ≤ 0 → a5 + b5 ≤ 0 → a6 + b6 ≤ 0 →
          a1 + b1 + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) + (a6 + b6) ≤ 68 := by
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
      exact hComb h1 h23 h4 h5 h6
    exact ⟨hSites.1.trans hQsum, hSites.2.1.trans (Nat.add_le_add_right (hSites.1.trans hQsum) 6)⟩

set_option maxHeartbeats 800000 in
private theorem fsPrg_sites_le {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n q m : ℕ)
    (hℓ : ℓ < 10 ^ 6) :
    let F := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    (red2QSites (F.prgRedZero m) ≤ 68 ∧ red2HSites (F.prgRedZero m) ≤ 74) ∧
    (red2QSites (F.prgRedAuth m) ≤ 68 ∧ red2HSites (F.prgRedAuth m) ≤ 74) := by
  let opW0 := dynZeroOpW (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
  let prgIface := Iface.withSamp
    (Iface.withSamp
      (CryptoGames.PRG.Costed.prgIface
        (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
          (CryptoGames.SM.Construction.Header Pt ×
            CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) Unit
          (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt))
      (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
        (CryptoGames.Ratchet.LibsignalInst.lIdeal C
          Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT) 1))
    (HSampLoc (BitVec 256) (BitVec 256)
      (CryptoGames.SM.Construction.Header Pt ×
        CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
      (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt)
  let sWPrg : prgIface.smp.Samp → ℕ
    | Sum.inl (Sum.inr ()) => 2
    | Sum.inl (Sum.inl e) => Empty.elim e
    | Sum.inr _ => 0
  have hBundle : ∀ {Γ t}
      (c : Comp (hybOpsOf (Pt := Pt) ℓ C encT
          Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf)
        prgIface Γ t),
      compOpW opW0 (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) +
        compSQWeight (fun _ => 0) (fun _ => 1)
          (compilePureComp (prgZeroMacroBundleExt (Pt := Pt) ℓ C encT) c) ≤
        compOpW hybOpQ c + compSQWeight sWPrg (fun _ => 1) c := by
    intro Γ t c
    rw [compOpW_compilePureComp_eq, compSQWeight_compilePureComp_eq]
    have hOp : compOpW (fun o => exprOpW opW0 ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).opMacro o)) c ≤
        compOpW hybOpQ c :=
      compOpW_mono (fun o => exprOpW_hybOpMacroExt_le C encT o) c
    have hSQ1 :
        compSQWeight
          (fun s => compOpW opW0 ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
          (fun g => compOpW opW0 ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c ≤
        compSQWeight sWPrg (fun _ => 0) c := by
      refine compSQWeight_mono (fun s => ?_) (fun g => Empty.elim g) c
      cases s with
      | inl s =>
          cases s with
          | inl e => exact Empty.elim e
          | inr u =>
              cases u
              have h1 := compOpW_liftStaticC_zero (fsOpQInd (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT))
                (sampleIdealComp ℓ Pt C encT (I := coinOnlyBaseIface ℓ Pt)
                  (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt)
                    (_root_.ReductionDsl.UniformSamplerTag.base b) .unit))
              have h2 := compOpW_sampleIdealComp_eq C encT (I := coinOnlyBaseIface ℓ Pt)
                (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt)
                  (_root_.ReductionDsl.UniformSamplerTag.base b) .unit)
                (fun _ => rfl)
              exact (h1.trans h2).le
      | inr s => rcases s with _ | _ | (_ | _) <;> exact le_rfl
    have hSQ2 :
        compSQWeight
          (fun s => compSQWeight (fun _ => 0) (fun _ => 1)
            ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))
          (fun g => compSQWeight (fun _ => 0) (fun _ => 1)
            ((prgZeroMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) c ≤
        compSQWeight (fun _ => 0) (fun _ => 1) c := by
      refine compSQWeight_mono (fun s => ?_) (fun g => Empty.elim g) c
      cases s with
      | inl s =>
          cases s with
          | inl e => exact Empty.elim e
          | inr u =>
              cases u
              have h1 := compSQWeight_liftStaticC (fun _ => 0) (fun _ => 1)
                (sampleIdealComp ℓ Pt C encT (I := coinOnlyBaseIface ℓ Pt)
                  (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt)
                    (_root_.ReductionDsl.UniformSamplerTag.base b) .unit))
              have h2 := compSQWeight_sampleIdealComp_eq C encT (I := coinOnlyBaseIface ℓ Pt)
                (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt)
                  (_root_.ReductionDsl.UniformSamplerTag.base b) .unit)
                (fun _ => rfl)
              exact (h1.trans h2).le
      | inr s => rcases s with _ | _ | (_ | _) <;> exact le_rfl
    have hSQAdd :
        compSQWeight sWPrg (fun _ => 0) c + compSQWeight (fun _ => 0) (fun _ => 1) c ≤
        compSQWeight sWPrg (fun _ => 1) c := by
      rw [compSQWeight_add]
      exact compSQWeight_mono (fun s => by omega) (fun g => le_rfl) c
    omega
  have hRC := noQHM_fsRatchet2StageRC (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)
    (I := Computational.Proofs.WordRAM.Session.FsReSamp.fsCoinPadIfaceR ℓ Pt C encT w hw0)
    (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy (.prod _root_.ReductionDsl.BV256 _root_.ReductionDsl.BV256))
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩ w hw0 n q
  have hPR :
      let ae := CryptoGames.Ratchet.LibsignalInst.lAeadR C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT
        Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf
      let G := CryptoGames.Ratchet.LibsignalInst.lChainPRG C.F
      let idl := CryptoGames.Ratchet.LibsignalInst.lIdeal C
        Computational.Proofs.ReductionDsl.FsAtomicOps.clampedProtoSignalCodec ℓ encT
      let I₀ := Iface.withSamp
        (CryptoGames.PRG.Costed.prgIface
          (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
            (CryptoGames.SM.Construction.Header Pt ×
              CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart) Unit
            (CryptoGames.CBC.Plain ℓ) CryptoVerification.LibsignalSession.LCt))
        (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct) idl 1)
      let cP := CryptoGames.FSAEAD.Thm5.Costed.hybHandlePreC (I₀ := I₀) ae G 1 1 maxForwardJumps
        (fsQ q) (m / 2) 0 (CryptoGames.FSAEAD.Thm5.isLookaheadHop m)
        (fun ia => Comp.sample (I := prgIface) (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ _) ia) none none
      let cR := CryptoGames.FSAEAD.Thm5.Costed.hybResumeC (I₀ := I₀) ae G 1 1 maxForwardJumps
        (fsQ q) (CryptoGames.FSAEAD.Thm5.isLookaheadHop m)
      (compOpW hybOpQ cP + compSQWeight sWPrg (fun _ => 1) cP) +
        (compOpW hybOpQ cR + compSQWeight sWPrg (fun _ => 1) cR) ≤ 68 := by
    intro ae G idl I₀ cP cR
    rw [TightAdviceAstBridge.compOpW_eq_ast hybOpQ cP,
      TightAdviceAstBridge.compOpW_eq_ast hybOpQ cR,
      TightAdviceAstBridge.compSQWeight_eq_ast _ _ cP,
      TightAdviceAstBridge.compSQWeight_eq_ast _ _ cR,
      TightAdviceAstBridge.astCompM_addSpec, TightAdviceAstBridge.astCompM_addSpec]
    dsimp only [cP, cR, ae, G, idl, I₀]
    auto_ast
  constructor
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsCoin2CodeR.compile, dynFsPrgRedZero]
    let E0 := fsEMF ℓ Pt C encT w (Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse.atomicSignalMsgParseTbl ℓ Pt w)
    let EC0 := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
      (fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
    let RL := fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0)
        (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
          (dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m)))
    have hrc := hRC E0 EC0 RL
    have hSites := compileRed2B_sites_gen 35 w (extNoQHM_fsEMF ℓ Pt C encT w
        (noQHM_atomicSignalMsgParseTbl ℓ Pt w))
      (sampNoQHM_fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC_qhLe ℓ Pt C encT w hw0 n) RL _
      hrc.1 hrc.2.1 hrc.2.2.1 hrc.2.2.2.1 hrc.2.2.2.2.1 hrc.2.2.2.2.2
    have hQsum :
        compQueries RL.init + compQueries RL.handlePre + compQueries RL.resume +
          compQueries RL.handlePost + compQueries RL.chDone + compQueries RL.finish ≤ 68 := by
      dsimp only [RL, fsLiftCoin2R, liftRestRed2, liftRed2,
        Computational.Proofs.ReductionDsl.OpQuery.inlRed2, reSampR2]
      rw [compQueries_fsLift_raw, compQueries_fsLift_raw, compQueries_fsLift_raw,
        compQueries_fsLift_raw, compQueries_fsLift_raw, compQueries_fsLift_raw]
      dsimp only [elimDynRed2, compOpW, exprOpW, compSQWeight, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
        Expr.v4]
      simp only [compOpW_renameM, compSQWeight_renameM, compOpW_fs_elimDyn,
        compSQWeight_elimDynComp_eq, Nat.add_zero, Nat.zero_add]
      by_cases hm' : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
      · have hEq : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m =
            fsPrgRedZeroAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m := by
          unfold dynFsPrgRedZeroExt guardTwoStageRed; simp only [hℓ, hm', and_self, ↓reduceIte]
        rw [hEq]
        dsimp only [fsPrgRedZeroAtomicExt, compilePureTwoStageRed,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
        have h1 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).init
        have h2 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).handlePre
        have h3 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).resume
        have h4 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).handlePost
        have h5 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).chDone
        have h6 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).finish
        dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
          CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC,
          CryptoGames.FSAEAD.Thm5.Costed.hybFinishC, CryptoGames.FSAEAD.Thm5.Costed.initHSE,
          CryptoGames.FSAEAD.Thm5.Costed.mkHS, CryptoGames.FSAEAD.Thm5.Costed.orE,
          CryptoGames.FSAEAD.Thm5.Costed.beqBoolE, CryptoGames.FSAEAD.Thm5.Costed.hsB,
          CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.hsLf,
          Expr.v0, Expr.v1, sWPrg] at h1 h4 h5 h6
        simp only [compOpW, exprOpW, compSQWeight, Nat.add_zero] at h1 h4 h5 h6
        have h23 := (Nat.add_le_add h2 h3).trans hPR
        have hComb : ∀ {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℕ},
            a1 + b1 ≤ 0 → (a2 + b2) + (a3 + b3) ≤ 68 → a4 + b4 ≤ 0 → a5 + b5 ≤ 0 → a6 + b6 ≤ 0 →
            a1 + b1 + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) + (a6 + b6) ≤ 68 := by
          intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
        exact hComb h1 h23 h4 h5 h6
      · have hEq : dynFsPrgRedZeroExt (Pt := Pt) ℓ C encT (fsQ q) m =
            dummyTwoStageRed (O := dynExtOps (atomicFsOps ℓ Pt C encT)) (I := coinOnlyBaseIface ℓ Pt)
              (C := fsaeadRatchetCodec ℓ Pt) .unit (.inl .none) .unit (.bool false) := by
          unfold dynFsPrgRedZeroExt guardTwoStageRed; simp only [hm', and_false, ↓reduceIte]
        rw [hEq]
        dsimp only [dummyTwoStageRed, Expr.wkClosed]
        simp only [compOpW, compSQWeight, exprOpW_renameM, exprOpW]
        omega
    exact ⟨hSites.1.trans hQsum, hSites.2.1.trans (Nat.add_le_add_right (hSites.1.trans hQsum) 6)⟩
  · dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsCoin2CodeR.compile, dynFsPrgRedAuth]
    let E0 := fsEMF ℓ Pt C encT w (Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse.atomicSignalMsgParseTbl ℓ Pt w)
    let EC0 := asmExtCodeC (O := atomicFsOps ℓ Pt C encT)
      (fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
    let RL := fsLiftCoin2R ℓ Pt C encT w hw0
      (reSampR2 (fsSampFn ℓ Pt w hw0)
        (elimDynRed2 (pureOpLiftFs ℓ Pt C encT)
          (dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m)))
    have hrc := hRC E0 EC0 RL
    have hSites := compileRed2B_sites_gen 35 w (extNoQHM_fsEMF ℓ Pt C encT w
        (noQHM_atomicSignalMsgParseTbl ℓ Pt w))
      (sampNoQHM_fsCoinSampCode ℓ Pt C encT w hw0)
      (fsCoinQC_qhLe ℓ Pt C encT w hw0 n) RL _
      hrc.1 hrc.2.1 hrc.2.2.1 hrc.2.2.2.1 hrc.2.2.2.2.1 hrc.2.2.2.2.2
    have hQsum :
        compQueries RL.init + compQueries RL.handlePre + compQueries RL.resume +
          compQueries RL.handlePost + compQueries RL.chDone + compQueries RL.finish ≤ 68 := by
      dsimp only [RL, fsLiftCoin2R, liftRestRed2, liftRed2,
        Computational.Proofs.ReductionDsl.OpQuery.inlRed2, reSampR2]
      rw [compQueries_fsLift_raw, compQueries_fsLift_raw, compQueries_fsLift_raw,
        compQueries_fsLift_raw, compQueries_fsLift_raw, compQueries_fsLift_raw]
      dsimp only [elimDynRed2, compOpW, exprOpW, compSQWeight, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
        Expr.v4]
      simp only [compOpW_renameM, compSQWeight_renameM, compOpW_fs_elimDyn,
        compSQWeight_elimDynComp_eq, Nat.add_zero, Nat.zero_add]
      by_cases hm' : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
      · have hEq : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m =
            fsPrgRedAuthAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m := by
          unfold dynFsPrgRedAuthExt guardTwoStageRed; simp only [hℓ, hm', and_self, ↓reduceIte]
        rw [hEq]
        dsimp only [fsPrgRedAuthAtomicExt, compilePureTwoStageRed,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre,
          Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume]
        have h1 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).init
        have h2 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).handlePre
        have h3 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).resume
        have h4 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).handlePost
        have h5 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).chDone
        have h6 := hBundle (CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg _ _ 1 1 _ 1 (fsQ q)
          maxForwardJumps m).finish
        dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgRedAuthProg,
          CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC,
          CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, CryptoGames.FSAEAD.Thm5.Costed.initHSE,
          CryptoGames.FSAEAD.Thm5.Costed.mkHS, Expr.v0, Expr.v1, sWPrg] at h1 h4 h5 h6
        simp only [compOpW, exprOpW, compSQWeight, Nat.add_zero] at h1 h4 h5 h6
        have h23 := (Nat.add_le_add h2 h3).trans hPR
        have hComb : ∀ {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : ℕ},
            a1 + b1 ≤ 0 → (a2 + b2) + (a3 + b3) ≤ 68 → a4 + b4 ≤ 0 → a5 + b5 ≤ 0 → a6 + b6 ≤ 0 →
            a1 + b1 + (a2 + b2) + (a3 + b3) + (a4 + b4) + (a5 + b5) + (a6 + b6) ≤ 68 := by
          intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; omega
        exact hComb h1 h23 h4 h5 h6
      · have hEq : dynFsPrgRedAuthExt (Pt := Pt) ℓ C encT (fsQ q) m =
            dummyTwoStageRed (O := dynExtOps (atomicFsOps ℓ Pt C encT)) (I := coinOnlyBaseIface ℓ Pt)
              (C := fsaeadRatchetCodec ℓ Pt) .unit (.inl .none) .unit (.bool false) := by
          unfold dynFsPrgRedAuthExt guardTwoStageRed; simp only [hm', and_false, ↓reduceIte]
        rw [hEq]
        dsimp only [dummyTwoStageRed, Expr.wkClosed]
        simp only [compOpW, compSQWeight, exprOpW_renameM, exprOpW]
        omega
    exact ⟨hSites.1.trans hQsum, hSites.2.1.trans (Nat.add_le_add_right (hSites.1.trans hQsum) 6)⟩

end FsQuerySites

/-! ## §2. Exported `2 ^ 33` (`1 GiB`) Caps for All 9 FS Base Reductions -/

section ExportedFS

private theorem fs1_reloc33_of_nativeRC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : _root_.ReductionDsl.GameCodec S G}
    {rIn aIn aOut out : Ty S} {b l L_min : ℕ}
    (B w : ℕ) {E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O}
    (hE : Computational.Proofs.WordRAM.Session.TightAdviceSitesCore.ExtNoQHM E)
    {sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode I}
    (hsc : Computational.Proofs.WordRAM.Session.TightAdviceSitesCore.SampNoQHM sc)
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode I}
    (hqc : Computational.Proofs.WordRAM.Session.TightAdviceSitesCore.QueryCodeQHLe L_min qc)
    (R : _root_.ReductionDsl.CostedReduction O I G Cd rIn aIn aOut out)
    {cc : Computational.Proofs.WordRAM.Compile.CompileCodec.CodecCode S}
    (hcc : Computational.Proofs.WordRAM.Session.TightAdviceSitesCore.CodecCodeNoQHM cc)
    (FB HB dst xI xS xF : ℕ)
    (hSt : Red1StaticCap b l
      (compileRedB B w E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)))
    (hLpos : 0 < L_min) (hbCap : b ≤ sessRelocBudget_tight33.tierXS_B)
    (hFit : b + 443 * l + 4929 * (l / L_min) + 1409 * (l / L_min + 3) + 243518 ≤
      sessRelocBudget_tight33.tierXS_I) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (compileRedB B w E (asmExtCodeC sc qc concreteCompMapCfmCode) R
        (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)) := by
  have hSites := compileRedB_sites_gen B w hE hsc hqc R
    (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc FB HB dst xI xS xF)
    (noQHM_initPCN hcc _ _ _ _ _ _ _ _)
    (noQHM_handlePCN hcc _ _ _ _ _ _ _)
    (noQHM_finishPCN hcc _ _ _ _ _ _ _)
  exact red1RelocCap_relocTight_of_static_and_lenRatio hSt hLpos hSites.2.2 hSites.2.1 hbCap hFit

/-- **FS 1/9 (`pubRed`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I` (`≤ 168.55M ≤ 170M`,
length-ratio `L_min = 141`, zero AST walk). -/
theorem fs_pubRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).pubRed := by
  have hSt := (dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).1
  dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile] at hSt ⊢
  exact fs1_reloc33_of_nativeRC 35 w
    (extNoQHM_fsEMF ℓ Pt C encT w (noQHM_atomicSignalMsgParseTbl ℓ Pt w))
    (sampNoQHM_fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw0 rfl)
    (fsaeadPubQC_qhLe ℓ Pt C encT w hw0 n q) _ (codecCodeNoQHM_dynFsPubCC ℓ Pt w hw0 n q)
    _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)

/-- **FS 2/9 (`prgRedZero m`):** `Red2CoinCap tierS_B coin2_S_I` (`≤ 3,180M ≤ 3,200M`). -/
theorem fs_prgRedZero_coin33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2CoinCap sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.coin2_S_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedZero m) := by
  have hSt := (dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.1 m hm
  have h1 := hSt.1
  have h2 := hSt.2
  dsimp only [SessChainBudget.tight36] at h1 h2
  dsimp only [Red2CoinCap, sessRelocBudget_tight33, SessRelocBudget.mkTight33]
  exact ⟨by omega, by omega⟩

/-- **FS 2/9 bonus (`prgRedZero m`):** `Red2RelocCap relocTightPolicy tierS_B tierS_I`
(`qSites ≤ 68`, `hSites ≤ 74`, `relocBits ≤ 313.59M ≤ 320M`). -/
theorem fs_prgRedZero_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2RelocCap relocTightPolicy sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.tierS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedZero m) := by
  have hSt := (dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.1 m hm
  have hS := (fsPrg_sites_le C encT w hw0 n q m hℓ).1
  exact red2RelocCap_relocTight_of_static_and_sites hSt hS.1 hS.2 (by decide) (by decide)

/-- **FS 3/9 (`multiRed la`):** `Red2RelocCap relocTightPolicy tierS_B tierS_I`
(`qSites ≤ 68`, `hSites ≤ 74`, `relocBits ≤ 313.59M ≤ 320M`). -/
theorem fs_multiRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (la : Bool) :
    Red2RelocCap relocTightPolicy sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.tierS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).multiRed la) := by
  have hSt := (dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.2.1 la
  have hS := (fsMulti_sites_le C encT w hw0 n q hℓ la).1
  exact red2RelocCap_relocTight_of_static_and_sites hSt hS.1 hS.2 (by decide) (by decide)

/-- **FS 4/9 (`slotSaltRed m`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I`
(`≤ 167.45M ≤ 170M`, length-ratio `L_min = 171`, zero AST walk). -/
theorem fs_slotSaltRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).slotSaltRed m) := by
  have hSt := (dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.2.2.1 m hm
  dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile] at hSt ⊢
  exact fs1_reloc33_of_nativeRC 35 w
    (extNoQHM_fsEMF ℓ Pt C encT w (noQHM_atomicSignalMsgParseTbl ℓ Pt w))
    (sampNoQHM_fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0 rfl)
    (slotOtccaQC_qhLe ℓ Pt C encT w hw0 n) _ (codecCodeNoQHM_dynFsSlotCC ℓ Pt w hw0 n q)
    _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)

/-- **FS 5/9 (`lSaltRed`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I`
(`≤ 168.26M ≤ 170M`, length-ratio `L_min = 148`, zero AST walk). -/
theorem fs_lSaltRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).lSaltRed := by
  have hSt := (dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.2.2.2.1
  dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile] at hSt ⊢
  exact fs1_reloc33_of_nativeRC 35 w
    (extNoQHM_fsEMF ℓ Pt C encT w (noQHM_atomicSignalMsgParseTbl ℓ Pt w))
    (sampNoQHM_fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0 rfl)
    (saltPrfQC_qhLe ℓ Pt C encT w hw0 n) _ (codecCodeNoQHM_dynFsSlotCC ℓ Pt w hw0 n q)
    _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)

/-- **FS 6/9 (`slotWireRed m`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I`
(`≤ 167.45M ≤ 170M`, length-ratio `L_min = 171`, zero AST walk). -/
theorem fs_slotWireRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).slotWireRed m) := by
  have hSt := (dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.2.2.2.2.1 m hm
  dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile] at hSt ⊢
  exact fs1_reloc33_of_nativeRC 35 w
    (extNoQHM_fsEMF ℓ Pt C encT w (noQHM_atomicSignalMsgParseTbl ℓ Pt w))
    (sampNoQHM_fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0 rfl)
    (slotOtccaQC_qhLe ℓ Pt C encT w hw0 n) _ (codecCodeNoQHM_dynFsSlotCC ℓ Pt w hw0 n q)
    _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)

/-- **FS 7/9 (`lWireRed`):** `Red1RelocCap relocTightPolicy tierXS_B tierXS_I`
(`≤ 166.98M ≤ 170M`, length-ratio `L_min = 188`, zero AST walk). -/
theorem fs_lWireRed_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    Red1RelocCap relocTightPolicy sessRelocBudget_tight33.tierXS_B sessRelocBudget_tight33.tierXS_I
      (dynFsCompiledReds ℓ Pt C encT w hw0 n q).lWireRed := by
  have hSt := (dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.2.2.2.2.2.1
  dsimp only [dynFsCompiledReds, dynFsCompileCodeInst, FsAdv1Code.compile] at hSt ⊢
  exact fs1_reloc33_of_nativeRC 35 w
    (extNoQHM_fsEMF0 ℓ Pt C encT w)
    (sampNoQHM_fsAdvSampCode ℓ Pt C encT (WireG ℓ) w hw0 rfl)
    (wireOtccaQC_qhLe ℓ Pt C encT w hw0 n) _ (codecCodeNoQHM_dynFsSlotCC ℓ Pt w hw0 n q)
    _ _ _ _ _ _ hSt (by decide) (by decide) (by decide)

/-- **FS 8/9 (`prgRedAuth m`):** `Red2CoinCap tierS_B coin2_S_I` (`≤ 3,180M ≤ 3,200M`). -/
theorem fs_prgRedAuth_coin33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2CoinCap sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.coin2_S_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedAuth m) := by
  have hSt := (dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.2.2.2.2.2.2.1 m hm
  have h1 := hSt.1
  have h2 := hSt.2
  dsimp only [SessChainBudget.tight36] at h1 h2
  dsimp only [Red2CoinCap, sessRelocBudget_tight33, SessRelocBudget.mkTight33]
  exact ⟨by omega, by omega⟩

/-- **FS 8/9 bonus (`prgRedAuth m`):** `Red2RelocCap relocTightPolicy tierS_B tierS_I`
(`qSites ≤ 68`, `hSites ≤ 74`, `relocBits ≤ 313.59M ≤ 320M`). -/
theorem fs_prgRedAuth_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (m : ℕ) (hm : m < 2 * (fsQ q + maxForwardJumps + 2)) :
    Red2RelocCap relocTightPolicy sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.tierS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).prgRedAuth m) := by
  have hSt := (dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.2.2.2.2.2.2.1 m hm
  have hS := (fsPrg_sites_le C encT w hw0 n q m hℓ).2
  exact red2RelocCap_relocTight_of_static_and_sites hSt hS.1 hS.2 (by decide) (by decide)

/-- **FS 9/9 (`multiRedAuth la`):** `Red2RelocCap relocTightPolicy tierS_B tierS_I`
(`qSites ≤ 68`, `hSites ≤ 74`, `relocBits ≤ 313.59M ≤ 320M`). -/
theorem fs_multiRedAuth_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (la : Bool) :
    Red2RelocCap relocTightPolicy sessRelocBudget_tight33.tierS_B sessRelocBudget_tight33.tierS_I
      ((dynFsCompiledReds ℓ Pt C encT w hw0 n q).multiRedAuth la) := by
  have hSt := (dynFsCompiledReds_tight36 C encT w hw0 n qep q hWin hℓ hW hPt).2.2.2.2.2.2.2.2 la
  have hS := (fsMulti_sites_le C encT w hw0 n q hℓ la).2
  exact red2RelocCap_relocTight_of_static_and_sites hSt hS.1 hS.2 (by decide) (by decide)

/-- **Combined 9 / 9 FS bundle at `sessRelocBudget_tight33`** matching all 9 FS fields of
`SessRedsRelocCapsAt relocTightPolicy sessRelocBudget_tight33`. -/
theorem dynFsCompiledReds_reloc33 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512) :
    let F := dynFsCompiledReds ℓ Pt C encT w hw0 n q
    let B := sessRelocBudget_tight33
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I F.pubRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red2CoinCap B.tierS_B B.coin2_S_I (F.prgRedZero m)) ∧
    (∀ la : Bool, Red2RelocCap relocTightPolicy B.tierS_B B.tierS_I (F.multiRed la)) ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I (F.slotSaltRed m)) ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I F.lSaltRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I (F.slotWireRed m)) ∧
    Red1RelocCap relocTightPolicy B.tierXS_B B.tierXS_I F.lWireRed ∧
    (∀ m < 2 * (fsQ q + maxForwardJumps + 2), Red2CoinCap B.tierS_B B.coin2_S_I (F.prgRedAuth m)) ∧
    (∀ la : Bool, Red2RelocCap relocTightPolicy B.tierS_B B.tierS_I (F.multiRedAuth la)) :=
  ⟨fs_pubRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt,
   fun m hm => fs_prgRedZero_coin33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fun la => fs_multiRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt la,
   fun m hm => fs_slotSaltRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fs_lSaltRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt,
   fun m hm => fs_slotWireRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fs_lWireRed_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt,
   fun m hm => fs_prgRedAuth_coin33 C encT w hw0 n qep q hWin hℓ hW hPt m hm,
   fun la => fs_multiRedAuth_reloc33 C encT w hw0 n qep q hWin hℓ hW hPt la⟩

end ExportedFS

end Computational.Proofs.WordRAM.Session.TightAdviceSitesBaseFS
