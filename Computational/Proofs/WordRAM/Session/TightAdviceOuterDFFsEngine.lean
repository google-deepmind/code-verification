/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2  -- proof-setup: allow-public-import redFSAuthDFShiftedPaperMultiGenProg appears in exported theorems
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import redFSAuthDFPaperMultiProg / redFSAuthDFPaperMultiBucketModeProgGen appear in exported theorems
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs  -- proof-setup: allow-public-import ckaCoinBranchDFRed appears in exported theorem
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import defaultIdOf appears in exported theorem signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter  -- proof-setup: allow-public-import MultiFsSrcBoundsSharp appears in exported theorem signatures
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Session.TightAdviceCore
import Computational.Proofs.WordRAM.Session.TightAdviceFig8Core
import Computational.Proofs.WordRAM.Session.TightAdviceMacro
import Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsBucketF
import Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsBucketT
import Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsPaper
import Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsShifted

/-!
# Sharp `MultiFsSrcBoundsSharp` Bounds for Stage-2 Multi-FS `OuterDF` Reductions (`B_fs` & `B_fs_u`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Re-exports all 6 sharp `MultiFsSrcBoundsSharp` theorems discharged by `Auto.AstMetric` +
`Auto.AstTactic.auto_ast` across the four parallel shard modules, superseding
`TightAdviceOuterDFFsCore`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Ops Iface Expr Comp CostedReduction)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (exprOpW compOpW)
open Computational.Proofs.WordRAM.Session.TightAdviceCore (tightExprLen compOpW_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (exprVarCount compVarCount
  compQWeight compSQWeight compVarCount_renameM compQWeight_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceFig8Core (exprQFree qfExprLen qfCompLen
  compSmallCtrlNodes compLoopCtrlNodes qfCompLen_renameM compSmallCtrlNodes_renameM
  compLoopCtrlNodes_renameM)
open Computational.Proofs.WordRAM.Session.TightAdviceOuterDFRouter (MultiFsSrcBoundsSharp)

namespace Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsEngine

private theorem compSQWeight_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (sW : I.smp.Samp → ℕ) (qW : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} (r : ∀ ⦃t⦄, ReductionDsl.Var Γ t → ReductionDsl.Var Δ t)
      {t : Ty S} (c : Comp O I Γ t),
      compSQWeight sW qW (c.renameM r) = compSQWeight sW qW c
  | _, _, _, _, .ret _ => rfl
  | _, _, _, _, .sample _ _ => rfl
  | _, _, _, _, .query _ _ => rfl
  | _, _, r, _, .bind c k => by
      dsimp only [Comp.renameM, compSQWeight]
      rw [compSQWeight_renameM sW qW r c, compSQWeight_renameM sW qW _ k]
  | _, _, r, _, .ite _ c d => by
      dsimp only [Comp.renameM, compSQWeight]
      rw [compSQWeight_renameM sW qW r c, compSQWeight_renameM sW qW r d]
  | _, _, r, _, .caseOpt _ n s => by
      dsimp only [Comp.renameM, compSQWeight]
      rw [compSQWeight_renameM sW qW r n, compSQWeight_renameM sW qW _ s]
  | _, _, r, _, .caseSum _ l r' => by
      dsimp only [Comp.renameM, compSQWeight]
      rw [compSQWeight_renameM sW qW _ l, compSQWeight_renameM sW qW _ r']
  | _, _, _, _, .iter _ _ b | _, _, _, _, .findM _ _ b | _, _, _, _, .anyM _ _ b
  | _, _, _, _, .mapM _ _ b | _, _, _, _, .consumeFirstM _ _ b _ | _, _, _, _, .foldM _ _ _ b =>
      compSQWeight_renameM sW qW _ b

section ExportedSharpBounds

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {lam : Pt}

/-- **`MultiFsSrcBoundsSharp` for `redFSAuthDFPaperMultiProg` (`B_fs` unshifted branch).** -/
theorem redFSAuthDFPaperMultiProg_multiFsSharp (L B Δcka qep maxSkip : ℕ) (la : Bool)
    (tL : Option ℕ) (t : ℕ) :
    MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B
      650000 325000 1215000 4680000 8400 660 50 1
      (CryptoGames.SM.Construction.redFSAuthDFPaperMultiProg L B Δcka qep maxSkip la tL t) :=
  TightAdviceOuterDFFsPaper.redFSAuthDFPaperMultiProg_multiFsSharp L B Δcka qep maxSkip la tL t

/-- **`MultiFsSrcBoundsSharp` for `redFSAuthDFShiftedPaperMultiGenProg` (`B_fs` shifted `B1`/`B2`).** -/
theorem redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp (L B Δcka qep maxSkip l tStar : ℕ)
    (authH la : Bool) :
    MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B
      665000 325000 1215000 4680000 8700 660 50 1
      (Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg
        L B Δcka qep maxSkip l tStar authH la) :=
  TightAdviceOuterDFFsShifted.redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp
    L B Δcka qep maxSkip l tStar authH la

/-- **`MultiFsSrcBoundsSharp` for `redFSAuthDFPaperMultiBucketModeProgGen` at `gMain = true`.** -/
theorem redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) :
    MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B
      429000 253800 1012000 3720000 5680 500 33 1
      (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen L B Δcka Δbucket qep
        maxSkip true la tL par) :=
  TightAdviceOuterDFFsBucketT.redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp
    L B Δcka Δbucket qep maxSkip la tL par

/-- **`MultiFsSrcBoundsSharp` for `redFSAuthDFPaperMultiBucketModeProgGen` at `gMain = false`.** -/
theorem redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) :
    MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B
      509000 253800 1012000 3720000 6230 540 36 1
      (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen L B Δcka Δbucket qep
        maxSkip false la tL par) :=
  TightAdviceOuterDFFsBucketF.redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp
    L B Δcka Δbucket qep maxSkip la tL par

/-- **Generic `MultiFsSrcBoundsSharp` combinator for `ckaCoinBranchDFRed`.** -/
theorem ckaCoinBranchDFRed_multiFsSharp [Zero Pt] (B0 : ℕ)
    {L₁ W₁ QL₁ QW₁ V₁ SC₁ SQ₁ LC₁ L₂ W₂ QL₂ QW₂ V₂ SC₂ SQ₂ LC₂ : ℕ}
    (Rtrue Rfalse : CostedReduction
      (Computational.Proofs.SessionCostedFig8.Bundles.fig8CkaOpsShallow
        ℓ Pt C Dh encPt encT Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf lam B0)
      (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.specDF (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
        (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
      (CryptoGames.PRFPRNG.prngSMCodecDF (BitVec 256)
        (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
        (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (h1 : MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) B0 L₁ W₁ QL₁ QW₁ V₁ SC₁ SQ₁ LC₁ Rtrue)
    (h2 : MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
      (encT := encT) (lam := lam) B0 L₂ W₂ QL₂ QW₂ V₂ SC₂ SQ₂ LC₂ Rfalse) :
    MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B0
      (L₁ + L₂ + 900) (W₁ + W₂) (QL₁ + QL₂) (QW₁ + QW₂)
      (V₁ + V₂ + 20) (SC₁ + SC₂ + 20) (SQ₁ + SQ₂ + 2) (LC₁ + LC₂)
      (Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed
        ℓ Pt C Dh encPt encT Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf
        lam B0 Rtrue Rfalse) := by
  dsimp only [Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed,
    Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.coinBranchRed]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hL1 := h1.qfLen; have hL2 := h2.qfLen
    simp only [qfCompLen, qfCompLen_renameM, qfExprLen, exprQFree, tightExprLen,
      Bool.and_true, ↓reduceIte, Nat.reduceAdd]
    omega
  · have hW1 := h1.opW; have hW2 := h2.opW
    simp only [compOpW, compOpW_renameM, exprOpW]; omega
  · have hQ1 := h1.qLen; have hQ2 := h2.qLen
    simp only [compQWeight, compQWeight_renameM]; omega
  · have hQW1 := h1.qOpW; have hQW2 := h2.qOpW
    simp only [compQWeight, compQWeight_renameM]; omega
  · have hV1 := h1.varC; have hV2 := h2.varC
    simp only [compVarCount, compVarCount_renameM, compOpW, compOpW_renameM,
      compQWeight, compQWeight_renameM, exprVarCount, exprOpW, Nat.reduceAdd]
    omega
  · have hSC1 := h1.smallCtrl; have hSC2 := h2.smallCtrl
    simp only [compSmallCtrlNodes, compSmallCtrlNodes_renameM]; omega
  · have hSQ1 := h1.sqCount; have hSQ2 := h2.sqCount
    simp only [compSQWeight, compSQWeight_renameM]; omega
  · have hLC1 := h1.loopCtrl; have hLC2 := h2.loopCtrl
    simp only [compLoopCtrlNodes, compLoopCtrlNodes_renameM]; omega

/-- **Concrete `MultiFsSrcBoundsSharp` for the coin-branched `B_fs_u` shallow program.** -/
theorem redFSAuthDFPaperMultiBucketCoin_multiFsSharp [Zero Pt] (L B Δcka Δbucket qep maxSkip : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool) :
    MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B
      938900 507600 2024000 7440000 11930 1060 71 2
      (Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed
        ℓ Pt C Dh encPt encT Computational.Proofs.WordRAM.Session.DynIdBase.defaultIdOf
        lam B
        (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep
          maxSkip true la tL par)
        (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep
          maxSkip false la tL par)) :=
  ckaCoinBranchDFRed_multiFsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) B _ _
    (redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp L B Δcka Δbucket qep maxSkip la tL par)
    (redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp L B Δcka Δbucket qep maxSkip la tL par)

end ExportedSharpBounds

end Computational.Proofs.WordRAM.Session.TightAdviceOuterDFFsEngine
