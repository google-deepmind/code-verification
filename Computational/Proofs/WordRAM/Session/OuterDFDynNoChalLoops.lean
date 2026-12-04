/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import CkaG, Fig8DFG, FsG, and PrngG appear in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import SampFn, reSampI, and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynChallSimDF, dynBCka, dynBPrng, dynBCkaU, and dynBPrngU appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynBFs and dynBFsU appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, and sessBaseIface appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops  -- proof-setup: allow-public-import LoopQueriesIn and RedLoopQueriesIn appear in public signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.DeliverForge
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusSim
import Computational.Proofs.ReductionDsl.SM.DeliverForgeShifted
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.SM.RedCKA
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Session.DynIdBase

/-!
# Challenger-Freeness Inside Loops for `#22` `s4` Dynamic `Fig8DFG` Reductions (`Session/OuterDFDynNoChalLoops`)

**Not trusted.** Proves `LoopQueriesIn` / `RedLoopQueriesIn` challenger-freeness
(`fun g => ¬ (g matches .inr (.inr _))`) across all three phases (`init`, `handle`, `finish`) of the
lifted and resampled reductions `R_re` for all 7 `Fig8DFG`-domain `s4` reductions (`#53–#59`):

* `#53` `dynChallSimDF` (`dynChallSimDF_re_loopQueriesIn`)
* `#54` `dynBCka` (`dynBCka_re_loopQueriesIn`)
* `#55` `dynBPrng` (`dynBPrng_re_loopQueriesIn`)
* `#56` `dynBFs` (`dynBFs_re_loopQueriesIn`)
* `#57` `dynBCkaU` (`dynBCkaU_re_loopQueriesIn`)
* `#58` `dynBPrngU` (`dynBPrngU_re_loopQueriesIn`)
* `#59` `dynBFsU` (`dynBFsU_re_loopQueriesIn`)

LEAVES: none (infrastructure for `#22` `s4` `BankedSessionSpecsS4`; `std3` axioms only).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp CKASort DHFun ckaOps ckaSig)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (SMSort challSimDF'PaperProg simChallC'DFPaper simCorrCDFPaper simDeliverCDF
  simDeliverForgeCDF simHandleC'DFPaper simInitCDF simInjectCDF simTransmitC'DFPaper)
open CryptoGames.SM.Construction (Mode bucketModeHandleDFPaperC ckaCommitC ckaFsRecvC ckaFsSendC
  ckaRevealC ckaShiftedCommitC ckaShiftedFsRecvC ckaShiftedFsSendC ckaShiftedRevealC
  ckaShiftedStartRecvC ckaShiftedStartSendC ckaStartRecvC ckaStartSendC fsMultiCommitC
  fsMultiDFBucketCommitC fsMultiDFBucketForgedHdrRevealC fsMultiDFBucketFsSendC
  fsMultiDFBucketModeRevealC fsMultiDFBucketPaperFsRecvC fsMultiDFBucketPaperMainStartRecvC
  fsMultiDFBucketPaperModeStartRecvC fsMultiDFBucketPaperStartRecvC fsMultiDFBucketPaperStartSendC
  fsMultiDFBucketRevealC fsMultiFsRecvC fsMultiFsSendC fsMultiRevealC fsMultiStartRecvC
  fsMultiStartSendC hooksCKABucketParPaperC hooksCKAC hooksCKAShiftedC hooksFSMultiC
  hooksFSMultiDFBucketPaperModeC hooksPRNGBucketSplitPaperC hooksPRNGC initCKAEStateC
  initCKAShiftedEStateC initFSMultiDFBucketPaperEStateC initFSMultiEStateC
  initPRNGBucketHybridEStateC initPRNGEStateC lookupMultiDFBucketFC lookupMultiFC
  lookupPRNGBucketFC prngBucketCommitC prngBucketFsRecvC prngBucketFsSendC prngBucketRevealC
  prngBucketRevealForgedHdrC prngBucketRevealSplitC prngBucketStartRecvC prngBucketStartRecvMainC
  prngBucketStartRecvSplitC prngBucketStartSendC prngCommitC prngFsRecvC prngFsSendC
  prngProcessCorrC prngRevealC prngStartRecvC prngStartSendC rangeListC
  redCKAAuthDFPaperBucketProg redCKAAuthDFPaperBucketProgGen redCKAAuthDFPaperProg
  redCKAAuthDFShiftedDir2PaperProg redCKAAuthDFShiftedPaperGenProg redCKAAuthDFShiftedPaperProg
  redFSAuthDFPaperMultiBucketModeProg redFSAuthDFPaperMultiBucketModeProgGen redFSAuthDFPaperMultiProg
  redPRNGAuthDFPaperBucketSplitProg redPRNGAuthDFPaperBucketSplitProgGen redPRNGAuthDFPaperProg
  redPRNGAuthDFShiftedDir2PaperProg redPRNGAuthDFShiftedPaperGenProg redPRNGAuthDFShiftedPaperProg
  rootFSMultiC rootFSMultiDFBucketPaperC rootPRNGBucketHybridC rootPRNGC)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy challEC commitEC corrECPaper corrECShiftedPaper
  deliverEC deliverForgeEC deliverForgeECB1 deliverForgeECGen implECDFPaper implECDFShiftedPaperGen
  implECPaper implECShiftedPaperGen injectEC injectECB1 injectECGen transmitEC vRecvC vRecvStep1C
  vSendC vSendStep1C)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (Comp CostedReduction Expr GameCodec IdKey Iface Ops Sig Ty Var atomicFig8Ops
  atomicSig ckaTargetIface fig8SmCodecDF fig8SmIfaceDF fsaeadHeaderIface prngTargetIface)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedDir2PaperMultiProg redFSAuthDFShiftedPaperMultiGenProg
  redFSAuthDFShiftedPaperMultiProg)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux guardRed mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaPureAuxBundle ckaSampMacro
  compileCkaDFAtomic compilePrngDFAtomic compileSmDFAtomic fig8CkaOpsShallow prngPureAuxBundle
  prngSampMacro smDFPureAuxBundle smDFSampMacro)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (redCKAAuthDFCasePaperAtomicProg
  redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyPrngDFShallowProg
  dummyPrngStage2AtomicProg redCKAAuthDFPaperBucketAtomicProg
  redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed coinBranchRed)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampDFRed
  clampSessionCostedReductionFamily clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdKey defaultIdOf dynExtOps
  dynInTy elimDynComp elimDynRed liftStaticC)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynBCka dynBCkaU dynBPrng dynBPrngU
  dynChallSimDF dynFig8SingleRed dynPureAuxBind dynPureAuxInit)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (bFsURawExt compilePureAuxRedLift
  dummyFsStage2AtomicProgExt dynBFs dynBFsExt dynBFsU dynBFsUExt
  redFSAuthDFCasePaperMultiAtomicProgExt)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed sessBaseIface)
open Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops (LoopQueriesIn RedLoopQueriesIn
  loopQueriesIn_reSampR_liftSessBaseRed_fsHdr loopQueriesIn_reSampR_liftSessBaseRed_of_source
  redLoopQueriesIn_false_compileFsMultiDFAtomicExt)

namespace Computational.Proofs.WordRAM.Session.OuterDFDynNoChalLoops

/-! ## §1. Concrete Interface Transfer Wrappers (`fig8SmIfaceDF`, `ckaTargetIface`, `prngTargetIface`) -/

theorem loopQueriesIn_reSampR_liftSessBaseRed_fig8SmDF
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (f : SampFn (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8SmIfaceDF ℓ Pt) G Cd rIn aIn aOut out)
    (hR : RedLoopQueriesIn (fun _ => False) R) : RedLoopQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R))) :=
  RedLoopQueriesIn.mono (by rintro (_ | (_ | _)) h <;> exact h) _
    (loopQueriesIn_reSampR_liftSessBaseRed_of_source (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt) f R hR)

/-! ## §2. Structural, PureAux, CoinBranch, and Dynamic-Lift Preservation Helpers -/

private theorem queriesIn_renameM_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      QueriesIn U (c.renameM ξ) ↔ QueriesIn U c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => Iff.rfl
  | _, _, _, ξ, .bind c k =>
      and_congr (queriesIn_renameM_iff ξ c) (queriesIn_renameM_iff _ k)
  | _, _, _, ξ, .ite _ c d =>
      and_congr (queriesIn_renameM_iff ξ c) (queriesIn_renameM_iff ξ d)
  | _, _, _, ξ, .caseOpt _ n s =>
      and_congr (queriesIn_renameM_iff ξ n) (queriesIn_renameM_iff _ s)
  | _, _, _, _, .caseSum _ l r =>
      and_congr (queriesIn_renameM_iff _ l) (queriesIn_renameM_iff _ r)
  | _, _, _, _, .iter _ _ body | _, _, _, _, .findM _ _ body | _, _, _, _, .anyM _ _ body
  | _, _, _, _, .mapM _ _ body | _, _, _, _, .consumeFirstM _ _ body _
  | _, _, _, _, .foldM _ _ _ body =>
      queriesIn_renameM_iff _ body

private theorem loopQueriesIn_renameM_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      LoopQueriesIn U (c.renameM ξ) ↔ LoopQueriesIn U c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => Iff.rfl
  | _, _, _, ξ, .bind c k =>
      and_congr (loopQueriesIn_renameM_iff ξ c) (loopQueriesIn_renameM_iff _ k)
  | _, _, _, ξ, .ite _ c d =>
      and_congr (loopQueriesIn_renameM_iff ξ c) (loopQueriesIn_renameM_iff ξ d)
  | _, _, _, ξ, .caseOpt _ n s =>
      and_congr (loopQueriesIn_renameM_iff ξ n) (loopQueriesIn_renameM_iff _ s)
  | _, _, _, _, .caseSum _ l r =>
      and_congr (loopQueriesIn_renameM_iff _ l) (loopQueriesIn_renameM_iff _ r)
  | _, _, _, _, .iter _ _ body | _, _, _, _, .findM _ _ body | _, _, _, _, .anyM _ _ body
  | _, _, _, _, .mapM _ _ body | _, _, _, _, .consumeFirstM _ _ body _
  | _, _, _, _, .foldM _ _ _ body =>
      queriesIn_renameM_iff _ body


section AutoVars

variable {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec ι}

local notation "sSig" => atomicSig ℓ Pt

private theorem queriesIn_liftStaticC_iff {O : Ops (sSig)}
 {I : Iface (sSig) T} {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (c : Comp O I Γ t),
      QueriesIn U (liftStaticC c) ↔ QueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (queriesIn_liftStaticC_iff c) (queriesIn_liftStaticC_iff k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_liftStaticC_iff b

private theorem loopQueriesIn_liftStaticC_iff {O : Ops (sSig)}
 {I : Iface (sSig) T} {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (c : Comp O I Γ t),
      LoopQueriesIn U (liftStaticC c) ↔ LoopQueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (loopQueriesIn_liftStaticC_iff c) (loopQueriesIn_liftStaticC_iff k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_liftStaticC_iff b

private theorem queriesIn_elimDynComp_iff {O : Ops (sSig)}
 (L : PureOpLift ℓ Pt O) {I : Iface (sSig) T}
 {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (c : Comp (dynExtOps O) I Γ t),
      QueriesIn U (elimDynComp L c) ↔ QueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (queriesIn_elimDynComp_iff L c) (queriesIn_elimDynComp_iff L k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_elimDynComp_iff L b

private theorem loopQueriesIn_elimDynComp_iff {O : Ops (sSig)}
 (L : PureOpLift ℓ Pt O) {I : Iface (sSig) T}
 {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (c : Comp (dynExtOps O) I Γ t),
      LoopQueriesIn U (elimDynComp L c) ↔ LoopQueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (loopQueriesIn_elimDynComp_iff L c) (loopQueriesIn_elimDynComp_iff L k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      queriesIn_elimDynComp_iff L b

private theorem queriesIn_false_callMacroAux {S₁ S₂ : Sig} {O₂ : Ops S₂}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S₂ T₂}
    (fSort : S₁.Base → Ty S₂) (auxT : Ty S₂) (Γ : List (Ty S₁)) {u v : Ty S₁}
    (m : Comp O₂ I₂ [mapTy fSort u, auxT] (mapTy fSort v)) (hm : QueriesIn (fun _ => False) m) :
    QueriesIn (fun _ => False) (callMacroAux fSort auxT Γ m) :=
  (queriesIn_renameM_iff _ m).2 hm

private theorem loopQueriesIn_false_callMacroAux {S₁ S₂ : Sig} {O₂ : Ops S₂}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S₂ T₂}
    (fSort : S₁.Base → Ty S₂) (auxT : Ty S₂) (Γ : List (Ty S₁)) {u v : Ty S₁}
    (m : Comp O₂ I₂ [mapTy fSort u, auxT] (mapTy fSort v)) (hm : LoopQueriesIn (fun _ => False) m) :
    LoopQueriesIn (fun _ => False) (callMacroAux fSort auxT Γ m) :=
  (loopQueriesIn_renameM_iff _ m).2 hm

private theorem queriesIn_false_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
 {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
 (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
 (hSamp : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      QueriesIn (fun _ => False) c →
      QueriesIn (fun _ => False) (compilePureAuxComp M c)
  | _, _, .ret _, _ => trivial
  | _, _, .sample s _, _ =>
      ⟨trivial, queriesIn_false_callMacroAux M.fSort auxT _ (M.sampMacro s) (hSamp s)⟩
  | _, _, .query _ _, h => nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨queriesIn_false_compilePureAuxComp M hSamp c h.1, queriesIn_false_compilePureAuxComp M hSamp k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      queriesIn_false_compilePureAuxComp M hSamp b h

private theorem loopQueriesIn_false_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
 {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
 (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
 (hSamp : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s))
 (hQuery : ∀ g, LoopQueriesIn (fun _ => False) (M.queryMacro g)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      LoopQueriesIn (fun _ => False) c →
      LoopQueriesIn (fun _ => False) (compilePureAuxComp M c)
  | _, _, .ret _, _ => trivial
  | _, _, .sample s _, _ =>
      ⟨trivial, LoopQueriesIn.of_queriesIn (queriesIn_false_callMacroAux M.fSort auxT _ (M.sampMacro s) (hSamp s))⟩
  | _, _, .query g _, _ =>
      ⟨trivial, loopQueriesIn_false_callMacroAux M.fSort auxT _ (M.queryMacro g) (hQuery g)⟩
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨loopQueriesIn_false_compilePureAuxComp M hSamp hQuery c h.1,
        loopQueriesIn_false_compilePureAuxComp M hSamp hQuery k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
      queriesIn_false_compilePureAuxComp M hSamp b h

private theorem redLoopQueriesIn_false_compilePureAuxRed {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
 {κ : Type}
 {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {G : OracleSpec κ}
 {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
 {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂}
 (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
 (A : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
 (hSamp : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s))
 (hQuery : ∀ g, LoopQueriesIn (fun _ => False) (M.queryMacro g))
 (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
 (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (fun _ => False) (compilePureAuxRed M A R) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [compilePureAuxRed, LoopQueriesIn, Comp.wkTop2]
    exact ⟨trivial, trivial, trivial, (loopQueriesIn_renameM_iff _ _).2
        (loopQueriesIn_false_compilePureAuxComp M hSamp hQuery R.init hR.1),
      trivial⟩
  · dsimp only [compilePureAuxRed, LoopQueriesIn, Comp.wkTop3]
    exact ⟨trivial, trivial, trivial, (loopQueriesIn_renameM_iff _ _).2
        (loopQueriesIn_false_compilePureAuxComp M hSamp hQuery R.handle hR.2.1),
      trivial⟩
  · dsimp only [compilePureAuxRed, LoopQueriesIn, Comp.wkTop3]
    exact ⟨trivial, trivial, trivial, (loopQueriesIn_renameM_iff _ _).2
        (loopQueriesIn_false_compilePureAuxComp M hSamp hQuery R.finish hR.2.2),
      trivial⟩

end AutoVars


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {S : Sig} {O : Ops S}
  {ι : Type} {T : OracleSpec ι} {I : Iface S T}

local notation "sSig" => atomicSig ℓ Pt

private theorem redLoopQueriesIn_false_guardRed {κ : Type}
 {G : OracleSpec κ} {Cd : GameCodec S G}
 {rIn aIn aOut out : Ty S} (P : Prop) [Decidable P]
 (R : CostedReduction O I G Cd rIn aIn aOut out)
 (aDef : Expr O [] aIn) (rDef : Expr O [] Cd.R) (outDef : Expr O [] out)
 (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (fun _ => False) (guardRed P R aDef rDef outDef) := by
  dsimp only [guardRed]
  split_ifs
  · exact hR
  · exact ⟨trivial, trivial, trivial⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem loopQueriesIn_dynPureAuxInit
 {O₂ : Ops (sSig)} {ι₂ : Type} {T₂ : OracleSpec ι₂}
 {I₂ : Iface (sSig) T₂} {U : I₂.Tag → Prop}
 {t : Ty (sSig)} (c : Comp O₂ I₂ [.unit] t)
 (hc : LoopQueriesIn U c) :
    LoopQueriesIn U (dynPureAuxInit c) := by
  have hDef : LoopQueriesIn U (Comp.bind (.ret (.snd .v0)) (c.renameM (fun _ v => match v with | .zero => .zero)) :
        Comp O₂ I₂ [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] t) :=
    And.intro trivial ((loopQueriesIn_renameM_iff _ c).2 hc)
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret e₁ =>
      have hTail : LoopQueriesIn U tail := hc.2
      have hBind : LoopQueriesIn U (Comp.bind (.ret (.snd .v0))
            ((Comp.bind (.ret e₁) tail).renameM (fun _ v => match v with | .zero => .zero)) :
            Comp O₂ I₂ [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] t) := hDef
      dsimp only [dynPureAuxInit]
      unfold dynPureAuxBind
      split
      · exact And.intro trivial (And.intro trivial ((loopQueriesIn_renameM_iff _ _).2 hTail))
      · exact hBind
    | _ => exact hDef
  | _ => exact hDef

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem redLoopQueriesIn_dynFig8SingleRed
 {O₂ : Ops (sSig)} {ι₂ κ : Type} {T₂ : OracleSpec ι₂}
 {I₂ : Iface (sSig) T₂} {G : OracleSpec κ}
 {C₂ : GameCodec (sSig) G} {aIn₂ aOut₂ out₂ : Ty (sSig)}
 {U : I₂.Tag → Prop}
 (R₀ : CostedReduction O₂ I₂ G C₂ .unit aIn₂ aOut₂ out₂)
 (hR : RedLoopQueriesIn U R₀) :
    RedLoopQueriesIn U (dynFig8SingleRed R₀) :=
  ⟨loopQueriesIn_dynPureAuxInit R₀.init hR.1, hR.2.1, hR.2.2⟩

private theorem redLoopQueriesIn_false_compileSmDFAtomic
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
 (R) (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (fun _ => False) (compileSmDFAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  redLoopQueriesIn_false_guardRed _ _ _ _ _
    (redLoopQueriesIn_false_compilePureAuxRed (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) _
      (fun s => by cases s <;> simp [smDFPureAuxBundle, smDFSampMacro, QueriesIn])
      (fun g => by cases g <;> simp [LoopQueriesIn])
      R hR)

omit [SampleableType Pt] in
private theorem redLoopQueriesIn_false_compilePureAuxRedLift
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
 {ι₂ κ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface (sSig) T₂} {G : OracleSpec κ}
 {C₁ : GameCodec (ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
 (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
 (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
 (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) G}
 {C₂ : GameCodec (sSig) G}
 (fSort : CKASort → Ty (sSig))
 (A : PureAuxAdapters (S₁ := ckaSig (BitVec 256)
 (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256) (BitVec 256)
 (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
 (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
 fSort (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
 C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
 (σ₀) (cInit cHdl cFin)
 (hI : LoopQueriesIn (fun _ => False) cInit)
 (hH : LoopQueriesIn (fun _ => False) cHdl)
 (hF : LoopQueriesIn (fun _ => False) cFin) :
    RedLoopQueriesIn (fun _ => False)
      (compilePureAuxRedLift (I₂ := I₂) ℓ Pt C Dh encPt encT lam fSort A σ₀ cInit cHdl cFin) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [compilePureAuxRedLift, Comp.wkTop2, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_liftStaticC_iff cInit).2 hI), trivial⟩
  · dsimp only [compilePureAuxRedLift, Comp.wkTop3, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_liftStaticC_iff cHdl).2 hH), trivial⟩
  · dsimp only [compilePureAuxRedLift, Comp.wkTop3, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_liftStaticC_iff cFin).2 hF), trivial⟩

private theorem redLoopQueriesIn_false_dummyFsStage2AtomicProgExt
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
 (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    RedLoopQueriesIn (fun _ => False) (dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam) := by
  dsimp only [dummyFsStage2AtomicProgExt]
  apply redLoopQueriesIn_false_guardRed
  apply redLoopQueriesIn_false_compilePureAuxRedLift
  · exact trivial
  · simp only [LoopQueriesIn, and_self]
  · exact trivial

private theorem redLoopQueriesIn_false_coinBranchRed
 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
 {rIn aIn aOut out : Ty S}
 (cCoin : Comp O I [rIn] .bool) (hCoin : LoopQueriesIn (fun _ => False) cCoin)
 (R₁ R₂ : CostedReduction O I G Cd rIn aIn aOut out)
 (h₁ : RedLoopQueriesIn (fun _ => False) R₁)
 (h₂ : RedLoopQueriesIn (fun _ => False) R₂) :
    RedLoopQueriesIn (fun _ => False) (coinBranchRed cCoin R₁ R₂) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [coinBranchRed, LoopQueriesIn]
    exact ⟨hCoin, ⟨(loopQueriesIn_renameM_iff _ R₁.init).2 h₁.1, trivial⟩,
      ⟨(loopQueriesIn_renameM_iff _ R₂.init).2 h₂.1, trivial⟩⟩
  · dsimp only [coinBranchRed, LoopQueriesIn]
    exact ⟨⟨(loopQueriesIn_renameM_iff _ R₁.handle).2 h₁.2.1, trivial⟩,
      ⟨(loopQueriesIn_renameM_iff _ R₂.handle).2 h₂.2.1, trivial⟩⟩
  · dsimp only [coinBranchRed, LoopQueriesIn]
    exact ⟨(loopQueriesIn_renameM_iff _ R₁.finish).2 h₁.2.2, (loopQueriesIn_renameM_iff _ R₂.finish).2 h₂.2.2⟩

private theorem redLoopQueriesIn_false_ckaCoinBranchDFRed
 (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
 (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
 (R₁ R₂) (h₁ : RedLoopQueriesIn (fun _ => False) R₁)
 (h₂ : RedLoopQueriesIn (fun _ => False) R₂) :
    RedLoopQueriesIn (fun _ => False)
      (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 R₁ R₂) := by
  unfold ckaCoinBranchDFRed
  apply redLoopQueriesIn_false_coinBranchRed
  · exact trivial
  · exact h₁
  · exact h₂

/-! ## §3. Source Proofs for `#53` (`challSimDF'PaperProg`) and Engine / Hooks (`#54–#59`) -/

private theorem redLoopQueriesIn_false_challSimDF'PaperProg {Key St St₂ Msg Coins RCoins Ct : Type}
    {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × Ct)}
    {receive : St → Ct → RCoins → Option (St × ℕ × ℕ × Msg)} {eqMsg : Msg → Msg → Bool} {eqCt : Ct → Ct → Bool}
    {blank : Msg → Msg} {injOK : Ct → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂} {stSort : SMSort}
    {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)} {sampRCoins : ProbComp (Option RCoins)}
    (K Δ qep : ℕ) : RedLoopQueriesIn (fun _ => False) (@challSimDF'PaperProg Key St St₂ Msg Coins RCoins Ct
        init send receive eqMsg eqCt blank injOK stOK φ stSort
        sampKey sampCoins sampRCoins K Δ qep) := by
  refine ⟨?_, ?_, trivial⟩
  · dsimp only [challSimDF'PaperProg, simInitCDF, LoopQueriesIn]
    exact ⟨trivial, trivial⟩
  · dsimp only [challSimDF'PaperProg, simHandleC'DFPaper, simTransmitC'DFPaper, simChallC'DFPaper,
      simDeliverCDF, simInjectCDF, simCorrCDFPaper, simDeliverForgeCDF, LoopQueriesIn]
    trivial

end AutoVars

section EngineDFModular

variable {KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀ : Type}
  {ckaIA : KC → Γ₀} {ckaIB : KC → Γ₀}
  {ckaS : Γ₀ → CCoins → Γ₀ × T₀ × I₀} {ckaR : Γ₀ → T₀ → Γ₀ × I₀}
  {pI : KR → RSt} {pU : RSt → I₀ → RSt × K₀}
  {fsIS : K₀ → SS} {fsIR : K₀ → RS}
  {fsS : SS → CryptoGames.SM.Construction.Header T₀ → M₀ → SS × E₀}
  {fsR : RS → CryptoGames.SM.Construction.Header T₀ → E₀ → Option (RS × ℕ × M₀)}
  {eqT : T₀ → T₀ → Bool} {eqI : I₀ → I₀ → Bool}
  {eqM : M₀ → M₀ → Bool} {eqE : E₀ → E₀ → Bool}
  {lam₀ : I₀} {dE : E₀}

local notation "SCKA" => ckaSig KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
local notation "OCKA" =>
  ckaOps ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE

private theorem loopQueriesIn_false_vSendC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hSS : ∀ {Γ'} h ctx p t γ σ r,
      LoopQueriesIn (fun _ => False) (hk.startSend (Γ' := Γ') h ctx p t γ σ r))
    (hFS : ∀ {Γ'} h ctx p t v hdr m pair,
      LoopQueriesIn (fun _ => False) (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair))
    {Γ'} (h ctx p s m pair r) : LoopQueriesIn (fun _ => False) (vSendC hk (Γ' := Γ') h ctx p s m pair r) := by
  dsimp only [vSendC, vSendStep1C, LoopQueriesIn]
  exact ⟨trivial, ⟨⟨trivial, ⟨⟨hSS _ _ _ _ _ _ _, ⟨trivial, trivial⟩⟩, trivial⟩⟩,
    ⟨trivial, trivial, ⟨hFS _ _ _ _ _ _ _ _, ⟨trivial, trivial⟩⟩⟩⟩⟩

private theorem loopQueriesIn_false_vRecvC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    {Γ'} (h ctx p s c rec_) : LoopQueriesIn (fun _ => False) (vRecvC hk (Γ' := Γ') h ctx p s c rec_) := by
  dsimp only [vRecvC, vRecvStep1C, LoopQueriesIn]
  exact ⟨trivial, trivial, ⟨⟨trivial, ⟨⟨trivial, hSR _ _ _ _ _ _ _, trivial, trivial, trivial⟩, trivial⟩⟩,
      trivial, trivial, trivial,
      ⟨hFR _ _ _ _ _ _ _ _, trivial, trivial, trivial⟩⟩⟩

private theorem loopQueriesIn_false_commitEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hCm : ∀ {Γ'} h ctx p old new,
      LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (L : ℕ) {Γ'} (es s p old new pos) :
    LoopQueriesIn (fun _ => False) (commitEC hk L (Γ' := Γ') es s p old new pos) := by
  dsimp only [commitEC, LoopQueriesIn]
  exact ⟨trivial, hCm _ _ _ _ _, trivial, trivial⟩

private theorem loopQueriesIn_false_deliverEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (L maxSkip : ℕ) (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LoopQueriesIn (fun _ => False) (deliverEC hk L maxSkip cfg (Γ' := Γ') es arg) := by
  dsimp only [deliverEC, LoopQueriesIn]
  exact ⟨trivial, trivial, trivial, ⟨loopQueriesIn_false_vRecvC hk hSR hFR _ _ _ _ _ _,
      trivial, trivial,
      ⟨loopQueriesIn_false_commitEC hk hCm L _ _ _ _ _ _, trivial, trivial⟩⟩⟩

private theorem loopQueriesIn_false_injectEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (L Δ qep : ℕ) (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LoopQueriesIn (fun _ => False) (injectEC hk L Δ qep cfg (Γ' := Γ') es arg) := by
  dsimp only [injectEC, LoopQueriesIn]
  exact ⟨trivial, trivial, ⟨loopQueriesIn_false_vRecvC hk hSR hFR _ _ _ _ _ _,
      trivial, trivial, trivial,
      ⟨⟨loopQueriesIn_false_commitEC hk hCm L _ _ _ _ _ _, trivial, trivial⟩, trivial⟩⟩⟩

private theorem loopQueriesIn_false_injectECB1
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (L qep tStar : ℕ) (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LoopQueriesIn (fun _ => False) (injectECB1 hk L qep tStar cfg (Γ' := Γ') es arg) := by
  dsimp only [injectECB1, LoopQueriesIn]
  exact ⟨trivial, trivial, ⟨loopQueriesIn_false_vRecvC hk hSR hFR _ _ _ _ _ _,
      trivial, trivial, trivial,
      ⟨⟨loopQueriesIn_false_commitEC hk hCm L _ _ _ _ _ _, trivial, trivial⟩, trivial⟩⟩⟩

private theorem loopQueriesIn_false_injectECGen
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (b1 : Bool) (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (L Δ qep tStar : ℕ) (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LoopQueriesIn (fun _ => False) (injectECGen b1 hk L Δ qep tStar cfg (Γ' := Γ') es arg) := by
  cases b1
  · exact loopQueriesIn_false_injectEC hk hSR hFR hCm L Δ qep cfg es arg
  · exact loopQueriesIn_false_injectECB1 hk hSR hFR hCm L qep tStar cfg es arg

private theorem loopQueriesIn_false_deliverForgeEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (L Δ qep : ℕ) (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LoopQueriesIn (fun _ => False) (deliverForgeEC hk L Δ qep cfg (Γ' := Γ') es arg) := by
  dsimp only [deliverForgeEC, LoopQueriesIn]
  exact ⟨trivial, trivial, trivial, trivial, ⟨loopQueriesIn_false_vRecvC hk hSR hFR _ _ _ _ _ _,
      trivial, trivial, trivial,
      ⟨⟨loopQueriesIn_false_commitEC hk hCm L _ _ _ _ _ _, trivial, trivial⟩, trivial⟩⟩⟩

private theorem loopQueriesIn_false_deliverForgeECB1
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (L qep tStar : ℕ) (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LoopQueriesIn (fun _ => False) (deliverForgeECB1 hk L qep tStar cfg (Γ' := Γ') es arg) := by
  dsimp only [deliverForgeECB1, LoopQueriesIn]
  exact ⟨trivial, trivial, trivial, trivial, ⟨loopQueriesIn_false_vRecvC hk hSR hFR _ _ _ _ _ _,
      trivial, trivial, trivial,
      ⟨⟨loopQueriesIn_false_commitEC hk hCm L _ _ _ _ _ _, trivial, trivial⟩, trivial⟩⟩⟩

private theorem loopQueriesIn_false_deliverForgeECGen
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (b1 : Bool) (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (L Δ qep tStar : ℕ) (cfg : ConfigEC OCKA) {Γ'} (es arg) : LoopQueriesIn (fun _ => False)
      (deliverForgeECGen b1 hk L Δ qep tStar cfg (Γ' := Γ') es arg) := by
  cases b1
  · exact loopQueriesIn_false_deliverForgeEC hk hSR hFR hCm L Δ qep cfg es arg
  · exact loopQueriesIn_false_deliverForgeECB1 hk hSR hFR hCm L qep tStar cfg es arg

private theorem loopQueriesIn_false_implECDFPaper
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hSS : ∀ {Γ'} h ctx p t γ σ r,
      LoopQueriesIn (fun _ => False) (hk.startSend (Γ' := Γ') h ctx p t γ σ r))
    (hSR : ∀ {Γ'} h ctx p t γ σ tn, LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFS : ∀ {Γ'} h ctx p t v hdr m pair,
      LoopQueriesIn (fun _ => False) (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (hRv : ∀ {Γ'} h ctx p st, LoopQueriesIn (fun _ => False) (hk.reveal (Γ' := Γ') h ctx p st))
    (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OCKA) (π : Policy) {Γ'} (es q) : LoopQueriesIn (fun _ => False)
      (implECDFPaper hk L Δ qep maxSkip cfg π (Γ' := Γ') es q) := by
  have hTr : ∀ {Γ''} es' arg', LoopQueriesIn (fun _ => False)
      (transmitEC hk L Δ qep π (Γ' := Γ'') es' arg') := fun _ _ => by
    dsimp only [transmitEC, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, trivial,
      ⟨loopQueriesIn_false_vSendC hk hSS hFS _ _ _ _ _ _ _, trivial, trivial⟩⟩
  have hCh : ∀ {Γ''} es' arg', LoopQueriesIn (fun _ => False)
      (challEC hk L Δ qep cfg π (Γ' := Γ'') es' arg') := fun _ _ => by
    dsimp only [challEC, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, trivial, trivial,
      ⟨loopQueriesIn_false_vSendC hk hSS hFS _ _ _ _ _ _ _, trivial, trivial⟩⟩
  have hCr : ∀ {Γ''} es' p', LoopQueriesIn (fun _ => False)
      (corrECPaper hk L π (Γ' := Γ'') es' p') := fun _ _ => by
    dsimp only [corrECPaper, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, ⟨hRv _ _ _ _, trivial, trivial⟩⟩
  dsimp only [implECDFPaper, implECPaper, LoopQueriesIn]
  exact ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨hTr _ _, trivial⟩, ⟨hCh _ _, trivial⟩⟩,
        ⟨loopQueriesIn_false_deliverEC hk hSR hFR hCm L maxSkip cfg _ _, trivial⟩⟩,
        ⟨loopQueriesIn_false_injectEC hk hSR hFR hCm L Δ qep cfg _ _, trivial⟩⟩,
      ⟨hCr _ _, trivial⟩⟩, trivial⟩,
    ⟨loopQueriesIn_false_deliverForgeEC hk hSR hFR hCm L Δ qep cfg _ _, trivial⟩⟩

private theorem loopQueriesIn_false_implECDFShiftedPaperGen
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (b1 : Bool) (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) (hSS : ∀ {Γ'} h ctx p t γ σ r,
      LoopQueriesIn (fun _ => False) (hk.startSend (Γ' := Γ') h ctx p t γ σ r))
    (hSR : ∀ {Γ'} h ctx p t γ σ tn, LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn))
    (hFS : ∀ {Γ'} h ctx p t v hdr m pair,
      LoopQueriesIn (fun _ => False) (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair))
    (hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_))
    (hCm : ∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new))
    (hRv : ∀ {Γ'} h ctx p st, LoopQueriesIn (fun _ => False) (hk.reveal (Γ' := Γ') h ctx p st))
    (L l Δ qep maxSkip tStar : ℕ) (cfg : ConfigEC OCKA) (π : Policy) {Γ'} (es q) : LoopQueriesIn (fun _ => False)
      (implECDFShiftedPaperGen b1 hk L l Δ qep maxSkip tStar cfg π (Γ' := Γ') es q) := by
  have hTr : ∀ {Γ''} es' arg', LoopQueriesIn (fun _ => False)
      (transmitEC hk L Δ qep π (Γ' := Γ'') es' arg') := fun _ _ => by
    dsimp only [transmitEC, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, trivial,
      ⟨loopQueriesIn_false_vSendC hk hSS hFS _ _ _ _ _ _ _, trivial, trivial⟩⟩
  have hCh : ∀ {Γ''} es' arg', LoopQueriesIn (fun _ => False)
      (challEC hk L Δ qep cfg π (Γ' := Γ'') es' arg') := fun _ _ => by
    dsimp only [challEC, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, trivial, trivial,
      ⟨loopQueriesIn_false_vSendC hk hSS hFS _ _ _ _ _ _ _, trivial, trivial⟩⟩
  have hCr : ∀ {Γ''} es' p', LoopQueriesIn (fun _ => False)
      (corrECShiftedPaper hk L l π (Γ' := Γ'') es' p') := fun _ _ => by
    dsimp only [corrECShiftedPaper, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, ⟨hRv _ _ _ _, trivial, trivial⟩⟩
  dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, LoopQueriesIn]
  exact ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨hTr _ _, trivial⟩, ⟨hCh _ _, trivial⟩⟩,
        ⟨loopQueriesIn_false_deliverEC hk hSR hFR hCm L maxSkip cfg _ _, trivial⟩⟩,
        ⟨loopQueriesIn_false_injectECGen b1 hk hSR hFR hCm L Δ qep tStar cfg _ _, trivial⟩⟩,
      ⟨hCr _ _, trivial⟩⟩, trivial⟩,
    ⟨loopQueriesIn_false_deliverForgeECGen b1 hk hSR hFR hCm L Δ qep tStar cfg _ _, trivial⟩⟩

/-! ### CKA Source Reductions (`#54`, `#57`) -/

/-! ### PRNG Source Reductions (`#55`, `#58`) -/

/-! ### FS Multi-Session Source Reductions (`#56`, `#59`) -/

private theorem loopQueriesIn_false_hooksFSMultiC
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I₀} {sampK : ProbComp K₀} (L B Δcka : ℕ) (mo : Mode) (gMain la : Bool) :
    let hk := @hooksFSMultiC KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
      ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
      sampKR sampKC sampCCoins sampI sampK L B Δcka mo gMain la
    (∀ {Γ'} h ctx p t γ σ r, LoopQueriesIn (fun _ => False) (hk.startSend (Γ' := Γ') h ctx p t γ σ r)) ∧
    (∀ {Γ'} h ctx p t γ σ tn, LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn)) ∧
    (∀ {Γ'} h ctx p t v hdr m pair, LoopQueriesIn (fun _ => False) (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair)) ∧
    (∀ {Γ'} h ctx p t v hdr ct rec_, LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_)) ∧
    (∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new)) ∧
    (∀ {Γ'} h ctx p st, LoopQueriesIn (fun _ => False) (hk.reveal (Γ' := Γ') h ctx p st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _
    simp only [hooksFSMultiC, fsMultiStartSendC, rootFSMultiC, lookupMultiFC, LoopQueriesIn, and_self]
  · intro _ _ _ _ _ _ _ _
    simp only [hooksFSMultiC, fsMultiStartRecvC, lookupMultiFC, LoopQueriesIn, and_self]
  · intro _ _ _ _ _ _ _ _ _
    cases la <;>
      simp only [hooksFSMultiC, fsMultiFsSendC, Bool.false_eq_true, ↓reduceIte, LoopQueriesIn, and_self]
  · intro _ _ _ _ _ _ _ _ _
    cases la <;>
      simp only [hooksFSMultiC, fsMultiFsRecvC, Bool.false_eq_true, ↓reduceIte, LoopQueriesIn, and_self]
  · intro _ _ _ _ _ _
    simp only [hooksFSMultiC, fsMultiCommitC, LoopQueriesIn]
  · intro _ _ _ _ _
    cases la <;>
      simp only [hooksFSMultiC, fsMultiRevealC, rangeListC, Bool.false_eq_true, ↓reduceIte,
        LoopQueriesIn, QueriesIn, and_self]

private theorem redLoopQueriesIn_false_redFSAuthDFShiftedPaperMultiGenProg
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I₀} {sampK : ProbComp K₀} (L B Δcka qep maxSkip l tStar : ℕ) (authH la : Bool) :
    RedLoopQueriesIn (fun _ => False)
      (@redFSAuthDFShiftedPaperMultiGenProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B Δcka qep maxSkip l tStar authH la) := by
  obtain ⟨hSS, hSR, hFS, hFR, hCm, hRv⟩ :=
    loopQueriesIn_false_hooksFSMultiC (ckaIA := ckaIA) (ckaIB := ckaIB) (ckaS := ckaS)
      (ckaR := ckaR) (pI := pI) (pU := pU) (fsIS := fsIS) (fsIR := fsIR) (fsS := fsS) (fsR := fsR)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam₀ := lam₀) (dE := dE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI)
      (sampK := sampK) L B Δcka ⟨authH, some (l - 1), tStar⟩ false la
  refine ⟨?_, ?_, trivial⟩
  · simp only [redFSAuthDFShiftedPaperMultiGenProg, initFSMultiEStateC, rootFSMultiC,
      lookupMultiFC, LoopQueriesIn, and_self]
  · dsimp only [redFSAuthDFShiftedPaperMultiGenProg]
    exact loopQueriesIn_false_implECDFShiftedPaperGen _ _ hSS hSR hFS hFR hCm hRv
      L l (2 + Δcka) qep maxSkip tStar _ _ _ _

private theorem redLoopQueriesIn_false_redFSAuthDFPaperMultiProg
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I₀} {sampK : ProbComp K₀} (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (@redFSAuthDFPaperMultiProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B Δcka qep maxSkip la tL t) := by
  obtain ⟨hSS, hSR, hFS, hFR, hCm, hRv⟩ :=
    loopQueriesIn_false_hooksFSMultiC (ckaIA := ckaIA) (ckaIB := ckaIB) (ckaS := ckaS)
      (ckaR := ckaR) (pI := pI) (pU := pU) (fsIS := fsIS) (fsIR := fsIR) (fsS := fsS) (fsR := fsR)
      (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam₀ := lam₀) (dE := dE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI)
      (sampK := sampK) L B Δcka ⟨true, tL, t⟩ false la
  refine ⟨?_, ?_, trivial⟩
  · simp only [redFSAuthDFPaperMultiProg, initFSMultiEStateC, rootFSMultiC, lookupMultiFC, LoopQueriesIn, and_self]
  · dsimp only [redFSAuthDFPaperMultiProg]
    exact loopQueriesIn_false_implECDFPaper _ hSS hSR hFS hFR hCm hRv L (2 + Δcka) qep maxSkip _ _ _ _

private theorem redLoopQueriesIn_false_redFSAuthDFPaperMultiBucketModeProgGen
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I₀} {sampK : ProbComp K₀}
    (L B Δcka Δbucket qep maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    RedLoopQueriesIn (fun _ => False)
      (@redFSAuthDFPaperMultiBucketModeProgGen KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B Δcka Δbucket qep maxSkip gMain la tL par) := by
  let hk := @hooksFSMultiDFBucketPaperModeC KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
    ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
    sampKR sampKC sampCCoins sampI sampK L B Δcka Δbucket qep gMain tL par la
  have hSS : ∀ {Γ'} h ctx p t γ σ r,
      LoopQueriesIn (fun _ => False) (hk.startSend (Γ' := Γ') h ctx p t γ σ r) := fun _ _ _ _ _ _ _ => by
    simp only [hk, hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketPaperStartSendC,
      rootFSMultiDFBucketPaperC, lookupMultiDFBucketFC, LoopQueriesIn, and_self]
  have hSR : ∀ {Γ'} h ctx p t γ σ tn,
      LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn) := fun _ _ _ _ _ _ _ => by
    cases gMain <;>
      simp only [hk, hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketPaperModeStartRecvC,
        fsMultiDFBucketPaperMainStartRecvC, fsMultiDFBucketPaperStartRecvC,
        lookupMultiDFBucketFC, Bool.false_eq_true, ↓reduceIte, LoopQueriesIn, and_self]
  have hFS : ∀ {Γ'} h ctx p t v hdr m pair,
      LoopQueriesIn (fun _ => False) (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair) := fun _ _ _ _ _ _ _ _ => by
    simp only [hk, hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketFsSendC, LoopQueriesIn, and_self]
  have hFR : ∀ {Γ'} h ctx p t v hdr ct rec_,
      LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_) := fun _ _ _ _ _ _ _ _ => by
    simp only [hk, hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketPaperFsRecvC, LoopQueriesIn, and_self]
  have hCm : ∀ {Γ'} h ctx p old new,
      LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new) := fun _ _ _ _ _ => by
    simp only [hk, hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketCommitC, LoopQueriesIn]
  have hRv : ∀ {Γ'} h ctx p vp, LoopQueriesIn (fun _ => False)
        (@fsMultiDFBucketModeRevealC KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
          ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
          sampKR sampKC sampCCoins sampI sampK L gMain la tL Γ' h ctx p vp) := fun _ _ _ _ => by
    cases gMain <;>
      simp only [fsMultiDFBucketModeRevealC, fsMultiDFBucketForgedHdrRevealC,
        fsMultiDFBucketRevealC, rangeListC, Bool.false_eq_true, ↓reduceIte,
        LoopQueriesIn, QueriesIn, and_self]
  refine ⟨?_, ?_, ?_⟩
  · simp only [redFSAuthDFPaperMultiBucketModeProgGen, initFSMultiDFBucketPaperEStateC,
      rootFSMultiDFBucketPaperC, lookupMultiDFBucketFC, LoopQueriesIn, and_self]
  · dsimp only [redFSAuthDFPaperMultiBucketModeProgGen, bucketModeHandleDFPaperC, LoopQueriesIn]
    exact ⟨trivial, ⟨⟨⟨⟨⟨trivial, trivial, trivial,
              ⟨loopQueriesIn_false_vSendC hk hSS hFS _ _ _ _ _ _ _, trivial, trivial⟩⟩,
            trivial⟩,
          ⟨loopQueriesIn_false_deliverEC hk hSR hFR hCm L maxSkip _ _ _, trivial⟩⟩,
          ⟨loopQueriesIn_false_injectEC hk hSR hFR hCm L (2 + Δcka) qep _ _ _, trivial⟩⟩,
        ⟨trivial, ⟨hRv _ _ _ _, trivial, trivial⟩⟩⟩,
      ⟨loopQueriesIn_false_deliverForgeEC hk hSR hFR hCm L (2 + Δcka) qep _ _ _, trivial⟩⟩
  · simp only [redFSAuthDFPaperMultiBucketModeProgGen, LoopQueriesIn, and_self]

end EngineDFModular

/-! ## §4. Atomic Wrapper Lemmas for `#54`, `#55`, `#56`, `#57`, `#58`, `#59` -/

private theorem redLoopQueriesIn_false_redFSAuthDFCasePaperMultiAtomicProgExt
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (stage la : Bool) (j qR q qepR : ℕ) (tL : Option ℕ) (t : ℕ) : RedLoopQueriesIn (fun _ => False)
      (redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam stage la j qR q qepR tL t) := by
  dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt]
  split_ifs
  · exact redLoopQueriesIn_false_compileFsMultiDFAtomicExt C Dh encPt encT lam stage la _ _ _ _ _
      (redLoopQueriesIn_false_redFSAuthDFShiftedPaperMultiGenProg _ _ _ _ _ _ _ _ _)
  · exact redLoopQueriesIn_false_dummyFsStage2AtomicProgExt C Dh encPt encT lam
  · exact redLoopQueriesIn_false_compileFsMultiDFAtomicExt C Dh encPt encT lam stage la _ _ _ _ _
      (redLoopQueriesIn_false_redFSAuthDFShiftedPaperMultiGenProg _ _ _ _ _ _ _ _ _)
  · exact redLoopQueriesIn_false_dummyFsStage2AtomicProgExt C Dh encPt encT lam
  · exact redLoopQueriesIn_false_compileFsMultiDFAtomicExt C Dh encPt encT lam stage la _ _ _ _ _
      (redLoopQueriesIn_false_redFSAuthDFPaperMultiProg _ _ _ _ _ _ _ _)
  · exact redLoopQueriesIn_false_dummyFsStage2AtomicProgExt C Dh encPt encT lam

private theorem redLoopQueriesIn_false_bFsURawExt
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (qepR q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) : RedLoopQueriesIn (fun _ => False)
      (bFsURawExt ℓ C Dh encPt encT lam qepR q stage la j tL par t) := by
  dsimp only [bFsURawExt]
  split_ifs
  · exact redLoopQueriesIn_false_compileFsMultiDFAtomicExt C Dh encPt encT lam stage la _ _ _ _ _
      (redLoopQueriesIn_false_ckaCoinBranchDFRed C Dh encPt encT defaultIdOf lam _ _ _
        (redLoopQueriesIn_false_redFSAuthDFPaperMultiBucketModeProgGen _ _ _ _ _ _ _ _ _ _)
        (redLoopQueriesIn_false_redFSAuthDFPaperMultiBucketModeProgGen _ _ _ _ _ _ _ _ _ _))
  · exact redLoopQueriesIn_false_dummyFsStage2AtomicProgExt C Dh encPt encT lam
  · exact redLoopQueriesIn_false_dummyFsStage2AtomicProgExt C Dh encPt encT lam

/-! ## §5. Exported Source & `R_re` `RedLoopQueriesIn` Theorems (`#53–#59`) -/

/-- Source `#53`: `dynChallSimDF` has zero `Comp.query` inside loop constructs. -/
theorem dynChallSimDF_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  apply redLoopQueriesIn_dynFig8SingleRed
  rw [v1SessionRedsHaltedClamped_eq]
  unfold clampSessionCostedReductionFamily
  split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]
    exact redLoopQueriesIn_false_compileSmDFAtomic C Dh encPt encT _ lam _
      (redLoopQueriesIn_false_challSimDF'PaperProg _ _ _)
  · rw [v1SessionRedsHaltedRaw_eq]
    dsimp only [clampSessionCostedReductions]
    exact redLoopQueriesIn_false_compileSmDFAtomic C Dh encPt encT _ lam _
      (redLoopQueriesIn_false_challSimDF'PaperProg _ _ _)

theorem dynBFs_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) : RedLoopQueriesIn (fun _ => False)
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  have hExt : RedLoopQueriesIn (fun _ => False)
      (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
    dsimp only [dynBFsExt]
    split_ifs
    · exact redLoopQueriesIn_false_redFSAuthDFCasePaperMultiAtomicProgExt
        C Dh encPt encT lam stage la _ _ _ _ _ _
    · exact redLoopQueriesIn_false_redFSAuthDFCasePaperMultiAtomicProgExt
        C Dh encPt encT lam stage la _ _ _ _ _ _
    · exact ⟨(loopQueriesIn_liftStaticC_iff _).2 trivial, (loopQueriesIn_liftStaticC_iff _).2 trivial,
        (loopQueriesIn_liftStaticC_iff _).2 trivial⟩
  dsimp only [dynBFs, elimDynRed, RedLoopQueriesIn, LoopQueriesIn]
  exact ⟨⟨trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_elimDynComp_iff _ _).2 hExt.1), trivial⟩,
    ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_elimDynComp_iff _ _).2 hExt.2.1), trivial⟩,
    ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_elimDynComp_iff _ _).2 hExt.2.2)⟩⟩

theorem dynBFsU_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) : RedLoopQueriesIn (fun _ => False)
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
  have hExt : RedLoopQueriesIn (fun _ => False)
      (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
    dsimp only [dynBFsUExt]
    split_ifs
    · exact redLoopQueriesIn_false_bFsURawExt C Dh encPt encT lam _ _ stage la _ _ _ _
    · exact redLoopQueriesIn_false_bFsURawExt C Dh encPt encT lam _ _ stage la _ _ _ _
    · exact ⟨(loopQueriesIn_liftStaticC_iff _).2 trivial, (loopQueriesIn_liftStaticC_iff _).2 trivial,
        (loopQueriesIn_liftStaticC_iff _).2 trivial⟩
  dsimp only [dynBFsU, elimDynRed, RedLoopQueriesIn, LoopQueriesIn]
  exact ⟨⟨trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_elimDynComp_iff _ _).2 hExt.1), trivial⟩,
    ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_elimDynComp_iff _ _).2 hExt.2.1), trivial⟩,
    ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((loopQueriesIn_elimDynComp_iff _ _).2 hExt.2.2)⟩⟩

/-- **`#53` (`dynChallSimDF`) `R_re` challenger-freeness inside loops.** -/
theorem dynChallSimDF_re_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))) :
    RedLoopQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        (fig8ToSessOps K decT (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)))) :=
  loopQueriesIn_reSampR_liftSessBaseRed_fig8SmDF f _
    (dynChallSimDF_loopQueriesIn C K Dh encPt encT decT lam qep q)

theorem dynBFs_re_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))) :
    RedLoopQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (fig8ToSessOps K decT (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)))) :=
  loopQueriesIn_reSampR_liftSessBaseRed_fsHdr f _
    (dynBFs_loopQueriesIn C Dh encPt encT lam qep q stage la j tL t)

theorem dynBFsU_re_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))) :
    RedLoopQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (fig8ToSessOps K decT (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)))) :=
  loopQueriesIn_reSampR_liftSessBaseRed_fsHdr f _
    (dynBFsU_loopQueriesIn C Dh encPt encT lam qep q stage la j tL par t)

end Computational.Proofs.WordRAM.Session.OuterDFDynNoChalLoops
