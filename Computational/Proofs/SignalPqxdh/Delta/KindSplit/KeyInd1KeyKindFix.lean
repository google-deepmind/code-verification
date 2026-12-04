/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.PqFixRename

/-!
# Fixed-width operator side conditions for the one-key per-query-kind `KeyInd` reductions

**Checked by Lean.** Proves `allOpsE pqFixOkE = true` for `sigKeyInd1KeyKindAtomicProg`,
`fgKeyInd1KeyGapDhKindAtomicProg` and `shcrKeyInd1KeyKindAtomicProg`.

The dispatcher arms are weakened with `compRename`, so the proofs first strip renamings with
`PqFixRename`, then push meta-level `if`s (on `Setup`-dependent counts) outwards, and finally close
each lifted legacy leg by a separate small `rfl` lemma.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindFix

open OracleSpec
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.ReductionDsl (Sig Ops Ty Expr Comp Iface CostedReduction TwoStageCostedReduction)
open Computational.Proofs.ReductionDsl.RunFixFits (OpArgPred)
open Computational.Proofs.SignalPqxdh.PqFixFacts (pqFixOkE)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqGapDhIface)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (TagLift AtomicIface mapComp
  tlSigDdhKeyInd tlPrimKeyInd)
open _root_.Computational.Proofs.SignalPqxdh.PqFixRename (compRename_allOpsE_pqFixOkE
  exprRename_allOpsE_pqFixOkE)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (PT bindV letV chooseArm2C
  bernoulliRatioGdhC wrapBase2 wrapSim2 genOpkGdh2B registerGdhB corruptB testB revealB revealSpkB
  tryPauseC shcrStTy initQTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (keyIndCoreFuels dispatchKeyIndQ roShadowQueryC runAt2 runAt3 runAt4 runAt5 runAt6
  shcrSetRoRespC shcrInitiatePreRoC shcrInitiatePostRoC shcrAcceptPreRoC shcrAcceptPostRoC
  shcrResumePreRoC shcrResumePostRoC shcrInitPrin1KeyLeg shcrCorruptLeg shcrActiveGenSpkLeg
  shcrGenOpkLeg shcrTestLeg shcrRevDhLeg shcrRevSessLeg shcrRegKeyLeg shcrRevSpkLeg shcrChDoneLeg
  shcrExtractLeg shcrLiftLegArmK shcrRoArmK shcrInitArmPostK shcrInitArmPreK shcrAccArmPostK
  shcrKindHandlePreC shcrKindHandlePostC shcrKindChDoneC shcrKindResumeC shcrKindFinishC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (KeyIndKFuels roParsedShadowAtomicC gdhLift1Key)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (sig1KeyKindBaseInit sig1KeyKindInitC sig1KeyKindHandleC sig1KeyKindFinishC
  sigKeyInd1KeyKindAtomicProg gdh1KeyKindBaseInit gdh1KeyKindInitC gdh1KeyKindHandleC
  gdh1KeyKindFinishC fgKeyInd1KeyGapDhKindAtomicProg shcr1KeyKindBaseInit shcr1KeyKindInitC
  shcr1KeyKindHandlePreC shcr1KeyKindResumeC shcr1KeyKindHandlePostC shcrKeyInd1KeyKindAtomicProg
  initParams1KeyKindC liftSigDdhNoFgArm liftSigDdhSessArm sigKindRoArm gdhKindRoArm
  sigKindInitPrinLeg sigWrapGdh2NoFgLeg sigKindGenSpkLeg sigKindInitiateSessLeg
  sigKindAcceptOpkSessLeg sigKindAcceptNoOpkSessLeg gdhKindInitPrinLeg gdhWrapDelegNoFgLeg
  gdhKindGenSpkLeg gdhKindGenOpkLeg gdhKindInitiateSessLeg gdhKindAcceptOpkSessLeg
  gdhKindAcceptNoOpkSessLeg)

/-! ## Pushing meta-level `if`s outwards -/

private theorem liftGdhComp_ite {Γ : List PT} {t : PT} (c : Prop) [Decidable c]
    (x y : Comp pqxdhOps pqGapDhIface Γ t) :
    liftGdhComp (if c then x else y) = if c then liftGdhComp x else liftGdhComp y := by
  split <;> rfl

private theorem mapComp_ite {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {A : AtomicIface T} (tl : TagLift I A) {Γ : List PT} {t : PT} (c : Prop) [Decidable c]
    (x y : Comp pqxdhOps I Γ t) :
    mapComp tl (if c then x else y) = if c then mapComp tl x else mapComp tl y := by
  split <;> rfl

private theorem allOpsE_ite {S' : Sig} {O : Ops S'} {ι : Type} {T : OracleSpec ι}
    {I : Iface S' T} (pe : OpArgPred O) {Γ : List (Ty S')} {t : Ty S'} (c : Prop) [Decidable c]
    (x y : Comp O I Γ t) :
    Comp.allOpsE pe (if c then x else y) = if c then Comp.allOpsE pe x else Comp.allOpsE pe y := by
  split <;> rfl

private theorem ite_bool_eq_true (c : Prop) [Decidable c] (a b : Bool) :
    ((if c then a else b) = true) = (if c then a = true else b = true) := by
  split <;> rfl

private theorem ite_prop_of {c : Prop} [Decidable c] {P Q : Prop} (hp : c → P) (hq : ¬c → Q) :
    if c then P else Q := by
  split
  · exact hp ‹_›
  · exact hq ‹_›

/-- `allOpsE pqFixOkE = true` at the `Sig`+`Ddh` interface used by the dispatcher (the lifted legs'
own interface is only definitionally equal to it). -/
local notation "okSD " c => Comp.allOpsE (I := _root_.ReductionDsl.pqSigAndDdhIface) pqFixOkE c = true

/-! ## `sigKeyInd1KeyKindAtomicProg` -/

section Sig

variable (S : Setup) (K : Nat) (f : KeyIndKFuels)

private theorem sig_initPrin : okSD (mapComp tlSigDdhKeyInd (sigKindInitPrinLeg K)) := rfl
private theorem sig_corrupt : okSD (mapComp tlSigDdhKeyInd
    (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB K bSt u))) := rfl
private theorem sig_genSpk : okSD (mapComp tlSigDdhKeyInd (sigKindGenSpkLeg K)) := rfl
private theorem sig_genOpk : okSD (mapComp tlSigDdhKeyInd
    (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B K pa sm bSt x))) := rfl
private theorem sig_initiateT : okSD (mapComp tlSigDdhKeyInd (sigKindInitiateSessLeg S f true)) := rfl
private theorem sig_initiateF : okSD (mapComp tlSigDdhKeyInd (sigKindInitiateSessLeg S f false)) := rfl
private theorem sig_acceptOpk : okSD (mapComp tlSigDdhKeyInd (sigKindAcceptOpkSessLeg S f)) := rfl
private theorem sig_acceptNoOpk : okSD (mapComp tlSigDdhKeyInd (sigKindAcceptNoOpkSessLeg S f)) := rfl
private theorem sig_test : okSD (mapComp tlSigDdhKeyInd
    (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB K bSt sid))) := rfl
private theorem roParsed0 : (roParsedShadowAtomicC gdhLift1Key f).allOpsE pqFixOkE = true := rfl
private theorem roParsed : okSD (roParsedShadowAtomicC gdhLift1Key f) := roParsed0 f
private theorem sig_reveal : okSD (mapComp tlSigDdhKeyInd
    (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB K bSt sid))) := rfl
private theorem sig_register : okSD (mapComp tlSigDdhKeyInd
    (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))) := rfl
private theorem sig_revealSpk : okSD (mapComp tlSigDdhKeyInd
    (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB K bSt x))) := rfl

private theorem sig_init (b : QueryBudget) : (sig1KeyKindInitC S b).allOpsE pqFixOkE = true := by
  dsimp only [sig1KeyKindInitC, sig1KeyKindBaseInit]
  split <;> rfl

private theorem sig_handle (b : QueryBudget) : (sig1KeyKindHandleC S b).allOpsE pqFixOkE = true := by
  simp only [sig1KeyKindHandleC, dispatchKeyIndQ, liftSigDdhNoFgArm, liftSigDdhSessArm,
    sigKindRoArm, runAt2, Comp.allOpsE, Expr.allOpsE, compRename_allOpsE_pqFixOkE,
    exprRename_allOpsE_pqFixOkE, Bool.and_eq_true, sig_initPrin, sig_corrupt, sig_genSpk, sig_genOpk,
    sig_initiateT, sig_initiateF, sig_acceptOpk, sig_acceptNoOpk, sig_test, roParsed, sig_reveal, sig_register,
    sig_revealSpk]
  and_intros <;> first | rfl | trivial

theorem sigKeyInd1KeyKindAtomicProg_allOpsE_pqFixOkE (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProg S b).allOpsE pqFixOkE = true := by
  simp only [CostedReduction.allOpsE, sigKeyInd1KeyKindAtomicProg, sig_init, sig_handle]
  rfl

end Sig

/-! ## `fgKeyInd1KeyGapDhKindAtomicProg` -/

section Gdh

variable (S : Setup) (K : Nat) (f : KeyIndKFuels)

private theorem gdh_initPrin : okSD (mapComp tlSigDdhKeyInd (gdhKindInitPrinLeg K)) := rfl
private theorem gdh_corrupt : okSD (mapComp tlSigDdhKeyInd
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt u => wrapBase2 pa2 sm (corruptB K bSt u))) := rfl
private theorem gdh_genSpk : okSD (mapComp tlSigDdhKeyInd (gdhKindGenSpkLeg K)) := rfl
private theorem gdh_genOpk : okSD (mapComp tlSigDdhKeyInd (gdhKindGenOpkLeg K)) := rfl
private theorem gdh_initiateT : okSD (mapComp tlSigDdhKeyInd (gdhKindInitiateSessLeg S f true)) := rfl
private theorem gdh_initiateF : okSD (mapComp tlSigDdhKeyInd (gdhKindInitiateSessLeg S f false)) := rfl
private theorem gdh_acceptOpk : okSD (mapComp tlSigDdhKeyInd (gdhKindAcceptOpkSessLeg S f)) := rfl
private theorem gdh_acceptNoOpk : okSD (mapComp tlSigDdhKeyInd (gdhKindAcceptNoOpkSessLeg S f)) := rfl
private theorem gdh_test : okSD (mapComp tlSigDdhKeyInd
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (testB K bSt sid))) := rfl
private theorem gdh_reveal : okSD (mapComp tlSigDdhKeyInd
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt sid => wrapBase2 pa2 sm (revealB K bSt sid))) := rfl
private theorem gdh_register : okSD (mapComp tlSigDdhKeyInd
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt sk => wrapSim2 pa2 (registerGdhB sm bSt sk))) := rfl
private theorem gdh_revealSpk : okSD (mapComp tlSigDdhKeyInd
    (gdhWrapDelegNoFgLeg fun pa2 sm bSt x => wrapBase2 pa2 sm (revealSpkB K bSt x))) := rfl

private theorem gdh_init (b : QueryBudget) : (gdh1KeyKindInitC S b).allOpsE pqFixOkE = true := by
  simp only [gdh1KeyKindInitC, gdh1KeyKindBaseInit, initParams1KeyKindC, chooseArm2C,
    bernoulliRatioGdhC, bindV, letV, liftGdhComp, mapComp, liftGdhComp_ite, mapComp_ite,
    allOpsE_ite, Comp.allOpsE, Bool.and_eq_true, ite_bool_eq_true]
  repeat' (first | apply And.intro | refine ite_prop_of (fun _ => ?_) (fun _ => ?_))
  all_goals rfl

private theorem gdh_handle (b : QueryBudget) : (gdh1KeyKindHandleC S b).allOpsE pqFixOkE = true := by
  simp only [gdh1KeyKindHandleC, dispatchKeyIndQ, liftSigDdhNoFgArm, liftSigDdhSessArm,
    gdhKindRoArm, runAt2, Comp.allOpsE, Expr.allOpsE, compRename_allOpsE_pqFixOkE,
    exprRename_allOpsE_pqFixOkE, Bool.and_eq_true, gdh_initPrin, gdh_corrupt, gdh_genSpk, gdh_genOpk,
    gdh_initiateT, gdh_initiateF, gdh_acceptOpk, gdh_acceptNoOpk, gdh_test, roParsed, gdh_reveal, gdh_register,
    gdh_revealSpk]
  and_intros <;> first | rfl | trivial

theorem fgKeyInd1KeyGapDhKindAtomicProg_allOpsE_pqFixOkE (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProg S b).allOpsE pqFixOkE = true := by
  simp only [CostedReduction.allOpsE, fgKeyInd1KeyGapDhKindAtomicProg, gdh_init, gdh_handle,
    Bool.true_and]
  rfl

end Gdh

/-! ## `shcrKeyInd1KeyKindAtomicProg` -/

section Shcr

variable (S : Setup) (K : Nat) (opk : Bool)

private theorem shcr_initPrin : (mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg K)).allOpsE pqFixOkE = true := rfl
private theorem shcr_corrupt : (mapComp tlPrimKeyInd (shcrCorruptLeg K)).allOpsE pqFixOkE = true := rfl
private theorem shcr_genSpk : (mapComp tlPrimKeyInd (shcrActiveGenSpkLeg S K)).allOpsE pqFixOkE = true := rfl
private theorem shcr_genOpk : (mapComp tlPrimKeyInd (shcrGenOpkLeg K)).allOpsE pqFixOkE = true := rfl
private theorem shcr_test : (mapComp tlPrimKeyInd (shcrTestLeg K)).allOpsE pqFixOkE = true := rfl
private theorem shcr_revDh : (mapComp tlPrimKeyInd (shcrRevDhLeg K)).allOpsE pqFixOkE = true := rfl
private theorem shcr_revSess : (mapComp tlPrimKeyInd (shcrRevSessLeg K)).allOpsE pqFixOkE = true := rfl
private theorem shcr_regKey : (mapComp tlPrimKeyInd shcrRegKeyLeg).allOpsE pqFixOkE = true := rfl
private theorem shcr_revSpk : (mapComp tlPrimKeyInd (shcrRevSpkLeg K)).allOpsE pqFixOkE = true := rfl
private theorem shcr_setRoResp : (mapComp tlPrimKeyInd shcrSetRoRespC).allOpsE pqFixOkE = true := rfl
private theorem shcr_initiatePre :
    (mapComp tlPrimKeyInd (shcrInitiatePreRoC S K opk)).allOpsE pqFixOkE = true := by
  cases opk <;> rfl
private theorem shcr_initiatePost :
    (mapComp tlPrimKeyInd (shcrInitiatePostRoC S K)).allOpsE pqFixOkE = true := rfl
private theorem shcr_acceptPre :
    (mapComp tlPrimKeyInd (shcrAcceptPreRoC S K opk)).allOpsE pqFixOkE = true := by
  cases opk <;> rfl
private theorem shcr_acceptPost :
    (mapComp tlPrimKeyInd (shcrAcceptPostRoC S K opk)).allOpsE pqFixOkE = true := by
  cases opk <;> rfl
private theorem shcr_resumePre : (mapComp tlPrimKeyInd shcrResumePreRoC).allOpsE pqFixOkE = true := by
  simp only [shcrResumePreRoC, _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.initFinishPreRoC,
    bindV, letV, mapComp, Comp.allOpsE, Bool.and_eq_true]
  and_intros <;> rfl
private theorem shcr_resumePost :
    (mapComp tlPrimKeyInd (shcrResumePostRoC S K)).allOpsE pqFixOkE = true := rfl
private theorem shcr_tryPause : (mapComp tlPrimKeyInd (tryPauseC S K opk
      (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy]) (Δ := [shcrStTy, initQTy])
      .zero .zero)).allOpsE pqFixOkE = true := by
  cases opk <;> rfl
private theorem shcr_chDoneLeg : (mapComp tlPrimKeyInd shcrChDoneLeg).allOpsE pqFixOkE = true := rfl
private theorem shcr_extract : (mapComp tlPrimKeyInd (shcrExtractLeg K)).allOpsE pqFixOkE = true := rfl

private theorem shcr_init (b : QueryBudget) : (shcr1KeyKindInitC S b).allOpsE pqFixOkE = true := by
  dsimp only [shcr1KeyKindInitC, shcr1KeyKindBaseInit]
  split <;> rfl

private theorem shcr_handlePre (b : QueryBudget) :
    (shcr1KeyKindHandlePreC S b).allOpsE pqFixOkE = true := by
  simp only [shcr1KeyKindHandlePreC, shcrKindHandlePreC, dispatchKeyIndQ,
    shcrLiftLegArmK, shcrInitArmPreK, shcrInitArmPostK, shcrAccArmPostK, shcrRoArmK, roShadowQueryC,
    runAt2, runAt3, runAt4, runAt5, ite_true, Comp.allOpsE, Expr.allOpsE,
    compRename_allOpsE_pqFixOkE, exprRename_allOpsE_pqFixOkE, Bool.and_eq_true, shcr_initPrin,
    shcr_corrupt, shcr_genSpk, shcr_genOpk, shcr_test, shcr_revDh, shcr_revSess, shcr_regKey,
    shcr_revSpk, shcr_setRoResp, shcr_initiatePre, shcr_initiatePost, shcr_acceptPre,
    shcr_acceptPost, shcr_tryPause]
  and_intros <;> first | rfl | trivial

private theorem shcr_handlePost (b : QueryBudget) :
    (shcr1KeyKindHandlePostC S b).allOpsE pqFixOkE = true := by
  simp only [shcr1KeyKindHandlePostC, shcrKindHandlePostC, dispatchKeyIndQ,
    shcrLiftLegArmK, shcrInitArmPostK, shcrAccArmPostK, shcrRoArmK, roShadowQueryC,
    runAt2, runAt3, runAt4, runAt5, ite_true, Comp.allOpsE, Expr.allOpsE,
    compRename_allOpsE_pqFixOkE, exprRename_allOpsE_pqFixOkE, Bool.and_eq_true, shcr_initPrin,
    shcr_corrupt, shcr_genSpk, shcr_genOpk, shcr_test, shcr_revDh, shcr_revSess, shcr_regKey,
    shcr_revSpk, shcr_setRoResp, shcr_initiatePre, shcr_initiatePost, shcr_acceptPre,
    shcr_acceptPost]
  and_intros <;> first | rfl | trivial

private theorem shcr_chDone : (shcrKindChDoneC).allOpsE pqFixOkE = true := by
  simp only [shcrKindChDoneC, runAt2, Comp.allOpsE, Expr.allOpsE, compRename_allOpsE_pqFixOkE,
    exprRename_allOpsE_pqFixOkE, Bool.and_eq_true, shcr_chDoneLeg]
  and_intros <;> first | rfl | trivial

private theorem shcr_resume (b : QueryBudget) :
    (shcr1KeyKindResumeC S b).allOpsE pqFixOkE = true := by
  simp only [shcr1KeyKindResumeC, shcrKindResumeC, roShadowQueryC, runAt3, runAt6, Comp.allOpsE,
    Expr.allOpsE, compRename_allOpsE_pqFixOkE, exprRename_allOpsE_pqFixOkE, Bool.and_eq_true,
    shcr_resumePre, shcr_resumePost]
  and_intros <;> first | rfl | trivial

private theorem shcr_finish : (shcrKindFinishC K).allOpsE pqFixOkE = true := by
  simp only [shcrKindFinishC, runAt3, Comp.allOpsE, Expr.allOpsE, compRename_allOpsE_pqFixOkE,
    exprRename_allOpsE_pqFixOkE, Bool.and_eq_true, shcr_extract]
  and_intros <;> first | rfl | trivial

theorem shcrKeyInd1KeyKindAtomicProg_allOpsE_pqFixOkE (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProg S b).allOpsE pqFixOkE = true := by
  simp only [TwoStageCostedReduction.allOpsE, shcrKeyInd1KeyKindAtomicProg, shcr_init,
    shcr_handlePre, shcr_handlePost, shcr_chDone, shcr_resume, shcr_finish, Bool.and_self]

end Shcr

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindFix
