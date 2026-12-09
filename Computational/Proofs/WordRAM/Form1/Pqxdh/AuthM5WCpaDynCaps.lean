/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach

/-!
# Audit-M5 `Auth.cpa` `compCapsOK` & `NoDhSecretsAuth` Certificates (`AuthM5WCpaDynCaps`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Exports:
1. `m5CpaCanon_capsOK`: `compCapsOK (m5Kmax b) (cpaM5N0 S b)` for all 4 non-step phases (`init`,
   `chDone`, `resume`, `finish`) and all 14 `handlePre`/`handlePost` arms of
   `aeadCpaM5_1KeyKindProgH S b`, lifted through `liftPrimToHmC` and `canonPrfHmacC tightWidths`;
2. `m5CpaHandlePre_noDhSecrets`, `m5CpaResume_noDhSecrets`, and `m5CpaHandlePost_noDhSecrets`:
   `NoDhSecretsAuth` for every `AuthResponse` output of `canonAuthPrimC tightWidths` on `handlePre`,
   `resume`, and `handlePost`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynCaps

open OracleSpec
open _root_.ReductionDsl (Comp Expr Iface Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup authMaxWireLen)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT liftPrimComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aiPrfHmac castLegacySamp embedTy
  mapComp mapExpr mapSamp tlAuthPrim tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authRespAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5StateTy finalizeAuthM5ClosedKC liftM5Comp1 liftM5PrimChal1 m5CorruptB
  m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RegisterB roM5ShadowArmC roRootM5ShadowArmC
  syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (cpaM5BaseArmC
  cpaM5KindChDoneC cpaM5KindFinishC cpaM5KindInitC cpaM5RoArmC cpaM5RoRootArmC m5CpaChDoneLegC
  m5CpaInitLegC m5CpaPayloadAtomTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
  (aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindHandlePostHC
  cpaM5KindHandlePreHC cpaM5KindInitHC cpaM5KindResumeHC cpaM5RecvArmHC cpaM5SendPostArmHC
  cpaM5SendPreArmHC cpaM5WrapInlH m5CpaPreAtomHTy m5CpaRecvClosedHC m5CpaResumeLegHC
  m5CpaSendPostClosedHC m5CpaSendPreClosedHC m5CpaShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats (cpaM5H_inRange)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh avoidsDhSecrets_of_not_contains
  compNoDhB compNoDhB_sound containsDhSecretsB exprNoDhB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach (cpaM5Arm1 cpaM5Arm10 cpaM5Arm11
  cpaM5Arm12 cpaM5Arm2 cpaM5Arm3 cpaM5Arm4 cpaM5Arm5Post cpaM5Arm5Pre cpaM5Arm6Post cpaM5Arm6Pre
  cpaM5Arm7 cpaM5Arm8 cpaM5Arm9 cpaM5N0 liftAnsPr liftPrimToHmC liftPrimToHmC_canon
  liftPrimToHmC_compRename liftPrimToHmC_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps (CapsSym F_cap M5CapTag S_cap
  avlHeightCap_K_cap_le_400 b_cap capSkel_m5Base1 capSkel_m5Base12 capSkel_m5Base2 capSkel_m5Base3
  capSkel_m5Base4 capSymBase1 capSymBase12 capSymBase2 capSymBase3 capSymBase4 capSymBase_okB
  capTagOf compCapsOK_liftM5PrimChal1_tlPrfHmac compCapsOK_roM5ShadowArmC
  compCapsOK_roRootM5ShadowArmC compCapsOK_shadowArmC compCapsOK_shadowBindC compCapsOK_shadowFstC
  compCapsOK_syncM5ShadowRespC compNoDhB_dispatchAuthQ compNoDhB_liftM5Comp1_tlAuthPrim
  compNoDhB_shadowArmC compNoDhB_shadowBindC exprCapsOK_of_noLoops m5CapBaseWrap primCompCapsRaw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach (m5Kmax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (gsupp_canonAuthPrimReSamp_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange ansBridgeReSamp
  canonAuthPrimC canonPrfHmacC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (gsupp_reSampC_eq_of_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps (hmWorstAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (compCapsOK exprCapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (compCapsOK_canonPrfHmacC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuIntSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)

@[expose] def primWorstAns : AnsPred pqAuthPrimIface :=
  nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)

/-! ## §1. `liftPrimToHmC` Algebraic Push-Through Lemmas -/

private theorem liftPrimToHmC_mapSamp {Γ : List (Ty pqAtomicSig)}
    (s : _root_.SignalPqxdh.LegacyCosted.PSamp) :
    liftPrimToHmC (mapSamp aiAuthPrim (Γ := Γ) s) = mapSamp aiPrfHmac (Γ := Γ) s := by
  cases s <;> rfl

private theorem liftPrimToHmC_mapComp_tlAuthPrim {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    liftPrimToHmC (mapComp tlAuthPrim c) = mapComp tlPrfHmac (liftPrimComp c) := by
  induction c with
  | ret _ => rfl
  | sample s _ => exact liftPrimToHmC_mapSamp (castLegacySamp tlAuthPrim.hsmp s)
  | query g _ => cases g <;> rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind ih1 ih2
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) ih1 ih2
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) ih1 ih2
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) ih1 ih2
  | iter n _ _ ih => exact congrArg (Comp.iter n _) ih
  | findM K _ _ ih => exact congrArg (Comp.findM K _) ih
  | anyM K _ _ ih => exact congrArg (Comp.anyM K _) ih
  | mapM K _ _ ih => exact congrArg (Comp.mapM K _) ih
  | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) ih
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) ih

private theorem liftPrimToHmC_liftM5Comp1_tlAuthPrim {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) :
    liftPrimToHmC (liftM5Comp1 tlAuthPrim c e) = liftM5PrimChal1 tlPrfHmac c e := by
  dsimp only [liftM5PrimChal1, liftM5Comp1, liftPrimToHmC]
  rw [liftPrimToHmC_compRename, liftPrimToHmC_mapComp_tlAuthPrim]
  rfl

private theorem liftPrimToHmC_shadowArmC {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: Γ) (.prod r σR)) :
    liftPrimToHmC (shadowArmC (sh := sh) arm) = shadowArmC (sh := sh) (liftPrimToHmC arm) := by
  dsimp only [shadowArmC, liftPrimToHmC]; rw [liftPrimToHmC_compRename]

private theorem liftPrimToHmC_shadowFstC {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps pqAuthPrimIface (σR :: Γ) r) :
    liftPrimToHmC (shadowFstC (sh := sh) c) = shadowFstC (sh := sh) (liftPrimToHmC c) := by
  dsimp only [shadowFstC, liftPrimToHmC]; rw [liftPrimToHmC_compRename]

private theorem liftPrimToHmC_shadowBindC {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqAuthPrimIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqAuthPrimIface (t :: a :: σR :: Γ) (.prod r σR)) :
    liftPrimToHmC (shadowBindC pre post) =
      shadowBindC (liftPrimToHmC pre) (liftPrimToHmC post) := by
  dsimp only [shadowBindC, liftPrimToHmC]; rw [liftPrimToHmC_compRename, liftPrimToHmC_compRename]

private theorem liftPrimToHmC_syncM5ShadowRespC (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (roB : Expr pqAtomicOps Γ _) :
    liftPrimToHmC (syncM5ShadowRespC (I := pqAuthPrimIface) cap rsmE roB) =
      syncM5ShadowRespC (I := pqPrfHmacIface) cap rsmE roB := rfl

private theorem liftPrimToHmC_roM5ShadowArmC (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ _) (secE : Expr pqAtomicOps Γ _) :
    liftPrimToHmC (roM5ShadowArmC aiAuthPrim false cap msE secE) =
      roM5ShadowArmC aiPrfHmac false cap msE secE := rfl

private theorem liftPrimToHmC_roRootM5ShadowArmC (cap : Nat) {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ _) (inpE : Expr pqAtomicOps Γ _) :
    liftPrimToHmC (roRootM5ShadowArmC aiAuthPrim false cap msE inpE) =
      roRootM5ShadowArmC aiPrfHmac false cap msE inpE := rfl

/-! ## §2. Kernel-Checked `CapsSym` Certificates for `aeadCpaM5_1KeyKindProgH` -/

@[expose] noncomputable def capSymCpaInit : CapsSym :=
  (primCompCapsRaw (m5CpaInitLegC S_cap b_cap.q_total)).tag capTagOf
@[expose] noncomputable def capSymCpaChDone : CapsSym :=
  (primCompCapsRaw m5CpaChDoneLegC).tag capTagOf
@[expose] noncomputable def capSymCpaResume : CapsSym :=
  (primCompCapsRaw m5CpaResumeLegHC).tag capTagOf
@[expose] noncomputable def capSymCpaFin : CapsSym :=
  (primCompCapsRaw (finalizeAuthM5ClosedKC false S_cap F_cap.K_on)).tag capTagOf
@[expose] noncomputable def capSymCpaSendPreT : CapsSym :=
  (primCompCapsRaw (m5CpaSendPreClosedHC S_cap F_cap.K_on F_cap.K_ro true)).tag capTagOf
@[expose] noncomputable def capSymCpaSendPreF : CapsSym :=
  (primCompCapsRaw (m5CpaSendPreClosedHC S_cap F_cap.K_on F_cap.K_ro false)).tag capTagOf
@[expose] noncomputable def capSymCpaSendPostT : CapsSym :=
  (primCompCapsRaw (m5CpaSendPostClosedHC S_cap F_cap.K_on F_cap.K_ro true)).tag capTagOf
@[expose] noncomputable def capSymCpaSendPostF : CapsSym :=
  (primCompCapsRaw (m5CpaSendPostClosedHC S_cap F_cap.K_on F_cap.K_ro false)).tag capTagOf
@[expose] noncomputable def capSymCpaRecvT : CapsSym :=
  (primCompCapsRaw (m5CpaRecvClosedHC S_cap F_cap.K_on F_cap.K_ro true)).tag capTagOf
@[expose] noncomputable def capSymCpaRecvF : CapsSym :=
  (primCompCapsRaw (m5CpaRecvClosedHC S_cap F_cap.K_on F_cap.K_ro false)).tag capTagOf

private theorem capSkel_cpaInit (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CpaInitLegC S b.q_total) = capSymCpaInit.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl
private theorem capSkel_cpaChDone (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw m5CpaChDoneLegC = capSymCpaChDone.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl
private theorem capSkel_cpaResume (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw m5CpaResumeLegHC = capSymCpaResume.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl
private theorem capSkel_cpaFin (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (finalizeAuthM5ClosedKC false S kOn) = capSymCpaFin.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl
private theorem capSkel_cpaSendPreT (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CpaSendPreClosedHC S kOn kRo true) = capSymCpaSendPreT.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl
private theorem capSkel_cpaSendPreF (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CpaSendPreClosedHC S kOn kRo false) = capSymCpaSendPreF.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl
private theorem capSkel_cpaSendPostT (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CpaSendPostClosedHC S kOn kRo true) = capSymCpaSendPostT.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl
private theorem capSkel_cpaSendPostF (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CpaSendPostClosedHC S kOn kRo false) = capSymCpaSendPostF.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl
private theorem capSkel_cpaRecvT (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CpaRecvClosedHC S kOn kRo true) = capSymCpaRecvT.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl
private theorem capSkel_cpaRecvF (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CpaRecvClosedHC S kOn kRo false) = capSymCpaRecvF.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl

private theorem capSymCpa_okB :
    capSymCpaInit.okB false true = true ∧ capSymCpaChDone.okB false false = true ∧
    capSymCpaResume.okB false false = true ∧ capSymCpaFin.okB false false = true ∧
    capSymCpaSendPreT.okB false false = true ∧ capSymCpaSendPreF.okB false false = true ∧
    capSymCpaSendPostT.okB false false = true ∧ capSymCpaSendPostF.okB false false = true ∧
    capSymCpaRecvT.okB false false = true ∧ capSymCpaRecvF.okB false false = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

private theorem m5CpaIdx_le (S : Setup) (b : QueryBudget) :
    min b.q_total S.N_send_tot ≤ 2 * cpaM5N0 S b := by
  dsimp only [cpaM5N0]
  have h1 : min b.q_total S.N_send_tot ≤ b.q_total := Nat.min_le_left _ _
  omega

private theorem cpaM5N0_pos (S : Setup) (b : QueryBudget) : 1 ≤ cpaM5N0 S b := by
  unfold cpaM5N0; omega

private theorem m5CpaBaseArm_capsOK {S : Setup} {b : QueryBudget} {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (sym : CapsSym)
    (hSkel : primCompCapsRaw (m5CapBaseWrap step) =
      sym.inst (M5CapTag.eval S b (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro))
    (hok : sym.okB false false = true) :
    compCapsOK (m5Kmax b) (cpaM5N0 S b)
      (liftPrimToHmC (shadowArmC (sh := shA) (Γ := [(authCodec S).Q]) (cpaM5BaseArmC step))) := by
  rw [liftPrimToHmC_shadowArmC]
  refine compCapsOK_shadowArmC _ ?_
  dsimp only [cpaM5BaseArmC, liftPrimToHmC]
  rw [liftPrimToHmC_liftM5Comp1_tlAuthPrim]
  refine ⟨compCapsOK_liftM5PrimChal1_tlPrfHmac (m5CapBaseWrap step) _ (exprCapsOK_of_noLoops _ rfl)
    (hSkel ▸ sym.inst_okP false false (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      (cpaM5N0_pos S b) hok), exprCapsOK_of_noLoops _ rfl⟩

theorem m5CpaCanon_capsOK {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuIntSide S b w n) :
    let F := AuthKindFuels.ofBudget S b
    let K := m5Kmax b
    let N := cpaM5N0 S b
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindInitHC S b))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC cpaM5KindChDoneHC)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindResumeHC S))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5KindFinishHC S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm1 S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm2 S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm3 S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm4 S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm5Pre S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm6Pre S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm5Post S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm6Post S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm7 S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm8 S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm9 S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm10 S F))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm11 S))) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (liftPrimToHmC (cpaM5Arm12 S))) := by
  intro F K N
  have hAvl := avlHeightCap_K_cap_le_400 hSide
  have h1K : 1 ≤ K := le_trans (by decide : 1 ≤ 400) (le_max_left 400 _)
  have hAvlK : avlHeightCap F.K_cap ≤ K := le_trans hAvl (le_max_left 400 _)
  obtain ⟨hb1, hb2, hb3, hb4, hb12⟩ := capSymBase_okB
  obtain ⟨hcI, hcCD, hcRes, hcFin, hc5p, hc6p, hc5q, hc6q, hc7, hc8⟩ := capSymCpa_okB
  have hZero : ∀ {Γ t} (e : Expr pqAtomicOps Γ t),
      Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps.noLoopsE e = true →
      exprCapsOK K e := fun e h => exprCapsOK_of_noLoops e h
  have hInit : compCapsOK K N (liftPrimToHmC (cpaM5KindInitHC S b)) := by
    dsimp only [cpaM5KindInitHC, shadowInitC, cpaM5KindInitC, liftPrimToHmC]
    rw [liftPrimToHmC_liftM5Comp1_tlAuthPrim]
    refine ⟨⟨compCapsOK_liftM5PrimChal1_tlPrfHmac _ _ (hZero _ rfl)
        (capSkel_cpaInit S b F.K_on F.K_ro ▸
          capSymCpaInit.inst_okP false true (fun h => Bool.noConfusion h)
            (fun _ => m5CpaIdx_le S b) (cpaM5N0_pos S b) hcI),
        hZero _ rfl⟩, hZero _ rfl⟩
  have hCD : compCapsOK K N (liftPrimToHmC cpaM5KindChDoneHC) := by
    dsimp only [cpaM5KindChDoneHC]
    refine (congrArg (compCapsOK K N) (liftPrimToHmC_shadowFstC _)).mpr ?_
    refine compCapsOK_shadowFstC _ ?_
    dsimp only [cpaM5KindChDoneC]
    refine (congrArg (compCapsOK K N) (liftPrimToHmC_liftM5Comp1_tlAuthPrim _ _)).mpr ?_
    exact compCapsOK_liftM5PrimChal1_tlPrfHmac _ _ (hZero _ rfl)
      (capSkel_cpaChDone S b F.K_on F.K_ro ▸
        capSymCpaChDone.inst_okP false false (fun h => Bool.noConfusion h)
          (fun h => Bool.noConfusion h) (cpaM5N0_pos S b) hcCD)
  have hRes : compCapsOK K N (liftPrimToHmC (cpaM5KindResumeHC S)) := by
    dsimp only [cpaM5KindResumeHC, liftPrimToHmC]
    exact ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_liftM5Comp1_tlAuthPrim _ _)).mpr
      (compCapsOK_liftM5PrimChal1_tlPrfHmac _ _ (hZero _ rfl)
        (capSkel_cpaResume S b F.K_on F.K_ro ▸
          capSymCpaResume.inst_okP false false (fun h => Bool.noConfusion h)
            (fun h => Bool.noConfusion h) (cpaM5N0_pos S b) hcRes)), hZero _ rfl⟩
  have hFin : compCapsOK K N (liftPrimToHmC (cpaM5KindFinishHC S F)) := by
    dsimp only [cpaM5KindFinishHC]
    refine (congrArg (compCapsOK K N) (liftPrimToHmC_shadowFstC _)).mpr ?_
    refine compCapsOK_shadowFstC _ ?_
    dsimp only [cpaM5KindFinishC]
    refine (congrArg (compCapsOK K N) (liftPrimToHmC_liftM5Comp1_tlAuthPrim _ _)).mpr ?_
    exact compCapsOK_liftM5PrimChal1_tlPrfHmac _ _ (hZero _ rfl)
      (capSkel_cpaFin S b F.K_on F.K_ro ▸
        capSymCpaFin.inst_okP false false (fun h => Bool.noConfusion h)
          (fun h => Bool.noConfusion h) (cpaM5N0_pos S b) hcFin)
  have hArm5Pre : compCapsOK K N (liftPrimToHmC (cpaM5Arm5Pre S F)) := by
    dsimp only [cpaM5Arm5Pre, cpaM5SendPreArmHC, liftPrimToHmC]
    exact ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_liftM5Comp1_tlAuthPrim _ _)).mpr
      (compCapsOK_liftM5PrimChal1_tlPrfHmac _ _ (hZero _ rfl)
        (capSkel_cpaSendPreT S b F.K_on F.K_ro ▸
          capSymCpaSendPreT.inst_okP false false (fun h => Bool.noConfusion h)
            (fun h => Bool.noConfusion h) (cpaM5N0_pos S b) hc5p)),
      ⟨hZero _ rfl, ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_syncM5ShadowRespC _ _ _)).mpr
        (compCapsOK_syncM5ShadowRespC h1K hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl)),
        hZero _ rfl⟩, hZero _ rfl⟩⟩
  have hArm6Pre : compCapsOK K N (liftPrimToHmC (cpaM5Arm6Pre S F)) := by
    dsimp only [cpaM5Arm6Pre, cpaM5SendPreArmHC, liftPrimToHmC]
    exact ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_liftM5Comp1_tlAuthPrim _ _)).mpr
      (compCapsOK_liftM5PrimChal1_tlPrfHmac _ _ (hZero _ rfl)
        (capSkel_cpaSendPreF S b F.K_on F.K_ro ▸
          capSymCpaSendPreF.inst_okP false false (fun h => Bool.noConfusion h)
            (fun h => Bool.noConfusion h) (cpaM5N0_pos S b) hc6p)),
      ⟨hZero _ rfl, ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_syncM5ShadowRespC _ _ _)).mpr
        (compCapsOK_syncM5ShadowRespC h1K hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl)),
        hZero _ rfl⟩, hZero _ rfl⟩⟩
  have hArm5Post : compCapsOK K N (liftPrimToHmC (cpaM5Arm5Post S F)) := by
    dsimp only [cpaM5Arm5Post, cpaM5SendPostArmHC]
    refine (congrArg (compCapsOK K N) (liftPrimToHmC_shadowBindC _ _)).mpr ?_
    refine compCapsOK_shadowBindC _ _ ?_ ?_
    · refine (congrArg (compCapsOK K N) (liftPrimToHmC_liftM5Comp1_tlAuthPrim _ _)).mpr ?_
      exact compCapsOK_liftM5PrimChal1_tlPrfHmac _ _ (hZero _ rfl)
        (capSkel_cpaSendPostT S b F.K_on F.K_ro ▸
          capSymCpaSendPostT.inst_okP false false (fun h => Bool.noConfusion h)
            (fun h => Bool.noConfusion h) (cpaM5N0_pos S b) hc5q)
    · dsimp only [liftPrimToHmC]
      exact ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_syncM5ShadowRespC _ _ _)).mpr
        (compCapsOK_syncM5ShadowRespC h1K hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl)), hZero _ rfl⟩
  have hArm6Post : compCapsOK K N (liftPrimToHmC (cpaM5Arm6Post S F)) := by
    dsimp only [cpaM5Arm6Post, cpaM5SendPostArmHC]
    refine (congrArg (compCapsOK K N) (liftPrimToHmC_shadowBindC _ _)).mpr ?_
    refine compCapsOK_shadowBindC _ _ ?_ ?_
    · refine (congrArg (compCapsOK K N) (liftPrimToHmC_liftM5Comp1_tlAuthPrim _ _)).mpr ?_
      exact compCapsOK_liftM5PrimChal1_tlPrfHmac _ _ (hZero _ rfl)
        (capSkel_cpaSendPostF S b F.K_on F.K_ro ▸
          capSymCpaSendPostF.inst_okP false false (fun h => Bool.noConfusion h)
            (fun h => Bool.noConfusion h) (cpaM5N0_pos S b) hc6q)
    · dsimp only [liftPrimToHmC]
      exact ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_syncM5ShadowRespC _ _ _)).mpr
        (compCapsOK_syncM5ShadowRespC h1K hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl)), hZero _ rfl⟩
  have hArm7 : compCapsOK K N (liftPrimToHmC (cpaM5Arm7 S F)) := by
    dsimp only [cpaM5Arm7, cpaM5RecvArmHC]
    refine (congrArg (compCapsOK K N) (liftPrimToHmC_shadowBindC _ _)).mpr ?_
    refine compCapsOK_shadowBindC _ _ ?_ ?_
    · dsimp only [liftPrimToHmC]
      exact ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_liftM5Comp1_tlAuthPrim _ _)).mpr
        (compCapsOK_liftM5PrimChal1_tlPrfHmac _ _ (hZero _ rfl)
          (capSkel_cpaRecvT S b F.K_on F.K_ro ▸
            capSymCpaRecvT.inst_okP false false (fun h => Bool.noConfusion h)
              (fun h => Bool.noConfusion h) (cpaM5N0_pos S b) hc7)), hZero _ rfl⟩
    · dsimp only [liftPrimToHmC]
      exact ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_syncM5ShadowRespC _ _ _)).mpr
        (compCapsOK_syncM5ShadowRespC h1K hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl)), hZero _ rfl⟩
  have hArm8 : compCapsOK K N (liftPrimToHmC (cpaM5Arm8 S F)) := by
    dsimp only [cpaM5Arm8, cpaM5RecvArmHC]
    refine (congrArg (compCapsOK K N) (liftPrimToHmC_shadowBindC _ _)).mpr ?_
    refine compCapsOK_shadowBindC _ _ ?_ ?_
    · dsimp only [liftPrimToHmC]
      exact ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_liftM5Comp1_tlAuthPrim _ _)).mpr
        (compCapsOK_liftM5PrimChal1_tlPrfHmac _ _ (hZero _ rfl)
          (capSkel_cpaRecvF S b F.K_on F.K_ro ▸
            capSymCpaRecvF.inst_okP false false (fun h => Bool.noConfusion h)
              (fun h => Bool.noConfusion h) (cpaM5N0_pos S b) hc8)), hZero _ rfl⟩
    · dsimp only [liftPrimToHmC]
      exact ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_syncM5ShadowRespC _ _ _)).mpr
        (compCapsOK_syncM5ShadowRespC h1K hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl)), hZero _ rfl⟩
  have hArm9 : compCapsOK K N (liftPrimToHmC (cpaM5Arm9 S F)) := by
    dsimp only [cpaM5Arm9]
    refine (congrArg (compCapsOK K N) (liftPrimToHmC_shadowArmC _)).mpr ?_
    refine compCapsOK_shadowArmC _ ?_
    dsimp only [cpaM5RoArmC, liftPrimToHmC]
    exact ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_roM5ShadowArmC _ _ _)).mpr
      (compCapsOK_roM5ShadowArmC hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl)), hZero _ rfl⟩
  have hArm10 : compCapsOK K N (liftPrimToHmC (cpaM5Arm10 S F)) := by
    dsimp only [cpaM5Arm10]
    refine (congrArg (compCapsOK K N) (liftPrimToHmC_shadowArmC _)).mpr ?_
    refine compCapsOK_shadowArmC _ ?_
    dsimp only [cpaM5RoRootArmC, liftPrimToHmC]
    exact ⟨(congrArg (compCapsOK K N) (liftPrimToHmC_roRootM5ShadowArmC _ _ _)).mpr
      (compCapsOK_roRootM5ShadowArmC hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl)), hZero _ rfl⟩
  have hArm11 : compCapsOK K N (liftPrimToHmC (cpaM5Arm11 S)) := ⟨hZero _ rfl, trivial⟩
  exact ⟨compCapsOK_canonPrfHmacC tightWidths _ hInit,
    compCapsOK_canonPrfHmacC tightWidths _ hCD,
    compCapsOK_canonPrfHmacC tightWidths _ hRes,
    compCapsOK_canonPrfHmacC tightWidths _ hFin,
    compCapsOK_canonPrfHmacC tightWidths _ (m5CpaBaseArm_capsOK _ capSymBase1 (capSkel_m5Base1 S b F.K_on F.K_ro) hb1),
    compCapsOK_canonPrfHmacC tightWidths _ (m5CpaBaseArm_capsOK _ capSymBase2 (capSkel_m5Base2 S b F.K_on F.K_ro) hb2),
    compCapsOK_canonPrfHmacC tightWidths _ (m5CpaBaseArm_capsOK _ capSymBase3 (capSkel_m5Base3 S b F.K_on F.K_ro) hb3),
    compCapsOK_canonPrfHmacC tightWidths _ (m5CpaBaseArm_capsOK _ capSymBase4 (capSkel_m5Base4 S b F.K_on F.K_ro) hb4),
    compCapsOK_canonPrfHmacC tightWidths _ hArm5Pre,
    compCapsOK_canonPrfHmacC tightWidths _ hArm6Pre,
    compCapsOK_canonPrfHmacC tightWidths _ hArm5Post,
    compCapsOK_canonPrfHmacC tightWidths _ hArm6Post,
    compCapsOK_canonPrfHmacC tightWidths _ hArm7,
    compCapsOK_canonPrfHmacC tightWidths _ hArm8,
    compCapsOK_canonPrfHmacC tightWidths _ hArm9,
    compCapsOK_canonPrfHmacC tightWidths _ hArm10,
    compCapsOK_canonPrfHmacC tightWidths _ hArm11,
    compCapsOK_canonPrfHmacC tightWidths _ (m5CpaBaseArm_capsOK _ capSymBase12 (capSkel_m5Base12 S b F.K_on F.K_ro) hb12)⟩

/-! ## §3. `NoDhSecretsAuth` for `handlePre`, `resume`, and `handlePost` -/

private theorem compNoDhB_cpaM5WrapInlH {a : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {m : Comp pqAtomicOps pqAuthPrimIface (a :: m5CpaShadowStHTy :: Γ)
      (.prod _ m5CpaShadowStHTy)}
    (hm : compNoDhB m = true) :
    compNoDhB (cpaM5WrapInlH m) = true := by
  simp [cpaM5WrapInlH, compNoDhB, exprNoDhB, _root_.ReductionDsl.Expr.v0, hm]

private theorem isDhSecretsTy_prod_of_left_not_pb32 {a b : Ty pqAtomicSig}
    (ha : Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isPB32ListTy a = false) :
    Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isDhSecretsTy (.prod a b) = false := by
  cases b with
  | prod b1 b2 =>
    cases b2 with
    | prod c1 c2 =>
      simp [Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isDhSecretsTy, ha]
    | _ => rfl
  | _ => rfl

private theorem isPB32ListTy_embed_authM5 :
    Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isPB32ListTy (embedTy authM5StateTy) = false := rfl

private theorem compNoDhB_cpaM5Arm_base {S : Setup} {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (hstep : AuthM5WIntDynCaps.legacyCompNoDhB (m5CapBaseWrap step) = true) :
    compNoDhB (shadowArmC (sh := shA) (Γ := [(authCodec S).Q]) (cpaM5BaseArmC step)) = true := by
  refine compNoDhB_shadowArmC _ rfl rfl ?_
  dsimp only [cpaM5BaseArmC, compNoDhB]
  exact (Bool.and_eq_true _ _).mpr
    ⟨compNoDhB_liftM5Comp1_tlAuthPrim _ _
      (by simp [exprNoDhB, isDhSecretsTy_prod_of_left_not_pb32 isPB32ListTy_embed_authM5,
        _root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.v1]) hstep,
      by as_aux_lemma => kernel_rfl⟩

private theorem compNoDhB_cpaM5RecvArmHC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compNoDhB (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
  dsimp only [compNoDhB]
  exact (Bool.and_eq_true _ _).mpr
    ⟨compNoDhB_liftM5Comp1_tlAuthPrim _ _
      (by simp [exprNoDhB, Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isDhSecretsTy,
        Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isPB32ListTy, embedTy,
        _root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.v1, _root_.ReductionDsl.Expr.v2])
      (by cases opk <;> (as_aux_lemma => kernel_rfl)),
      by simp [exprNoDhB, Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isDhSecretsTy,
        _root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.v3]⟩

private theorem compNoDhB_cpaM5SendPreArmHC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compNoDhB (cpaM5SendPreArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  dsimp only [cpaM5SendPreArmHC, compNoDhB]
  exact (Bool.and_eq_true _ _).mpr
    ⟨compNoDhB_liftM5Comp1_tlAuthPrim _ _
      (by simp [exprNoDhB, Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isDhSecretsTy,
        Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isPB32ListTy, embedTy,
        _root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.v1])
      (by cases opk <;> (as_aux_lemma => kernel_rfl)),
     by as_aux_lemma => kernel_rfl⟩

private theorem compNoDhB_cpaM5SendPostArmHC (S : Setup) (F : AuthKindFuels) (opk : Bool) :
    compNoDhB (cpaM5SendPostArmHC S F opk (Γ := [(authCodec S).Q])) = true := by
  refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
  exact compNoDhB_liftM5Comp1_tlAuthPrim _ _
    (by simp [exprNoDhB, Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isDhSecretsTy,
      Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isPB32ListTy, embedTy,
      _root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.v1, _root_.ReductionDsl.Expr.v2])
    (by cases opk <;> (as_aux_lemma => kernel_rfl))

private theorem m5CpaH_noDh_handlePre (S : Setup) (b : QueryBudget) :
    compNoDhB (aeadCpaM5_1KeyKindProgH S b).handlePre = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC]
  refine compNoDhB_dispatchAuthQ rfl
    (compNoDhB_cpaM5WrapInlH (compNoDhB_cpaM5Arm_base _ (by as_aux_lemma => kernel_rfl)))
    (compNoDhB_cpaM5WrapInlH (compNoDhB_cpaM5Arm_base _ (by as_aux_lemma => kernel_rfl)))
    (compNoDhB_cpaM5WrapInlH (compNoDhB_cpaM5Arm_base _ (by as_aux_lemma => kernel_rfl)))
    (compNoDhB_cpaM5WrapInlH (compNoDhB_cpaM5Arm_base _ (by as_aux_lemma => kernel_rfl)))
    (compNoDhB_cpaM5SendPreArmHC S _ true)
    (compNoDhB_cpaM5SendPreArmHC S _ false)
    (compNoDhB_cpaM5WrapInlH (compNoDhB_cpaM5RecvArmHC S _ true))
    (compNoDhB_cpaM5WrapInlH (compNoDhB_cpaM5RecvArmHC S _ false))
    (compNoDhB_cpaM5WrapInlH (compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl)))
    (compNoDhB_cpaM5WrapInlH (compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl)))
    rfl
    (compNoDhB_cpaM5WrapInlH (compNoDhB_cpaM5Arm_base _ (by as_aux_lemma => kernel_rfl)))

private theorem m5CpaH_noDh_resume (S : Setup) (b : QueryBudget) :
    compNoDhB (aeadCpaM5_1KeyKindProgH S b).resume = true := by
  dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindResumeHC, compNoDhB]
  exact (Bool.and_eq_true _ _).mpr
    ⟨compNoDhB_liftM5Comp1_tlAuthPrim _ _
      (by simp [exprNoDhB, Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isDhSecretsTy,
        Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets.isPB32ListTy, embedTy,
        _root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.v1, _root_.ReductionDsl.Expr.v2])
      (by as_aux_lemma => kernel_rfl),
     by as_aux_lemma => kernel_rfl⟩

private theorem m5CpaH_noDh_handlePost (S : Setup) (b : QueryBudget) :
    compNoDhB (aeadCpaM5_1KeyKindProgH S b).handlePost = true := by
  simp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC]
  refine compNoDhB_dispatchAuthQ rfl
    (compNoDhB_cpaM5Arm_base _ (by as_aux_lemma => kernel_rfl))
    (compNoDhB_cpaM5Arm_base _ (by as_aux_lemma => kernel_rfl))
    (compNoDhB_cpaM5Arm_base _ (by as_aux_lemma => kernel_rfl))
    (compNoDhB_cpaM5Arm_base _ (by as_aux_lemma => kernel_rfl))
    (compNoDhB_cpaM5SendPostArmHC S _ true)
    (compNoDhB_cpaM5SendPostArmHC S _ false)
    (compNoDhB_cpaM5RecvArmHC S _ true)
    (compNoDhB_cpaM5RecvArmHC S _ false)
    (compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl))
    (compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl))
    rfl
    (compNoDhB_cpaM5Arm_base _ (by as_aux_lemma => kernel_rfl))

private theorem authPrim_cod_noDh (g : pqAuthPrimIface.Tag) :
    containsDhSecretsB (pqAuthPrimIface.cod g) = false := by
  rcases g with t | t <;> cases t <;> rfl

private theorem gsupp_canonAuthPrimC_primWorstAns {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hIn : QueriesIn (AuthPTagInRange tightWidths) c)
    (ρ : _root_.ReductionDsl.Env Γ) (v : t.denote)
    (hv : v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval (canonAuthPrimC tightWidths c) ρ)) :
    v ∈ gsupp pqAuthPrimIface primWorstAns (wireEval c ρ) := by
  have hdeq : ∀ s x, EvalDistEq (pqAuthPrimIface.smp.samp s x) (pqAuthPrimIface.smp.samp s x) :=
    fun _ _ => EvalDistEq.refl _
  have hvRe : v ∈ gsupp (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI pqAuthPrimIface
        pqAuthPrimIface.smp.samp)
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge pqAuthPrimIface.smp.samp)
        (auAuthPrimCapG authAnsCap))
      (wireEval (Computational.Proofs.WordRAM.Compile.ReSamp.reSampC pqAuthPrimIface.smp.samp
        (canonAuthPrimC tightWidths c)) ρ) := by
    rw [Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK.nativeAnsAG_reSamp_eq]
    exact (gsupp_reSampC_eq_of_deq pqAuthPrimIface.smp.samp hdeq primWorstAns
      (canonAuthPrimC tightWidths c) ρ).superset hv
  exact gsupp_canonAuthPrimReSamp_subset pqAuthPrimIface.smp.samp (fun _ _ _ h => h) tightWidths
    (auAuthPrimCapG authAnsCap)
    (fun t0 => by rcases t0 with t1 | t1 <;> cases t1 <;> exact le_rfl)
    c hIn ρ hvRe

private theorem containsDhSecretsB_cpaShadowSt : containsDhSecretsB m5CpaShadowStHTy = false := by
  as_aux_lemma => kernel_rfl

private theorem containsDhSecretsB_cpaPayload : containsDhSecretsB m5CpaPayloadAtomTy = false := by
  as_aux_lemma => kernel_rfl

private theorem containsDhSecretsB_authQ (S : Setup) :
    containsDhSecretsB (authCodec S).Q = false := by
  as_aux_lemma => kernel_rfl

private theorem containsDhSecretsB_optPB :
    containsDhSecretsB (Ty.opt (_root_.ReductionDsl.PB authMaxWireLen)) = false := rfl

section NoDhExports

attribute [local irreducible] cpaM5KindHandlePreHC cpaM5KindResumeHC cpaM5KindHandlePostHC

theorem m5CpaHandlePre_noDhSecrets (S : Setup) (b : QueryBudget)
    (s : m5CpaShadowStHTy.denote) (q : (authCodec S).Q.denote)
    (v : m5CpaPreAtomHTy.denote)
    (hv : v ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre)
        (.cons s (.cons q .nil)))) :
    ∀ r s', v = .inl (r, s') → NoDhSecretsAuth r := by
  rintro r s' rfl
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ containsDhSecretsB_cpaShadowSt s,
     avoidsDhSecrets_of_not_contains _ (containsDhSecretsB_authQ S) q, trivial⟩
  have hv0 := gsupp_canonAuthPrimC_primWorstAns (aeadCpaM5_1KeyKindProgH S b).handlePre
    (cpaM5H_inRange S b).handlePre (.cons s (.cons q .nil)) (.inl (r, s')) hv
  have hAv := compNoDhB_sound
    (fun s0 => by cases s0 with | bool => rfl | index _ => rfl | base bs => cases bs <;> rfl)
    authPrim_cod_noDh primWorstAns (aeadCpaM5_1KeyKindProgH S b).handlePre
    (.cons s (.cons q .nil)) hEnv (m5CpaH_noDh_handlePre S b) (.inl (r, s')) hv0
  exact noDhSecretsAuth_of_avoidsDh r hAv.2.1

theorem m5CpaResume_noDhSecrets (S : Setup) (b : QueryBudget)
    (s : m5CpaShadowStHTy.denote) (pay : m5CpaPayloadAtomTy.denote)
    (y : (Ty.opt (_root_.ReductionDsl.PB authMaxWireLen)).denote)
    (v : (authCodec S).R.denote × m5CpaShadowStHTy.denote)
    (hv : v ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).resume)
        (.cons s (.cons pay (.cons y .nil))))) :
    NoDhSecretsAuth v.1 := by
  have hEnv : EnvAvoidsDh (.cons s (.cons pay (.cons y .nil))) :=
    ⟨avoidsDhSecrets_of_not_contains _ containsDhSecretsB_cpaShadowSt s,
     avoidsDhSecrets_of_not_contains _ containsDhSecretsB_cpaPayload pay,
     avoidsDhSecrets_of_not_contains _ containsDhSecretsB_optPB y, trivial⟩
  have hv0 := gsupp_canonAuthPrimC_primWorstAns (aeadCpaM5_1KeyKindProgH S b).resume
    (cpaM5H_inRange S b).resume (.cons s (.cons pay (.cons y .nil))) v hv
  have hAv := compNoDhB_sound
    (fun s0 => by cases s0 with | bool => rfl | index _ => rfl | base bs => cases bs <;> rfl)
    authPrim_cod_noDh primWorstAns (aeadCpaM5_1KeyKindProgH S b).resume
    (.cons s (.cons pay (.cons y .nil))) hEnv (m5CpaH_noDh_resume S b) v hv0
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

theorem m5CpaHandlePost_noDhSecrets (S : Setup) (b : QueryBudget)
    (s : m5CpaShadowStHTy.denote) (q : (authCodec S).Q.denote)
    (v : (authCodec S).R.denote × m5CpaShadowStHTy.denote)
    (hv : v ∈ gsupp pqAuthPrimIface primWorstAns
      (wireEval (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost)
        (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ containsDhSecretsB_cpaShadowSt s,
     avoidsDhSecrets_of_not_contains _ (containsDhSecretsB_authQ S) q, trivial⟩
  have hv0 := gsupp_canonAuthPrimC_primWorstAns (aeadCpaM5_1KeyKindProgH S b).handlePost
    (cpaM5H_inRange S b).handlePost (.cons s (.cons q .nil)) v hv
  have hAv := compNoDhB_sound
    (fun s0 => by cases s0 with | bool => rfl | index _ => rfl | base bs => cases bs <;> rfl)
    authPrim_cod_noDh primWorstAns (aeadCpaM5_1KeyKindProgH S b).handlePost
    (.cons s (.cons q .nil)) hEnv (m5CpaH_noDh_handlePost S b) v hv0
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

end NoDhExports

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynCaps
