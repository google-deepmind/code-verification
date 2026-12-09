/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Shared Audit-M5 `CapsSym` / `compCapsOK` & `compNoDhB` Certificates (`AuthM5WIntDynCaps`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Exports:
1. Symbolic `M5CapTag` / `CapsRaw` / `CapsSym` checkers for `compCapsOK` across `pqxdhOps`
   (lifted via `tlPrfHmac` and `tlAuthPrim`) plus AVL shadow arm/sync `compCapsOK` lemmas — reused
   by both `AuthM5WIntDynGlue` and `AuthM5WCpaReach`;
2. `m5IntCanon_capsOK` covering `prfHmacM5_1KeyKindProgH.{init, finish}` and all 12 canonicalized
   `handle` arms;
3. Shared `compNoDhB` transfer lemmas (`compNoDhB_liftM5Comp1_tlPrfHmac`,
   `compNoDhB_liftM5Comp1_tlAuthPrim`, `compNoDhB_syncM5ShadowRespC`, etc.) and
   `m5IntHandle_noDhSecrets`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps

open OracleSpec
open _root_.ReductionDsl (B Comp Expr Iface Ops Sig Ty Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (PSamp pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT ahsBase ahsUpd asRoCache asRootRoCache
  letV liftPrimComp stUpd)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aiPrfHmac castLegacySamp compRename
  embedTy exprRename mapComp mapExpr mapOpExpr mapSamp tlAuthPrim tlPrfHmac)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap
  avlInsertAtPathC avlPathItemTy avlRebalanceStepE avlSearchB192C avlSearchPair32C avlTy
  joinHeightE maxNatE mkShapeNodeE nodeHeightE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aDrKeyAtomicE aRootKdfAtomicE dispatchAuthQ emptyRoBothAvlE liftExpr1 liftExpr2 roAvlTy
  roBothAvlTy roListAtomicTy roRootAvlTy roRootListAtomicTy roRootShadowStepC roShadowStepC
  syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5ShadowStTy authM5StateTy liftM5Comp1 liftM5PrimChal1 m5CorruptB m5GenOpkB
  m5GenSpkB m5Hyb m5InitPrin1KeyB m5RegisterB m5RoCacheE m5RootRoCacheE m5SetRoCacheE
  m5SetRootRoCacheE m5Upd roM5ShadowArmC roRootM5ShadowArmC syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (addNonB2IfSBAtomicE
  intArmMA intArmMB intArmMS m5IntBaseArmC m5IntFinishLegC m5IntInitLegC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (intShadowStHTy
  m5IntRecvArmHC m5IntRecvHC m5IntSendArmHC m5IntSendHC prfHmacM5FinishHC prfHmacM5HandleHC
  prfHmacM5InitHC prfHmacM5_1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats (intM5H_inRange)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh avoidsDhSecrets_of_not_contains
  compNoDhB compNoDhB_rename compNoDhB_sound containsDhSecretsB exprNoDhB exprNoDhB_rename
  isDhSecretsTy isPB32ListTy)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach (intM5N0 m5IntArm1 m5IntArm10
  m5IntArm11 m5IntArm12 m5IntArm2 m5IntArm3 m5IntArm4 m5IntArm5 m5IntArm6 m5IntArm7 m5IntArm8
  m5IntArm9 m5Kmax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach (gsupp_canonPrfHmacC_nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps (hmWorstAns noLoopsE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (compCapsOK exprCapsOK
  sampCapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (compCapsOK_canonPrfHmacC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuIntSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)

/-! ## §1. Symbolic `M5CapTag` / `CapsRaw` / `CapsSym` Infrastructure for `compCapsOK` -/

theorem exprCapsOK_of_noLoops {K_max : Nat} {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) (h : noLoopsE e = true) :
    exprCapsOK K_max e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb =>
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h; exact ⟨iha h1, ihb h2⟩
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
      obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
      exact ⟨ihc h1, iha h2, ihb h3⟩
  | appendL _ _ _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
      exact Bool.noConfusion h

theorem exprCapsOK_exprRename {K_max : Nat} {Γ Δ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (f : ∀ {x}, Var Γ x → Var Δ x) (e : Expr pqAtomicOps Γ t) :
    exprCapsOK K_max (exprRename f e) ↔ exprCapsOK K_max e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih | tconst _ ih => exact ih f
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb =>
      exact and_congr (iha f) (ihb f)
  | letE _ _ iha ihb => exact and_congr (iha f) (ihb _)
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
      exact and_congr (ihc f) (and_congr (iha f) (ihb f))
  | caseOpt _ _ _ ihc iha ihb => exact and_congr (ihc f) (and_congr (iha f) (ihb _))
  | caseSum _ _ _ ihc iha ihb => exact and_congr (ihc f) (and_congr (iha _) (ihb _))
  | appendL _ _ _ iha ihb => exact and_congr Iff.rfl (and_congr (iha f) (ihb f))
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      exact and_congr Iff.rfl (and_congr (iha f) (ihb _))
  | foldrB _ _ _ _ ihl ihz ihf =>
      exact and_congr Iff.rfl (and_congr (ihl f) (and_congr (ihz f) (ihf _)))

theorem compCapsOK_compRename {K_max N0 : Nat} {Γ Δ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (f : ∀ {x}, Var Γ x → Var Δ x)
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    compCapsOK K_max N0 (compRename f c) ↔ compCapsOK K_max N0 c := by
  induction c generalizing Δ with
  | ret e | query _ e => exact exprCapsOK_exprRename f e
  | sample _ e => exact and_congr Iff.rfl (exprCapsOK_exprRename f e)
  | bind _ _ ihc ihk => exact and_congr (ihc f) (ihk _)
  | ite b _ _ ihc ihd => exact and_congr (exprCapsOK_exprRename f b) (and_congr (ihc f) (ihd f))
  | caseOpt b _ _ ihc ihd => exact and_congr (exprCapsOK_exprRename f b) (and_congr (ihc f) (ihd _))
  | caseSum b _ _ ihc ihd => exact and_congr (exprCapsOK_exprRename f b) (and_congr (ihc _) (ihd _))
  | iter _ e _ ih => exact and_congr Iff.rfl (and_congr (exprCapsOK_exprRename f e) (ih _))
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      exact and_congr Iff.rfl (and_congr (exprCapsOK_exprRename f l) (ih _))
  | consumeFirstM _ l _ mk ih =>
      exact and_congr Iff.rfl (and_congr (exprCapsOK_exprRename f l)
        (and_congr (ih _) (exprCapsOK_exprRename _ mk)))
  | foldM _ l z _ ih =>
      exact and_congr Iff.rfl (and_congr (exprCapsOK_exprRename f l)
        (and_congr (exprCapsOK_exprRename f z) (ih _)))

inductive M5CapTag where
  | const (n : Nat)
  | kon | kro | kdh | kdh4 | ksess | kintM | kcpaM

@[expose] def M5CapTag.eval (S : Setup) (b : QueryBudget) (kOn kRo : Nat) : M5CapTag → Nat
  | .const n => n
  | .kon => kOn
  | .kro => kRo
  | .kdh => min kOn S.N_dh
  | .kdh4 => 4 * min kOn S.N_dh
  | .ksess => min kOn S.N_sess_tot
  | .kintM => intArmMA S b + intArmMS S b + intArmMB S b
  | .kcpaM => min b.q_total S.N_send_tot

inductive CapsRaw where
  | ok
  | k (n : Nat)
  | it (n : Nat)
  | idx (n : Nat)
  | join (a b : CapsRaw)

inductive CapsSym where
  | ok
  | k (t : M5CapTag)
  | it (t : M5CapTag)
  | idx (t : M5CapTag)
  | join (a b : CapsSym)

@[expose] def CapsRaw.okP (K_max N0 : Nat) : CapsRaw → Prop
  | .ok => True
  | .k n => n ≤ K_max
  | .it n => n ≤ 400
  | .idx n => n ≤ 2 * N0
  | .join a b => a.okP K_max N0 ∧ b.okP K_max N0

@[expose] def CapsRaw.tag (f : Nat → M5CapTag) : CapsRaw → CapsSym
  | .ok => .ok
  | .k n => .k (f n)
  | .it n => .it (f n)
  | .idx n => .idx (f n)
  | .join a b => .join (a.tag f) (b.tag f)

@[expose] def CapsSym.inst (ev : M5CapTag → Nat) : CapsSym → CapsRaw
  | .ok => .ok
  | .k t => .k (ev t)
  | .it t => .it (ev t)
  | .idx t => .idx (ev t)
  | .join a b => .join (a.inst ev) (b.inst ev)

@[expose] def M5CapTag.isLoopOK : M5CapTag → Bool
  | .const n => Nat.ble n 400
  | .kon | .kro | .kdh | .kdh4 | .ksess => true
  | .kintM | .kcpaM => false

@[expose] def M5CapTag.isIterOK : M5CapTag → Bool
  | .const n => Nat.ble n 400
  | _ => false

@[expose] def M5CapTag.isIdxOK (allowIntIdx allowCpaIdx : Bool) : M5CapTag → Bool
  | .const n => Nat.ble n 2
  | .kintM => allowIntIdx
  | .kcpaM => allowCpaIdx
  | _ => false

@[expose] def CapsSym.okB (allowIntIdx allowCpaIdx : Bool) : CapsSym → Bool
  | .ok => true
  | .k t => t.isLoopOK
  | .it t => t.isIterOK
  | .idx t => t.isIdxOK allowIntIdx allowCpaIdx
  | .join a b => a.okB allowIntIdx allowCpaIdx && b.okB allowIntIdx allowCpaIdx

theorem CapsSym.inst_okP {S : Setup} {b : QueryBudget} {N0 : Nat}
    (allowIntIdx allowCpaIdx : Bool)
    (hInt : allowIntIdx = true → intArmMA S b + intArmMS S b + intArmMB S b ≤ 2 * N0)
    (hCpa : allowCpaIdx = true → min b.q_total S.N_send_tot ≤ 2 * N0)
    (hN0 : 1 ≤ N0)
    (sym : CapsSym) (hok : sym.okB allowIntIdx allowCpaIdx = true) :
    let F := AuthKindFuels.ofBudget S b
    (sym.inst (M5CapTag.eval S b F.K_on F.K_ro)).okP (m5Kmax b) N0 := by
  intro F
  have hKon : F.K_on ≤ b.q_total := by
    dsimp only [F, AuthKindFuels.ofBudget]; exact Nat.min_le_left _ _
  have hKro : F.K_ro ≤ b.q_total := by
    dsimp only [F, AuthKindFuels.ofBudget]; exact Nat.min_le_left _ _
  induction sym with
  | ok => trivial
  | k t =>
    cases t with
    | const n =>
      dsimp only [CapsSym.okB, M5CapTag.isLoopOK] at hok
      rw [Nat.ble_eq] at hok
      dsimp only [CapsSym.inst, CapsRaw.okP, M5CapTag.eval, m5Kmax]; omega
    | kon => dsimp only [CapsSym.inst, CapsRaw.okP, M5CapTag.eval, m5Kmax]; omega
    | kro => dsimp only [CapsSym.inst, CapsRaw.okP, M5CapTag.eval, m5Kmax]; omega
    | kdh =>
      have : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
      dsimp only [CapsSym.inst, CapsRaw.okP, M5CapTag.eval, m5Kmax]; omega
    | kdh4 =>
      have : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
      dsimp only [CapsSym.inst, CapsRaw.okP, M5CapTag.eval, m5Kmax]; omega
    | ksess =>
      have : min F.K_on S.N_sess_tot ≤ F.K_on := Nat.min_le_left _ _
      dsimp only [CapsSym.inst, CapsRaw.okP, M5CapTag.eval, m5Kmax]; omega
    | kintM | kcpaM => exact Bool.noConfusion hok
  | it t =>
    cases t with
    | const n =>
      dsimp only [CapsSym.okB, M5CapTag.isIterOK] at hok
      rw [Nat.ble_eq] at hok; exact hok
    | _ => exact Bool.noConfusion hok
  | idx t =>
    cases t with
    | const n =>
      dsimp only [CapsSym.okB, M5CapTag.isIdxOK] at hok
      rw [Nat.ble_eq] at hok
      dsimp only [CapsSym.inst, CapsRaw.okP, M5CapTag.eval]; omega
    | kintM => exact hInt hok
    | kcpaM => exact hCpa hok
    | _ => exact Bool.noConfusion hok
  | join _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hok
    exact ⟨ih1 h1, ih2 h2⟩

@[expose] def legExprCapsRaw :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Expr pqxdhOps Γ t → CapsRaw
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => .ok
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      .join (legExprCapsRaw a) (legExprCapsRaw b)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a | _, _, .len a
  | _, _, .tconst a => legExprCapsRaw a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      .join (legExprCapsRaw c) (.join (legExprCapsRaw a) (legExprCapsRaw b))
  | _, _, .appendL K a b => .join (.k K) (.join (legExprCapsRaw a) (legExprCapsRaw b))
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      .join (.k K) (.join (legExprCapsRaw l) (legExprCapsRaw p))
  | _, _, .foldrB K l z f =>
      .join (.k K) (.join (legExprCapsRaw l) (.join (legExprCapsRaw z) (legExprCapsRaw f)))

@[expose] def psampCapsRaw : PSamp → CapsRaw
  | .index M => .idx M
  | _ => .ok

@[expose] def legCompCapsRaw :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} →
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t → CapsRaw
  | _, _, .ret e | _, _, .query _ e => legExprCapsRaw e
  | _, _, .sample s e => .join (psampCapsRaw (castLegacySamp tlPrfHmac.hsmp s)) (legExprCapsRaw e)
  | _, _, .bind c k => .join (legCompCapsRaw c) (legCompCapsRaw k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      .join (legExprCapsRaw b) (.join (legCompCapsRaw c) (legCompCapsRaw d))
  | _, _, .iter n e body => .join (.it n) (.join (legExprCapsRaw e) (legCompCapsRaw body))
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
      .join (.k K) (.join (legExprCapsRaw l) (legCompCapsRaw p))
  | _, _, .consumeFirstM K l p mk =>
      .join (.k K) (.join (legExprCapsRaw l) (.join (legCompCapsRaw p) (legExprCapsRaw mk)))
  | _, _, .foldM K l z f =>
      .join (.k K) (.join (legExprCapsRaw l) (.join (legExprCapsRaw z) (legCompCapsRaw f)))

@[expose] def primCompCapsRaw :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Comp pqxdhOps pqPrimIface Γ t → CapsRaw
  | _, _, .ret e | _, _, .query _ e => legExprCapsRaw e
  | _, _, .sample s e => .join (psampCapsRaw s) (legExprCapsRaw e)
  | _, _, .bind c k => .join (primCompCapsRaw c) (primCompCapsRaw k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      .join (legExprCapsRaw b) (.join (primCompCapsRaw c) (primCompCapsRaw d))
  | _, _, .iter n e body => .join (.it n) (.join (legExprCapsRaw e) (primCompCapsRaw body))
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
      .join (.k K) (.join (legExprCapsRaw l) (primCompCapsRaw p))
  | _, _, .consumeFirstM K l p mk =>
      .join (.k K) (.join (legExprCapsRaw l) (.join (primCompCapsRaw p) (legExprCapsRaw mk)))
  | _, _, .foldM K l z f =>
      .join (.k K) (.join (legExprCapsRaw l) (.join (legExprCapsRaw z) (primCompCapsRaw f)))

theorem legCompCapsRaw_liftPrimComp {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    legCompCapsRaw (liftPrimComp c) = primCompCapsRaw c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ihc ihk => dsimp only [liftPrimComp, legCompCapsRaw, primCompCapsRaw]; rw [ihc, ihk]
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      dsimp only [liftPrimComp, legCompCapsRaw, primCompCapsRaw]; rw [ihc, ihd]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [liftPrimComp, legCompCapsRaw, primCompCapsRaw]; rw [ih]

private theorem exprCapsOK_mapOpExpr {K_max : Nat} (o : pqxdhOps.Op)
    {Γ : List (Ty pqAtomicSig)} (a : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o)))
    (ha : exprCapsOK K_max a) : exprCapsOK K_max (mapOpExpr o a) := by
  rcases o with o | o <;> cases o <;> exact ha

theorem exprCapsOK_mapExpr_of_raw {K_max N0 : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (e : Expr pqxdhOps Γ t) (h : (legExprCapsRaw e).okP K_max N0) :
    exprCapsOK K_max (mapExpr e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact exprCapsOK_mapOpExpr o _ (ih h)
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb | letE _ _ iha ihb =>
      exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | tset _ _ _ ihc iha ihb =>
      exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      exact ⟨h.1, iha h.2.1, ihb h.2.2⟩
  | foldrB _ _ _ _ ihl ihz ihf =>
      exact ⟨h.1, ihl h.2.1, ihz h.2.2.1, ihf h.2.2.2⟩

private theorem compCapsOK_mapSamp_aiPrfHmac {K_max N0 : Nat} {Γ : List (Ty pqAtomicSig)}
    (s : PSamp) (hs : (psampCapsRaw s).okP K_max N0) :
    compCapsOK K_max N0 (mapSamp aiPrfHmac (Γ := Γ) s) := by
  cases s with
  | index M => exact ⟨hs, trivial⟩
  | bool => exact ⟨trivial, trivial⟩
  | bytes32 | random64 | drKey96 | msgKeys80 =>
      simp [mapSamp, compCapsOK, sampCapsOK, exprCapsOK, Expr.v0, Expr.v1, Expr.v2]

private theorem compCapsOK_tlPrfHmac_mapQuery {K_max N0 : Nat} {Γ : List (Ty pqAtomicSig)}
    (g : _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.Tag)
    (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface.dom g)))
    (he : exprCapsOK K_max e) :
    compCapsOK K_max N0 (tlPrfHmac.mapQuery g e) := by
  rcases g with t | m
  · cases t <;> exact he
  · exact he

theorem compCapsOK_mapComp_tlPrfHmac_of_raw {K_max N0 : Nat} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t)
    (h : (legCompCapsRaw c).okP K_max N0) :
    compCapsOK K_max N0 (mapComp tlPrfHmac c) := by
  induction c with
  | ret e => exact exprCapsOK_mapExpr_of_raw e h
  | sample s e => exact compCapsOK_mapSamp_aiPrfHmac (castLegacySamp tlPrfHmac.hsmp s) h.1
  | query g e => exact compCapsOK_tlPrfHmac_mapQuery g _ (exprCapsOK_mapExpr_of_raw e h)
  | bind _ _ ihc ihk => exact ⟨ihc h.1, ihk h.2⟩
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      exact ⟨exprCapsOK_mapExpr_of_raw b h.1, ihc h.2.1, ihd h.2.2⟩
  | iter _ e _ ih => exact ⟨h.1, exprCapsOK_mapExpr_of_raw e h.2.1, ih h.2.2⟩
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih =>
      exact ⟨h.1, exprCapsOK_mapExpr_of_raw l h.2.1, ih h.2.2⟩
  | consumeFirstM _ l _ mk ih =>
      exact ⟨h.1, exprCapsOK_mapExpr_of_raw l h.2.1, ih h.2.2.1, exprCapsOK_mapExpr_of_raw mk h.2.2.2⟩
  | foldM _ l z _ ih =>
      exact ⟨h.1, exprCapsOK_mapExpr_of_raw l h.2.1, exprCapsOK_mapExpr_of_raw z h.2.2.1, ih h.2.2.2⟩

theorem compCapsOK_liftM5Comp1_tlPrfHmac {K_max N0 : Nat} {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a))
    (he : exprCapsOK K_max e) (hc : (legCompCapsRaw c).okP K_max N0) :
    compCapsOK K_max N0 (liftM5Comp1 tlPrfHmac c e) :=
  ⟨he, (compCapsOK_compRename _ _).mpr (compCapsOK_mapComp_tlPrfHmac_of_raw c hc)⟩

theorem compCapsOK_liftM5PrimChal1_tlPrfHmac {K_max N0 : Nat} {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a))
    (he : exprCapsOK K_max e) (hc : (primCompCapsRaw c).okP K_max N0) :
    compCapsOK K_max N0 (liftM5PrimChal1 tlPrfHmac c e) :=
  compCapsOK_liftM5Comp1_tlPrfHmac (liftPrimComp c) e he (by rwa [legCompCapsRaw_liftPrimComp])

theorem compCapsOK_shadowArmC {K_max N0 : Nat} {a σR sh r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: Γ) (.prod r σR))
    (h : compCapsOK K_max N0 arm) :
    compCapsOK K_max N0 (shadowArmC (sh := sh) arm) := by
  simp only [shadowArmC, compCapsOK, exprCapsOK, compCapsOK_compRename, true_and, and_true]
  exact h

theorem compCapsOK_shadowFstC {K_max N0 : Nat} {σR sh r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqAtomicOps pqPrfHmacIface (σR :: Γ) r)
    (h : compCapsOK K_max N0 c) :
    compCapsOK K_max N0 (shadowFstC (sh := sh) c) := by
  simp only [shadowFstC, compCapsOK, exprCapsOK, compCapsOK_compRename, true_and]
  exact h

theorem compCapsOK_shadowBindC {K_max N0 : Nat} {a σR sh t r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfHmacIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfHmacIface (t :: a :: σR :: Γ) (.prod r σR))
    (h1 : compCapsOK K_max N0 pre) (h2 : compCapsOK K_max N0 post) :
    compCapsOK K_max N0 (shadowBindC pre post) := by
  simp only [shadowBindC, compCapsOK, exprCapsOK, compCapsOK_compRename, true_and, and_true]
  exact ⟨h1, h2⟩

/-! ## §2. Shared AVL Shadow Arm & Sync `compCapsOK` Lemmas -/

theorem avlHeightCap_K_cap_le_400 {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuIntSide S b w n) :
    avlHeightCap (AuthKindFuels.ofBudget S b).K_cap ≤ 400 := by
  have hq := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  have h195 : (AuthKindFuels.ofBudget S b).K_cap < 2 ^ 195 := by
    have : (AuthKindFuels.ofBudget S b).M_off ≤ b.q_total := Nat.min_le_right _ _
    have : (AuthKindFuels.ofBudget S b).M_on ≤ b.q_total := Nat.min_le_right _ _
    change (AuthKindFuels.ofBudget S b).M_off + 2 * (AuthKindFuels.ofBudget S b).M_on + 1 < 2 ^ 195
    omega
  have hb := bits_le_of_lt_two_pow (by decide : 0 < 195) h195
  unfold avlHeightCap; omega

private theorem exprCapsOK_avlRebalanceStepE {K_max : Nat} {Γ : List (Ty pqAtomicSig)}
    (it : Expr pqAtomicOps Γ avlPathItemTy)
    (acc : Expr pqAtomicOps Γ (.prod .nat (.tbl _)))
    (hi : exprCapsOK K_max it) (ha : exprCapsOK K_max acc) :
    exprCapsOK K_max (avlRebalanceStepE it acc) := by
  have hj : ∀ {Δ} (a b : Expr pqAtomicOps Δ .nat),
      exprCapsOK K_max (joinHeightE a b) ↔ exprCapsOK K_max a ∧ exprCapsOK K_max b :=
    fun _ _ => by simp [joinHeightE, maxNatE, exprCapsOK]; tauto
  have hn : ∀ {Δ} (s : Expr pqAtomicOps Δ _) (i : Expr pqAtomicOps Δ .nat),
      exprCapsOK K_max (nodeHeightE s i) ↔ exprCapsOK K_max s ∧ exprCapsOK K_max i :=
    fun _ _ => Iff.rfl
  have hm : ∀ {Δ} (l r h : Expr pqAtomicOps Δ .nat),
      exprCapsOK K_max (mkShapeNodeE l r h) ↔
        exprCapsOK K_max l ∧ exprCapsOK K_max r ∧ exprCapsOK K_max h :=
    fun _ _ _ => Iff.rfl
  simp only [avlRebalanceStepE, hj, hn, hm, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
    exprCapsOK, and_self, and_true]
  exact ⟨hi, ha⟩

private theorem compCapsOK_avlSearchB192C {K_max N0 cap : Nat} (hAvl : avlHeightCap cap ≤ 400)
    {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (B 192) V)) (keyE : Expr pqAtomicOps Γ (B 192))
    (ht : exprCapsOK K_max tblE) (hk : exprCapsOK K_max keyE) :
    compCapsOK K_max N0 (avlSearchB192C cap tblE keyE) :=
  ⟨⟨ht, hk⟩, ⟨hAvl, exprCapsOK_of_noLoops _ rfl, exprCapsOK_of_noLoops _ rfl,
    exprCapsOK_of_noLoops _ rfl, exprCapsOK_of_noLoops _ rfl⟩, exprCapsOK_of_noLoops _ rfl⟩

private theorem compCapsOK_avlSearchPair32C {K_max N0 cap : Nat} (hAvl : avlHeightCap cap ≤ 400)
    {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy (.prod (B 32) (B 32)) V))
    (keyE : Expr pqAtomicOps Γ (.prod (B 32) (B 32)))
    (ht : exprCapsOK K_max tblE) (hk : exprCapsOK K_max keyE) :
    compCapsOK K_max N0 (avlSearchPair32C cap tblE keyE) :=
  ⟨⟨ht, hk⟩, ⟨hAvl, exprCapsOK_of_noLoops _ rfl, exprCapsOK_of_noLoops _ rfl,
    exprCapsOK_of_noLoops _ rfl, exprCapsOK_of_noLoops _ rfl⟩, exprCapsOK_of_noLoops _ rfl⟩

private theorem compCapsOK_avlInsertAtPathC {K_max N0 cap : Nat} (hAvlK : avlHeightCap cap ≤ K_max)
    {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (tblE : Expr pqAtomicOps Γ (avlTy K V)) (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K) (valE : Expr pqAtomicOps Γ V)
    (ht : exprCapsOK K_max tblE) (hp : exprCapsOK K_max pathE)
    (hk : exprCapsOK K_max keyE) (hv : exprCapsOK K_max valE) :
    compCapsOK K_max N0 (avlInsertAtPathC cap tblE pathE keyE valE) :=
  ⟨⟨⟨ht, hp⟩, hk, hv⟩, exprCapsOK_of_noLoops _ rfl,
    ⟨hAvlK, trivial, exprCapsOK_of_noLoops _ rfl, exprCapsOK_avlRebalanceStepE _ _ trivial trivial⟩,
    exprCapsOK_of_noLoops _ rfl⟩

theorem compCapsOK_syncM5ShadowRespC {K_max N0 cap : Nat}
    (h1 : 1 ≤ K_max) (hAvl : avlHeightCap cap ≤ 400) (hAvlK : avlHeightCap cap ≤ K_max)
    {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (.prod _ authM5AtomicTy))
    (roB : Expr pqAtomicOps Γ roBothAvlTy)
    (h1e : exprCapsOK K_max rsmE) (h2e : exprCapsOK K_max roB) :
    compCapsOK K_max N0 (syncM5ShadowRespC cap rsmE roB) := by
  have hRo : ∀ {Δ} (x : Expr pqAtomicOps Δ authM5AtomicTy),
      exprCapsOK K_max x → exprCapsOK K_max (m5RoCacheE x) := fun x hx => by
    dsimp only [m5RoCacheE, liftExpr1]
    exact ⟨hx, (exprCapsOK_exprRename _ _).mpr (exprCapsOK_of_noLoops _ rfl)⟩
  have hRoot : ∀ {Δ} (x : Expr pqAtomicOps Δ authM5AtomicTy),
      exprCapsOK K_max x → exprCapsOK K_max (m5RootRoCacheE x) := fun x hx => by
    dsimp only [m5RootRoCacheE, liftExpr1]
    exact ⟨hx, (exprCapsOK_exprRename _ _).mpr (exprCapsOK_of_noLoops _ rfl)⟩
  refine ⟨⟨h1e, h2e⟩, ⟨⟨⟨hRo _ trivial, hRoot _ trivial, trivial⟩,
    ⟨⟨trivial, trivial⟩, ⟨h1, trivial, trivial⟩, trivial,
      ⟨exprCapsOK_of_noLoops _ rfl,
       compCapsOK_avlSearchB192C hAvl _ _ (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
       trivial, compCapsOK_avlInsertAtPathC hAvlK _ _ _ _
         (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl)
         (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl), trivial⟩⟩,
    ⟨⟨trivial, trivial⟩, ⟨h1, trivial, trivial⟩, trivial,
      ⟨exprCapsOK_of_noLoops _ rfl,
       compCapsOK_avlSearchPair32C hAvl _ _ (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
       trivial, compCapsOK_avlInsertAtPathC hAvlK _ _ _ _
         (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl)
         (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl), trivial⟩⟩,
    trivial, trivial⟩, exprCapsOK_of_noLoops _ rfl⟩⟩

theorem compCapsOK_roM5ShadowArmC {K_max N0 cap : Nat}
    (hAvl : avlHeightCap cap ≤ 400) (hAvlK : avlHeightCap cap ≤ K_max)
    {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (secE : Expr pqAtomicOps Γ (_root_.ReductionDsl.PB 192))
    (hm : exprCapsOK K_max msE) (hs : exprCapsOK K_max secE) :
    compCapsOK K_max N0 (roM5ShadowArmC aiPrfHmac false cap msE secE) := by
  have hRo : ∀ {Δ} (x : Expr pqAtomicOps Δ authM5AtomicTy),
      exprCapsOK K_max x → exprCapsOK K_max (m5RoCacheE x) := fun x hx => by
    dsimp only [m5RoCacheE, liftExpr1]
    exact ⟨hx, (exprCapsOK_exprRename _ _).mpr (exprCapsOK_of_noLoops _ rfl)⟩
  have hSet : ∀ {Δ} (x : Expr pqAtomicOps Δ authM5AtomicTy) (y : Expr pqAtomicOps Δ roListAtomicTy),
      exprCapsOK K_max x → exprCapsOK K_max y → exprCapsOK K_max (m5SetRoCacheE x y) := fun x y hx hy => by
    dsimp only [m5SetRoCacheE, liftExpr2]
    exact ⟨hx, ⟨(exprCapsOK_exprRename _ _).mpr hy,
      (exprCapsOK_exprRename _ _).mpr (exprCapsOK_of_noLoops _ rfl)⟩⟩
  have hDk : ∀ {Δ} (x : Expr pqAtomicOps Δ _),
      exprCapsOK K_max x → exprCapsOK K_max (aDrKeyAtomicE x) := fun x hx => by
    dsimp only [aDrKeyAtomicE, liftExpr1]
    exact ⟨hx, (exprCapsOK_exprRename _ _).mpr (exprCapsOK_of_noLoops _ rfl)⟩
  simp only [roM5ShadowArmC, roShadowStepC, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨hm, hs⟩,
    ⟨⟨hRo _ trivial, exprCapsOK_of_noLoops _ rfl⟩,
     compCapsOK_avlSearchB192C hAvl _ _ (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
     exprCapsOK_of_noLoops _ rfl,
     ⟨compCapsOK_mapSamp_aiPrfHmac .drKey96 trivial,
      compCapsOK_avlInsertAtPathC hAvlK _ _ _ _
        (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl)
        (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
      exprCapsOK_of_noLoops _ rfl⟩,
     exprCapsOK_of_noLoops _ rfl⟩,
    ⟨hDk _ trivial, hSet _ _ trivial trivial, exprCapsOK_of_noLoops _ rfl⟩⟩

theorem compCapsOK_roRootM5ShadowArmC {K_max N0 cap : Nat}
    (hAvl : avlHeightCap cap ≤ 400) (hAvlK : avlHeightCap cap ≤ K_max)
    {Γ : List (Ty pqAtomicSig)}
    (msE : Expr pqAtomicOps Γ authM5ShadowStTy)
    (inpE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)))
    (hm : exprCapsOK K_max msE) (hi : exprCapsOK K_max inpE) :
    compCapsOK K_max N0 (roRootM5ShadowArmC aiPrfHmac false cap msE inpE) := by
  have hRo : ∀ {Δ} (x : Expr pqAtomicOps Δ authM5AtomicTy),
      exprCapsOK K_max x → exprCapsOK K_max (m5RootRoCacheE x) := fun x hx => by
    dsimp only [m5RootRoCacheE, liftExpr1]
    exact ⟨hx, (exprCapsOK_exprRename _ _).mpr (exprCapsOK_of_noLoops _ rfl)⟩
  have hSet : ∀ {Δ} (x : Expr pqAtomicOps Δ authM5AtomicTy) (y : Expr pqAtomicOps Δ roRootListAtomicTy),
      exprCapsOK K_max x → exprCapsOK K_max y → exprCapsOK K_max (m5SetRootRoCacheE x y) := fun x y hx hy => by
    dsimp only [m5SetRootRoCacheE, liftExpr2]
    exact ⟨hx, ⟨(exprCapsOK_exprRename _ _).mpr hy,
      (exprCapsOK_exprRename _ _).mpr (exprCapsOK_of_noLoops _ rfl)⟩⟩
  have hRk : ∀ {Δ} (x : Expr pqAtomicOps Δ _),
      exprCapsOK K_max x → exprCapsOK K_max (aRootKdfAtomicE x) := fun x hx => by
    dsimp only [aRootKdfAtomicE, liftExpr1]
    exact ⟨hx, (exprCapsOK_exprRename _ _).mpr (exprCapsOK_of_noLoops _ rfl)⟩
  simp only [roRootM5ShadowArmC, roRootShadowStepC, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨hm, hi⟩,
    ⟨⟨hRo _ trivial, exprCapsOK_of_noLoops _ rfl⟩,
     compCapsOK_avlSearchPair32C hAvl _ _ (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
     exprCapsOK_of_noLoops _ rfl,
     ⟨⟨compCapsOK_mapSamp_aiPrfHmac .bytes32 trivial,
       compCapsOK_mapSamp_aiPrfHmac .bytes32 trivial,
       exprCapsOK_of_noLoops _ rfl⟩,
      compCapsOK_avlInsertAtPathC hAvlK _ _ _ _
        (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl)
        (exprCapsOK_of_noLoops _ rfl) (exprCapsOK_of_noLoops _ rfl),
      exprCapsOK_of_noLoops _ rfl⟩,
     exprCapsOK_of_noLoops _ rfl⟩,
    ⟨hRk _ trivial, hSet _ _ trivial trivial, exprCapsOK_of_noLoops _ rfl⟩⟩

/-! ## §3. Kernel-Checked `CapsSym` Certificates for `prfHmacM5_1KeyKindProgH` -/

@[expose] def S_cap : Setup := ⟨17, 19, 23, 29, 31, 37⟩
@[expose] def b_cap : QueryBudget := ⟨0, 0, 524288, 524288⟩
@[expose] def F_cap : AuthKindFuels :=
  ⟨90000061, 90000062, 90000063, 90000065, 90000067, 90000071, 90000073, 128⟩

@[expose] def capTagOf (n : Nat) : M5CapTag :=
  if n == 90000067 then .kon
  else if n == 90000073 then .kro
  else if n == S_cap.N_dh then .kdh
  else if n == 4 * S_cap.N_dh then .kdh4
  else if n == S_cap.N_sess_tot then .ksess
  else if n == intArmMA S_cap b_cap + intArmMS S_cap b_cap + intArmMB S_cap b_cap then .kintM
  else if n == min b_cap.q_total S_cap.N_send_tot then .kcpaM
  else .const n

@[expose] def m5CapBaseWrap {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5) :
    Comp pqxdhOps pqPrimIface [.prod authM5StateTy arg] RSM5 :=
  letV (.fst (.var .zero)) fun mst =>
  letV (.snd (.var (.succ .zero))) fun x =>
  step mst x

@[expose] noncomputable def capSymBase1 : CapsSym :=
  (primCompCapsRaw (m5CapBaseWrap (fun mst u => m5InitPrin1KeyB false F_cap.K_on mst u))).tag capTagOf
@[expose] noncomputable def capSymBase2 : CapsSym :=
  (primCompCapsRaw (m5CapBaseWrap (fun mst u => m5CorruptB false F_cap.K_on mst u))).tag capTagOf
@[expose] noncomputable def capSymBase3 : CapsSym :=
  (primCompCapsRaw (m5CapBaseWrap (fun mst x => m5GenSpkB false F_cap.K_on mst x))).tag capTagOf
@[expose] noncomputable def capSymBase4 : CapsSym :=
  (primCompCapsRaw (m5CapBaseWrap (fun mst x => m5GenOpkB false F_cap.K_on mst x))).tag capTagOf
@[expose] noncomputable def capSymBase12 : CapsSym :=
  (primCompCapsRaw (m5CapBaseWrap (fun mst sk => m5RegisterB false mst sk))).tag capTagOf

@[expose] noncomputable def capSymIntInit : CapsSym :=
  (legCompCapsRaw (m5IntInitLegC S_cap b_cap)).tag capTagOf
@[expose] noncomputable def capSymIntFin : CapsSym :=
  (legCompCapsRaw (m5IntFinishLegC F_cap.K_on)).tag capTagOf
@[expose] noncomputable def capSymIntSendT : CapsSym :=
  (legCompCapsRaw (m5IntSendHC S_cap F_cap true)).tag capTagOf
@[expose] noncomputable def capSymIntSendF : CapsSym :=
  (legCompCapsRaw (m5IntSendHC S_cap F_cap false)).tag capTagOf
@[expose] noncomputable def capSymIntRecvT : CapsSym :=
  (legCompCapsRaw (m5IntRecvHC S_cap F_cap true)).tag capTagOf
@[expose] noncomputable def capSymIntRecvF : CapsSym :=
  (legCompCapsRaw (m5IntRecvHC S_cap F_cap false)).tag capTagOf

theorem capSkel_m5Base1 (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CapBaseWrap (fun mst u => m5InitPrin1KeyB false kOn mst u)) =
      capSymBase1.inst (M5CapTag.eval S b kOn kRo) := by as_aux_lemma => kernel_rfl
theorem capSkel_m5Base2 (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CapBaseWrap (fun mst u => m5CorruptB false kOn mst u)) =
      capSymBase2.inst (M5CapTag.eval S b kOn kRo) := by as_aux_lemma => kernel_rfl
theorem capSkel_m5Base3 (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CapBaseWrap (fun mst x => m5GenSpkB false kOn mst x)) =
      capSymBase3.inst (M5CapTag.eval S b kOn kRo) := by as_aux_lemma => kernel_rfl
theorem capSkel_m5Base4 (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CapBaseWrap (fun mst x => m5GenOpkB false kOn mst x)) =
      capSymBase4.inst (M5CapTag.eval S b kOn kRo) := by as_aux_lemma => kernel_rfl
theorem capSkel_m5Base12 (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    primCompCapsRaw (m5CapBaseWrap (fun mst sk => m5RegisterB false mst sk)) =
      capSymBase12.inst (M5CapTag.eval S b kOn kRo) := by as_aux_lemma => kernel_rfl

private theorem capSkel_intInit (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    legCompCapsRaw (m5IntInitLegC S b) = capSymIntInit.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl
private theorem capSkel_intFin (S : Setup) (b : QueryBudget) (kOn kRo : Nat) :
    legCompCapsRaw (m5IntFinishLegC kOn) = capSymIntFin.inst (M5CapTag.eval S b kOn kRo) := by
  as_aux_lemma => kernel_rfl
private theorem capSkel_intSendT (S : Setup) (b : QueryBudget) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    legCompCapsRaw (m5IntSendHC S ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ true) =
      capSymIntSendT.inst (M5CapTag.eval S b kOn kRo) := by as_aux_lemma => kernel_rfl
private theorem capSkel_intSendF (S : Setup) (b : QueryBudget) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    legCompCapsRaw (m5IntSendHC S ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ false) =
      capSymIntSendF.inst (M5CapTag.eval S b kOn kRo) := by as_aux_lemma => kernel_rfl
private theorem capSkel_intRecvT (S : Setup) (b : QueryBudget) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    legCompCapsRaw (m5IntRecvHC S ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ true) =
      capSymIntRecvT.inst (M5CapTag.eval S b kOn kRo) := by as_aux_lemma => kernel_rfl
private theorem capSkel_intRecvF (S : Setup) (b : QueryBudget) (mOn mOff mDh mSess kOn kOn1 kRo kCap : Nat) :
    legCompCapsRaw (m5IntRecvHC S ⟨mOn, mOff, mDh, mSess, kOn, kOn1, kRo, kCap⟩ false) =
      capSymIntRecvF.inst (M5CapTag.eval S b kOn kRo) := by as_aux_lemma => kernel_rfl

theorem capSymBase_okB :
    capSymBase1.okB false false = true ∧ capSymBase2.okB false false = true ∧
    capSymBase3.okB false false = true ∧ capSymBase4.okB false false = true ∧
    capSymBase12.okB false false = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

private theorem capSymInt_okB :
    capSymIntInit.okB true false = true ∧ capSymIntFin.okB false false = true ∧
    capSymIntSendT.okB false false = true ∧ capSymIntSendF.okB false false = true ∧
    capSymIntRecvT.okB false false = true ∧ capSymIntRecvF.okB false false = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

private theorem m5IntIdx_le (S : Setup) (b : QueryBudget) :
    intArmMA S b + intArmMS S b + intArmMB S b ≤ 2 * intM5N0 S b := by
  dsimp only [intArmMA, intArmMS, intArmMB, intM5N0]
  have h1 : min b.q_total S.N_sess_tot ≤ b.q_total := Nat.min_le_left _ _
  have h2 : min b.q_total S.N_send_tot ≤ b.q_total := Nat.min_le_left _ _
  have h3 : min b.q_total S.N_recv_tot ≤ b.q_total := Nat.min_le_left _ _
  omega

private theorem intM5N0_pos (S : Setup) (b : QueryBudget) : 1 ≤ intM5N0 S b := by
  unfold intM5N0; omega

private theorem m5IntBaseArm_capsOK {S : Setup} {b : QueryBudget} {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (sym : CapsSym)
    (hSkel : primCompCapsRaw (m5CapBaseWrap step) =
      sym.inst (M5CapTag.eval S b (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro))
    (hok : sym.okB false false = true) :
    compCapsOK (m5Kmax b) (intM5N0 S b)
      (shadowArmC (sh := shA) (Γ := [(authCodec S).Q]) (m5IntBaseArmC S step)) := by
  refine compCapsOK_shadowArmC _ ⟨?_, exprCapsOK_of_noLoops _ rfl⟩
  exact compCapsOK_liftM5PrimChal1_tlPrfHmac (m5CapBaseWrap step) _ (exprCapsOK_of_noLoops _ rfl)
    (hSkel ▸ sym.inst_okP false false (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      (intM5N0_pos S b) hok)

theorem m5IntCanon_capsOK {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuIntSide S b w n) :
    let F := AuthKindFuels.ofBudget S b
    let K := m5Kmax b
    let N := intM5N0 S b
    compCapsOK K N (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).init) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (prfHmacM5FinishHC F)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm1 S F)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm2 S F)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm3 S F)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm4 S F)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm5 S F)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm6 S F)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm7 S F)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm8 S F)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm9 S F)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm10 S F)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm11 S)) ∧
    compCapsOK K N (canonPrfHmacC tightWidths (m5IntArm12 S)) := by
  intro F K N
  have hAvl := avlHeightCap_K_cap_le_400 hSide
  have h1K : 1 ≤ K := le_trans (by decide : 1 ≤ 400) (le_max_left 400 _)
  have hAvlK : avlHeightCap F.K_cap ≤ K := le_trans hAvl (le_max_left 400 _)
  obtain ⟨hb1, hb2, hb3, hb4, hb12⟩ := capSymBase_okB
  obtain ⟨hiI, hiF, hi5, hi6, hi7, hi8⟩ := capSymInt_okB
  have hZero : ∀ {Γ t} (e : Expr pqAtomicOps Γ t), noLoopsE e = true → exprCapsOK K e :=
    fun e h => exprCapsOK_of_noLoops e h
  have hInit : compCapsOK K N (prfHmacM5_1KeyKindProgH S b).init := by
    dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC, shadowInitC,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.prfHmacM5InitC]
    refine ⟨⟨compCapsOK_mapComp_tlPrfHmac_of_raw _
        (capSkel_intInit S b F.K_on F.K_ro ▸
          capSymIntInit.inst_okP true false (fun _ => m5IntIdx_le S b)
            (fun h => Bool.noConfusion h) (intM5N0_pos S b) hiI),
        ⟨trivial, ⟨trivial, hZero _ rfl⟩, trivial⟩⟩, hZero _ rfl⟩
  have hFin : compCapsOK K N (prfHmacM5FinishHC F) := by
    dsimp only [prfHmacM5FinishHC,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.prfHmacM5FinishC]
    exact compCapsOK_shadowFstC _ (compCapsOK_liftM5Comp1_tlPrfHmac _ _ (hZero _ rfl)
      (capSkel_intFin S b F.K_on F.K_ro ▸
        capSymIntFin.inst_okP false false (fun h => Bool.noConfusion h)
          (fun h => Bool.noConfusion h) (intM5N0_pos S b) hiF))
  have hArm5 : compCapsOK K N (m5IntArm5 S F) :=
    compCapsOK_shadowBindC _ _
      (compCapsOK_liftM5Comp1_tlPrfHmac _ _ (hZero _ rfl)
        (capSkel_intSendT S b F.M_on F.M_off F.M_dh F.M_sess F.K_on F.K_on1 F.K_ro F.K_cap ▸
          capSymIntSendT.inst_okP false false (fun h => Bool.noConfusion h)
            (fun h => Bool.noConfusion h) (intM5N0_pos S b) hi5))
      ⟨compCapsOK_syncM5ShadowRespC h1K hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl), hZero _ rfl⟩
  have hArm6 : compCapsOK K N (m5IntArm6 S F) :=
    compCapsOK_shadowBindC _ _
      (compCapsOK_liftM5Comp1_tlPrfHmac _ _ (hZero _ rfl)
        (capSkel_intSendF S b F.M_on F.M_off F.M_dh F.M_sess F.K_on F.K_on1 F.K_ro F.K_cap ▸
          capSymIntSendF.inst_okP false false (fun h => Bool.noConfusion h)
            (fun h => Bool.noConfusion h) (intM5N0_pos S b) hi6))
      ⟨compCapsOK_syncM5ShadowRespC h1K hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl), hZero _ rfl⟩
  have hArm7 : compCapsOK K N (m5IntArm7 S F) :=
    compCapsOK_shadowBindC _ _
      ⟨compCapsOK_liftM5Comp1_tlPrfHmac _ _ (hZero _ rfl)
        (capSkel_intRecvT S b F.M_on F.M_off F.M_dh F.M_sess F.K_on F.K_on1 F.K_ro F.K_cap ▸
          capSymIntRecvT.inst_okP false false (fun h => Bool.noConfusion h)
            (fun h => Bool.noConfusion h) (intM5N0_pos S b) hi7), hZero _ rfl⟩
      ⟨compCapsOK_syncM5ShadowRespC h1K hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl), hZero _ rfl⟩
  have hArm8 : compCapsOK K N (m5IntArm8 S F) :=
    compCapsOK_shadowBindC _ _
      ⟨compCapsOK_liftM5Comp1_tlPrfHmac _ _ (hZero _ rfl)
        (capSkel_intRecvF S b F.M_on F.M_off F.M_dh F.M_sess F.K_on F.K_on1 F.K_ro F.K_cap ▸
          capSymIntRecvF.inst_okP false false (fun h => Bool.noConfusion h)
            (fun h => Bool.noConfusion h) (intM5N0_pos S b) hi8), hZero _ rfl⟩
      ⟨compCapsOK_syncM5ShadowRespC h1K hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl), hZero _ rfl⟩
  have hArm9 : compCapsOK K N (m5IntArm9 S F) :=
    compCapsOK_shadowArmC _ ⟨compCapsOK_roM5ShadowArmC hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl), hZero _ rfl⟩
  have hArm10 : compCapsOK K N (m5IntArm10 S F) :=
    compCapsOK_shadowArmC _ ⟨compCapsOK_roRootM5ShadowArmC hAvl hAvlK _ _ (hZero _ rfl) (hZero _ rfl),
      ⟨trivial, ⟨trivial, by
        dsimp only [addNonB2IfSBAtomicE, liftExpr2]
        exact ⟨trivial, ⟨trivial, (exprCapsOK_exprRename _ _).mpr (hZero _ rfl)⟩⟩⟩⟩⟩
  have hArm11 : compCapsOK K N (m5IntArm11 S) := ⟨hZero _ rfl, trivial⟩
  exact ⟨compCapsOK_canonPrfHmacC tightWidths _ hInit,
    compCapsOK_canonPrfHmacC tightWidths _ hFin,
    compCapsOK_canonPrfHmacC tightWidths _ (m5IntBaseArm_capsOK _ capSymBase1 (capSkel_m5Base1 S b F.K_on F.K_ro) hb1),
    compCapsOK_canonPrfHmacC tightWidths _ (m5IntBaseArm_capsOK _ capSymBase2 (capSkel_m5Base2 S b F.K_on F.K_ro) hb2),
    compCapsOK_canonPrfHmacC tightWidths _ (m5IntBaseArm_capsOK _ capSymBase3 (capSkel_m5Base3 S b F.K_on F.K_ro) hb3),
    compCapsOK_canonPrfHmacC tightWidths _ (m5IntBaseArm_capsOK _ capSymBase4 (capSkel_m5Base4 S b F.K_on F.K_ro) hb4),
    compCapsOK_canonPrfHmacC tightWidths _ hArm5,
    compCapsOK_canonPrfHmacC tightWidths _ hArm6,
    compCapsOK_canonPrfHmacC tightWidths _ hArm7,
    compCapsOK_canonPrfHmacC tightWidths _ hArm8,
    compCapsOK_canonPrfHmacC tightWidths _ hArm9,
    compCapsOK_canonPrfHmacC tightWidths _ hArm10,
    compCapsOK_canonPrfHmacC tightWidths _ hArm11,
    compCapsOK_canonPrfHmacC tightWidths _ (m5IntBaseArm_capsOK _ capSymBase12 (capSkel_m5Base12 S b F.K_on F.K_ro) hb12)⟩

/-! ## §4. Shared `compNoDhB` Helpers & `m5IntHandle_noDhSecrets` -/

@[expose] def isB32ListTy : Ty pqSig → Bool
  | .list (.base (.bytes m)) => (m : Nat) == 32
  | _ => false

@[expose] def legacyIsDhSecretsTy : Ty pqSig → Bool
  | .prod a (.prod b (.prod c d)) =>
    isB32ListTy a && isB32ListTy b && isB32ListTy c && isB32ListTy d
  | _ => false

@[expose] def legacyExprNoDhB {Γ : List (Ty pqSig)} : {t : Ty pqSig} → Expr pqxdhOps Γ t → Bool
  | _, .var _ | _, .unit | _, .bool _ | _, .nat _ | _, .none | _, .nil => true
  | _, .add a b | _, .sub a b | _, .lt a b | _, .eqN a b | _, .and a b
  | _, .letE a b | _, .cons a b | _, .take a b | _, .appendL _ a b
  | _, .findB _ a b | _, .anyB _ a b | _, .mapB _ a b | _, .tget a b =>
      legacyExprNoDhB a && legacyExprNoDhB b
  | _, .mulK _ a | _, .divK _ a | _, .modK _ a | _, .not a | _, .fst a | _, .snd a
  | _, .inl a | _, .inr a | _, .some a | _, .op _ a | _, .len a | _, .tconst a =>
      legacyExprNoDhB a
  | _, .ite c a b | _, .caseOpt c a b | _, .caseSum c a b
  | _, .foldrB _ c a b | _, .tset c a b =>
      legacyExprNoDhB c && legacyExprNoDhB a && legacyExprNoDhB b
  | .prod t u, .pair a b =>
      !legacyIsDhSecretsTy (.prod t u) && legacyExprNoDhB a && legacyExprNoDhB b

@[expose] def legacyCompNoDhB {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} :
    {Γ : List (Ty pqSig)} → {t : Ty pqSig} → Comp pqxdhOps I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => legacyExprNoDhB e
  | _, _, .bind c k => legacyCompNoDhB c && legacyCompNoDhB k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      legacyExprNoDhB b && legacyCompNoDhB c && legacyCompNoDhB d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      legacyExprNoDhB e && legacyCompNoDhB body
  | _, _, .consumeFirstM _ l p mk => legacyExprNoDhB l && legacyCompNoDhB p && legacyExprNoDhB mk
  | _, _, .foldM _ l z f => legacyExprNoDhB l && legacyExprNoDhB z && legacyCompNoDhB f

private theorem isPB32ListTy_embedTy : ∀ t : Ty pqSig, isPB32ListTy (embedTy t) = isB32ListTy t
  | .list (.base (.bytes _)) => rfl
  | .list (.base .u32) => rfl
  | .list .unit | .list .bool | .list .nat | .list (.opt _) | .list (.prod _ _)
  | .list (.sum _ _) | .list (.list _) | .list (.tbl _) => rfl
  | .base (.bytes _) | .base .u32 | .unit | .bool | .nat | .opt _ | .prod _ _
  | .sum _ _ | .tbl _ => rfl

private theorem isDhSecretsTy_embedTy_prod (t u : Ty pqSig) :
    isDhSecretsTy (.prod (embedTy t) (embedTy u)) = legacyIsDhSecretsTy (.prod t u) := by
  rcases u with b | _ | _ | _ | _ | ⟨u1, u2⟩ | _ | _ | _
  · cases b <;> rfl
  all_goals try rfl
  rcases u2 with b | _ | _ | _ | _ | ⟨u3, u4⟩ | _ | _ | _
  · cases b <;> rfl
  all_goals try rfl
  simp [isDhSecretsTy, legacyIsDhSecretsTy, isPB32ListTy_embedTy]

private theorem exprNoDhB_mapOpExpr (o : pqxdhOps.Op) {Γ : List (Ty pqAtomicSig)}
    (a : Expr pqAtomicOps Γ (embedTy (pqxdhOps.dom o))) :
    exprNoDhB (mapOpExpr o a) = exprNoDhB a := by
  rcases o with o | o <;> cases o <;> rfl

theorem exprNoDhB_mapExpr {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    exprNoDhB (mapExpr e) = legacyExprNoDhB e := by
  induction e <;>
    simp [mapExpr, exprNoDhB, legacyExprNoDhB, exprNoDhB_mapOpExpr, isDhSecretsTy_embedTy_prod, *]

theorem compNoDhB_mapComp_tlAuthPrim {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (h : legacyCompNoDhB c = true) :
    compNoDhB (mapComp tlAuthPrim c) = true := by
  induction c with
  | sample s _ => cases s <;> rfl
  | query g e =>
    have hq : compNoDhB (tlAuthPrim.mapQuery g (mapExpr e)) = exprNoDhB (mapExpr e) := by
      cases g <;> rfl
    simpa [mapComp, hq, exprNoDhB_mapExpr, legacyCompNoDhB] using h
  | _ => simp_all [mapComp, compNoDhB, legacyCompNoDhB, exprNoDhB_mapExpr]

theorem compNoDhB_mapComp_tlPrfHmac {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ t)
    (h : legacyCompNoDhB c = true) :
    compNoDhB (mapComp tlPrfHmac c) = true := by
  induction c with
  | sample s _ =>
    change compNoDhB (mapSamp aiPrfHmac (castLegacySamp tlPrfHmac.hsmp s)) = true
    cases castLegacySamp tlPrfHmac.hsmp s <;> rfl
  | query g e =>
    have hq : compNoDhB (tlPrfHmac.mapQuery g (mapExpr e)) = exprNoDhB (mapExpr e) := by
      rcases g with t | _
      · cases t <;> rfl
      · rfl
    simpa [mapComp, hq, exprNoDhB_mapExpr, legacyCompNoDhB] using h
  | _ => simp_all [mapComp, compNoDhB, legacyCompNoDhB, exprNoDhB_mapExpr]

theorem legacyCompNoDhB_liftPrimComp {C : _root_.SignalPqxdh.LegacyCosted.ChallengerOracle}
    {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    legacyCompNoDhB (liftPrimComp (C := C) c) = legacyCompNoDhB c := by
  induction c with
  | query _ _ => rfl
  | _ => simp [liftPrimComp, legacyCompNoDhB, *]

theorem compNoDhB_liftM5Comp1_tlPrfHmac {a r : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a))
    (he : exprNoDhB e = true) (hc : legacyCompNoDhB c = true) :
    compNoDhB (liftM5Comp1 tlPrfHmac c e) = true := by
  simp [liftM5Comp1, compNoDhB, he, compNoDhB_rename, compNoDhB_mapComp_tlPrfHmac c hc]

theorem compNoDhB_liftM5PrimChal1_tlPrfHmac {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a))
    (he : exprNoDhB e = true) (hc : legacyCompNoDhB c = true) :
    compNoDhB (liftM5PrimChal1 tlPrfHmac c e) = true :=
  compNoDhB_liftM5Comp1_tlPrfHmac (liftPrimComp c) e he (by rwa [legacyCompNoDhB_liftPrimComp])

theorem compNoDhB_liftM5Comp1_tlAuthPrim {a r : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a))
    (he : exprNoDhB e = true) (hc : legacyCompNoDhB c = true) :
    compNoDhB (liftM5Comp1 tlAuthPrim c e) = true := by
  simp [liftM5Comp1, compNoDhB, he, compNoDhB_rename, compNoDhB_mapComp_tlAuthPrim c hc]

theorem compNoDhB_shadowArmC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR))
    (hd1 : isDhSecretsTy (.prod r (.prod σR sh)) = false)
    (hd2 : isDhSecretsTy (.prod σR sh) = false)
    (harm : compNoDhB arm = true) :
    compNoDhB (shadowArmC (sh := sh) arm) = true := by
  simp [shadowArmC, compNoDhB, exprNoDhB, hd1, hd2, compNoDhB_rename, harm]

theorem compNoDhB_shadowBindC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR))
    (hd1 : isDhSecretsTy (.prod r (.prod σR sh)) = false)
    (hd2 : isDhSecretsTy (.prod σR sh) = false)
    (hpre : compNoDhB pre = true) (hpost : compNoDhB post = true) :
    compNoDhB (shadowBindC pre post) = true := by
  simp [shadowBindC, compNoDhB, exprNoDhB, hd1, hd2, compNoDhB_rename, hpre, hpost]

theorem compNoDhB_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {r : Ty pqAtomicSig}
    {q : Expr pqAtomicOps Γ _}
    {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12}
    (hq : exprNoDhB q = true)
    (h1 : compNoDhB c1 = true) (h2 : compNoDhB c2 = true) (h3 : compNoDhB c3 = true)
    (h4 : compNoDhB c4 = true) (h5 : compNoDhB c5 = true) (h6 : compNoDhB c6 = true)
    (h7 : compNoDhB c7 = true) (h8 : compNoDhB c8 = true) (h9 : compNoDhB c9 = true)
    (h10 : compNoDhB c10 = true) (h11 : compNoDhB c11 = true) (h12 : compNoDhB c12 = true) :
    compNoDhB (dispatchAuthQ (I := I) (Γ := Γ) (out := r)
      q c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12) = true := by
  simp [dispatchAuthQ, compNoDhB, compNoDhB_rename, Expr.v0, exprNoDhB,
    hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

private theorem m5IntH_noDh_handle (S : Setup) (b : QueryBudget) :
    compNoDhB (prfHmacM5_1KeyKindProgH S b).handle = true := by
  simp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC]
  refine compNoDhB_dispatchAuthQ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine compNoDhB_shadowArmC _ rfl rfl ?_
    dsimp only [m5IntBaseArmC, compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5PrimChal1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl),
       by as_aux_lemma => kernel_rfl⟩
  · refine compNoDhB_shadowArmC _ rfl rfl ?_
    dsimp only [m5IntBaseArmC, compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5PrimChal1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl),
       by as_aux_lemma => kernel_rfl⟩
  · refine compNoDhB_shadowArmC _ rfl rfl ?_
    dsimp only [m5IntBaseArmC, compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5PrimChal1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl),
       by as_aux_lemma => kernel_rfl⟩
  · refine compNoDhB_shadowArmC _ rfl rfl ?_
    dsimp only [m5IntBaseArmC, compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5PrimChal1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl),
       by as_aux_lemma => kernel_rfl⟩
  · refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
    exact compNoDhB_liftM5Comp1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl)
  · refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
    exact compNoDhB_liftM5Comp1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl)
  · refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
    dsimp only [compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5Comp1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl), rfl⟩
  · refine compNoDhB_shadowBindC _ _ rfl rfl ?_ (by as_aux_lemma => kernel_rfl)
    dsimp only [compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5Comp1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl), rfl⟩
  · exact compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl)
  · exact compNoDhB_shadowArmC _ rfl rfl (by as_aux_lemma => kernel_rfl)
  · rfl
  · refine compNoDhB_shadowArmC _ rfl rfl ?_
    dsimp only [m5IntBaseArmC, compNoDhB]
    exact (Bool.and_eq_true _ _).mpr
      ⟨compNoDhB_liftM5PrimChal1_tlPrfHmac _ _ rfl (by as_aux_lemma => kernel_rfl),
       by as_aux_lemma => kernel_rfl⟩

private theorem prfHmac_cod_noDh (g : pqPrfHmacIface.Tag) :
    containsDhSecretsB (pqPrfHmacIface.cod g) = false := by
  rcases g with (t | t) | _
  · cases t <;> rfl
  · cases t <;> rfl
  · rfl

theorem m5IntHandle_noDhSecrets (S : Setup) (b : QueryBudget)
    (s : intShadowStHTy.denote) (q : (authCodec S).Q.denote)
    (v : ((authCodec S).R.denote × intShadowStHTy.denote))
    (hv : v ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle)
        (.cons s (.cons q .nil)))) :
    NoDhSecretsAuth v.1 := by
  have hEnv : EnvAvoidsDh (.cons s (.cons q .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ rfl s,
     avoidsDhSecrets_of_not_contains _ rfl q, trivial⟩
  have hv0 : v ∈ gsupp pqPrfHmacIface hmWorstAns
      (wireEval (prfHmacM5_1KeyKindProgH S b).handle (.cons s (.cons q .nil))) :=
    gsupp_canonPrfHmacC_nativeAnsAG tightWidths
      (fun t => by
        rcases t with t0 | fm
        · cases t0 <;> exact le_rfl
        · cases fm <;> exact le_rfl)
      (fun _ => le_rfl)
      (prfHmacM5_1KeyKindProgH S b).handle (intM5H_inRange S b).handle
      (.cons s (.cons q .nil)) hv
  have hAv := compNoDhB_sound
    (fun s0 => by cases s0 with | bool => rfl | index _ => rfl | base bs => cases bs <;> rfl)
    prfHmac_cod_noDh hmWorstAns (prfHmacM5_1KeyKindProgH S b).handle
    (.cons s (.cons q .nil)) hEnv (m5IntH_noDh_handle S b) v hv0
  exact noDhSecretsAuth_of_avoidsDh v.1 hAv.2.1

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps
