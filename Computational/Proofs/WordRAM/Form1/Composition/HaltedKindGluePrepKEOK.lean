/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PrepFuel` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue
-- proof-setup: allow-public-import (`filterB` in exported `prepB` / `prepFuel`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK
-- proof-setup: allow-public-import (`SetupFits32` in exported statements)
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
-- proof-setup: allow-public-import (`isStruct` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Prep-walk glue fuel of the halted DR step (`HaltedKindGluePrepKEOK`, #67 H7 assembly)

Untrusted, proofs only. Proves the outer `prepLocalSmE2EE` `KEOK` walk and assembles
`PrepFuel` (`HaltedKindH7AsmGlue`):

* `pureCtrl_keok`: zero-work `KEOK` for control-only pure expressions (`initPrinOptE`, `isSomeE`,
  `isBobRecvSmQueryE`, `setInstMetaAcceptE`, `emptySmRespE` early returns);
* `listGetOpt_lift_keok` / `listSet_lift_keok`: zero-work `KEOK`s for lifted bounded list lookup
  and update (with membership postcondition on `listGetOptE`, fold-counter fits from
  `qStart + kindQTot + 2 ^ 33 < 2 ^ w` and clamped `idx ≤ 2 ^ (w - 2)`);
* `respNotRevealed_lift_keok` / `drvInstClean_lift_keok`: per-instance cleanliness check
  (`19200 * nCorr` dynamic steps under `SetupFits32 S`);
* `corrTbl_lift_keok` / `instIkACorr_lift_keok`: principal corruption table construction and
  `ikAPk` corruption scan (`41600 * q + 4800` dynamic steps using `(500, 2 ^ 17)` key shapes from
  `KindReach` and `blobEqExtra_pbytes_le`);
* `prepFuel_of_filter`: complete `PrepFuel` assembly parameterized by the `filterLocalSmQueryE`
  sub-walk (`HaltedKindGluePrepFilterKEOK`);
* `prepOuterB_le_1000_prepCost` and Regime A / Regime B witness theorems.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound sessionGameAnsBound
  sessionAnsSlack)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open _root_.ReductionDsl (Env Expr Ops Sig Ty Var atomicSig atomicE2EOps atomicPureOps
  AtomicPureOp bits)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra_pbytes_le)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp exprUnInl)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX foldrX_le_mul)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KindReach
  kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.appLiftE
  KEOK.conseq KEOK.ite)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKiQueryOkKEOKRo (isStruct
  KEOK.struct KEOK.mono KEOK.letEq KEOK.caseOptEq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd (KEOK.not KEOK.and)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
  (exprFitsW_pureifyExpr exprWork_eq_zero_of_noOps exprOps_noOps_pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (kindReach_iff
  kindDrvShpK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget
  onlineClampedBudget_q_total_le)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr castExprTy liftE2EOp
  liftPureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  wk1Expr_eval)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eLet eCaseOpt eCaseSum eAny orE isSomeE v
  ext_refl_wk ext_step_wk)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepFilterKEOK (SmQCtLe
  smQCtLe_of_qenc filterB filterLocalSmQuery_lift_keok)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eModelInstTy e2eInstMetaTy respNotRevealedE)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (e2eMirrorPrinEntryTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (emptySmRespE listGetOptE listSetE
  initPrinOptE isBobRecvSmQueryE setInstMetaAcceptE filterLocalSmQueryE)
open Computational.Proofs.E2E.Dsl.LocalSessionStep (corrTblOfListE instIkACorrTblE
  instIkACorrListE drvInstCleanDrvStateE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (prepLocalSmInTy prepLocalSmE2EE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stepCtx topT topE prepE
  nInstOf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue (Pre2 GlueHyps PrepFuel)

/-! ## §1. Budget constants & cost absorption -/

/-- Dynamic work of the outer `prepLocalSmE2EE` glue (all ops outside `filterLocalSmQueryE`):
`19200 * q` (`respNotRevealedE`), `4800 * q` (`corrTblOfListE`), and `36800 * q + 4800`
(`instIkACorrTblE`), where `q := (onlineClampedBudget b).q_total`. -/
@[expose] def prepOuterB (b : QueryBudget) : ℕ :=
  60800 * (onlineClampedBudget b).q_total + 4800

private theorem cost_le_ite_right {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Expr O Γ .bool) (a b : Expr O Γ t) : b.cost ≤ (Expr.ite c a b).cost := by
  dsimp only [Expr.cost]
  have := Nat.le_max_right a.cost b.cost
  omega

private theorem cost_le_caseOpt_some {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a t : Ty S₀}
    (e : Expr O Γ (.opt a)) (n : Expr O Γ t) (s : Expr O (a :: Γ) t) :
    s.cost ≤ (Expr.caseOpt e n s).cost := by
  dsimp only [Expr.cost]
  have := Nat.le_max_right n.cost s.cost
  omega

private theorem cost_le_letE_left {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {a t : Ty S₀}
    (x : Expr O Γ a) (b : Expr O (a :: Γ) t) : x.cost ≤ (Expr.letE x b).cost := by
  dsimp only [Expr.cost]; omega

/-- Every iteration of `instIkACorrTblE`'s `.anyB` executes `.pbytesEq 32 32` (`cost = 64`), so
`prepOuterB b` is absorbed by `1000 * (prepLocalSmE2EE …).cost` (`< 2%` of `51000 * cHandleOrig`). -/
theorem prepOuterB_le_1000_prepCost {S : Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {Pt : Type} {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (b : QueryBudget) (nInst : ℕ) :
    prepOuterB b ≤
      1000 * (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) nInst
        (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total).cost := by
  have hp64 : (e2eOps ℓ P C K decT encT).cost (.inl (.pbytesEq 32 32)) = 64 := rfl
  have hf1 : (e2eOps ℓ P C K decT encT).cost (.inl (.finVal S.N_id)) = 1 := rfl
  have hany : 64 * (onlineClampedBudget b).q_total + 5 ≤
      (instIkACorrListE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT)
        (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total
        (Γ := [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
        (.fst .v1) (.fst (.fst (.snd .v1)))
        (.fst (.snd (.fst .v2))) (.fst (.fst (.fst .v2)))).cost := by
    dsimp only [instIkACorrListE, instIkACorrTblE, eLet, orE, eAny, e2ePureOp, v,
      Expr.v1, Expr.v2, Expr.cost]
    rw [hp64, hf1]
    omega
  have hprep :
      (instIkACorrListE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT)
        (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total
        (Γ := [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
        (.fst .v1) (.fst (.fst (.snd .v1)))
        (.fst (.snd (.fst .v2))) (.fst (.fst (.fst .v2)))).cost ≤
      (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) nInst
        (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total).cost := by
    unfold prepLocalSmE2EE
    refine le_trans ?_ (cost_le_ite_right _ _ _)
    refine le_trans ?_ (cost_le_caseOpt_some _ _ _)
    refine le_trans ?_ (cost_le_caseOpt_some _ _ _)
    exact cost_le_letE_left _ _
  unfold prepOuterB
  omega

/-! ## §2. Control-only op-free expressions (`isPureCtrl`) -/

section PureCtrl

/-- Boolean recognizer for op-free expressions with no allocation/literal side conditions
(variables, constants `.unit`/`.bool`/`.none`/`.nil`, projections, injections, pairs, booleans,
`letE`, `ite`, `caseOpt`, `caseSum`, table ops). -/
def isPureCtrl {S₀ : Sig} {O : Ops S₀} :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => true
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .len a | _, _, .tconst a => isPureCtrl a
  | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .take a b | _, _, .tget a b | _, _, .letE a b =>
      isPureCtrl a && isPureCtrl b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .tset a b c => isPureCtrl a && isPureCtrl b && isPureCtrl c
  | _, _, _ => false

theorem isPureCtrl_noOps {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      isPureCtrl e = true → ExprOps (fun _ => False) e
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .none, _
  | _, _, .nil, _ => trivial
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h
  | _, _, .some a, h | _, _, .len a, h | _, _, .tconst a, h => isPureCtrl_noOps a h
  | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h | _, _, .and a b, h
  | _, _, .pair a b, h | _, _, .take a b, h | _, _, .tget a b, h | _, _, .letE a b, h => by
      simp only [isPureCtrl, Bool.and_eq_true] at h
      exact ⟨isPureCtrl_noOps a h.1, isPureCtrl_noOps b h.2⟩
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .tset a b c, h => by
      simp only [isPureCtrl, Bool.and_eq_true] at h
      exact ⟨isPureCtrl_noOps a h.1.1, isPureCtrl_noOps b h.1.2, isPureCtrl_noOps c h.2⟩
  | _, _, .nat _, h | _, _, .add _ _, h | _, _, .mulK _ _, h | _, _, .divK _ _, h
  | _, _, .modK _ _, h | _, _, .op _ _, h | _, _, .cons _ _, h | _, _, .appendL _ _ _, h
  | _, _, .findB _ _ _, h | _, _, .anyB _ _ _, h | _, _, .mapB _ _ _, h
  | _, _, .foldrB _ _ _ _, h => Bool.noConfusion h

theorem isPureCtrl_fits {S₀ : Sig} {O : Ops S₀} (w : ℕ)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      isPureCtrl e = true → ∀ ρ, exprFitsW w enc e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .none, _, _
  | _, _, .nil, _, _ => trivial
  | _, _, .not a, h, ρ | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ
  | _, _, .inr a, h, ρ | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
      isPureCtrl_fits w enc a h ρ
  | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ | _, _, .and a b, h, ρ
  | _, _, .pair a b, h, ρ | _, _, .take a b, h, ρ | _, _, .tget a b, h, ρ => by
      simp only [isPureCtrl, Bool.and_eq_true] at h
      exact ⟨isPureCtrl_fits w enc a h.1 ρ, isPureCtrl_fits w enc b h.2 ρ⟩
  | _, _, .letE a b, h, ρ => by
      simp only [isPureCtrl, Bool.and_eq_true] at h
      exact ⟨isPureCtrl_fits w enc a h.1 ρ, isPureCtrl_fits w enc b h.2 (.cons (a.eval ρ) ρ)⟩
  | _, _, .tset a b c, h, ρ => by
      simp only [isPureCtrl, Bool.and_eq_true] at h
      exact ⟨isPureCtrl_fits w enc a h.1.1 ρ, isPureCtrl_fits w enc b h.1.2 ρ,
        isPureCtrl_fits w enc c h.2 ρ⟩
  | _, _, .ite a b c, h, ρ => by
      simp only [isPureCtrl, Bool.and_eq_true] at h
      refine ⟨isPureCtrl_fits w enc a h.1.1 ρ, ?_⟩
      cases a.eval ρ
      · exact isPureCtrl_fits w enc c h.2 ρ
      · exact isPureCtrl_fits w enc b h.1.2 ρ
  | _, _, .caseOpt a b c, h, ρ => by
      simp only [isPureCtrl, Bool.and_eq_true] at h
      refine ⟨isPureCtrl_fits w enc a h.1.1 ρ, ?_⟩
      cases a.eval ρ with
      | none => exact isPureCtrl_fits w enc b h.1.2 ρ
      | some x => exact isPureCtrl_fits w enc c h.2 (.cons x ρ)
  | _, _, .caseSum a b c, h, ρ => by
      simp only [isPureCtrl, Bool.and_eq_true] at h
      refine ⟨isPureCtrl_fits w enc a h.1.1 ρ, ?_⟩
      cases a.eval ρ with
      | inl x => exact isPureCtrl_fits w enc b h.1.2 (.cons x ρ)
      | inr y => exact isPureCtrl_fits w enc c h.2 (.cons y ρ)
  | _, _, .nat _, h, _ | _, _, .add _ _, h, _ | _, _, .mulK _ _, h, _ | _, _, .divK _ _, h, _
  | _, _, .modK _ _, h, _ | _, _, .op _ _, h, _ | _, _, .cons _ _, h, _
  | _, _, .appendL _ _ _, h, _ | _, _, .findB _ _ _, h, _ | _, _, .anyB _ _ _, h, _
  | _, _, .mapB _ _ _, h, _ | _, _, .foldrB _ _ _ _, h, _ => Bool.noConfusion h

end PureCtrl

/-! ## §3. Leaf `KEOK` lemmas for `prepLocalSmE2EE` -/

section Leaves

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EE" => Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

private abbrev aop {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : AE Γ ((atomicPureOps ℓ Pt).dom o)) : AE Γ ((atomicPureOps ℓ Pt).cod o) :=
  Expr.op (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (.inl (.inl o)) a

private theorem env_get_zero_a {S₀ : Sig} {Γ₀ : List (Ty S₀)} {t₀ : Ty S₀}
    (x : t₀.denote) (ρ : Env Γ₀) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ_a {S₀ : Sig} {Γ₀ : List (Ty S₀)} {t₀ u₀ : Ty S₀}
    (x : u₀.denote) (ρ : Env Γ₀) (i : Var Γ₀ t₀) : (Env.cons x ρ).get (.succ i) = ρ.get i := rfl

omit [BitCodec Pt] in
private theorem fits_of_lt64 (hWin : RAMWordWindow w) {n : ℕ} (hn : n < 2 ^ 64) : Fits w n :=
  Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hWin.1)

omit [BitCodec Pt] in
private theorem fits_ioW (hWin : RAMWordWindow w) {X : ℕ} (hX : X ≤ 2 ^ 40) :
    Fits w (opFitsK * w * (X + 1)) := by
  refine fits_of_lt64 hWin (Nat.lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ hWin.2) (Nat.succ_le_succ hX)) ?_)
  simp only [opFitsK]; norm_num

omit [BitCodec Pt] in
private theorem bits_fin_div {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) : bits u.val / 256 = 0 := by
  have h1 : Nat.log 2 u.val ≤ Nat.log 2 (2 ^ 32) := Nat.log_mono_right (by omega)
  rw [Nat.log_pow (by norm_num)] at h1
  simp only [bits]
  omega

omit [BitCodec Pt] in
private theorem fin_val_fits (hWin : RAMWordWindow w) {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    Fits w u.val :=
  fits_of_lt64 hWin (by have := u.isLt; omega)

omit [BitCodec Pt] in
private theorem finVal_ioW {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    (atomicPureOps ℓ Pt).ioW (.finVal N) u = 2 := by
  have h : (atomicPureOps ℓ Pt).ioW (.finVal N) u =
      (bits u.val / 256 + 1) + (bits u.val / 256 + 1) := rfl
  rw [h, bits_fin_div hN u]

private theorem finVal_work {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    rkPureOpW ℓ Pt w (.finVal N) u = 4800 := by
  have h : rkPureOpW ℓ Pt w (.finVal N) u =
      1600 * 1 + 1600 * (atomicPureOps ℓ Pt).ioW (.finVal N) u := rfl
  rw [h, finVal_ioW (ℓ := ℓ) (Pt := Pt) hN u]

omit [BitCodec Pt] in
private theorem finEq_ioW {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N × Fin N) :
    (atomicPureOps ℓ Pt).ioW (.finEq N) a = 4 := by
  rcases a with ⟨x, y⟩
  have h : (atomicPureOps ℓ Pt).ioW (.finEq N) (x, y) =
      (1 + (bits x.val / 256 + 1) + (bits y.val / 256 + 1)) + 1 := rfl
  rw [h, bits_fin_div hN x, bits_fin_div hN y]

private theorem finEq_work {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N × Fin N) :
    rkPureOpW ℓ Pt w (.finEq N) a = 9600 := by
  have h : rkPureOpW ℓ Pt w (.finEq N) a =
      1600 * 2 + 1600 * (atomicPureOps ℓ Pt).ioW (.finEq N) a := rfl
  rw [h, finEq_ioW (ℓ := ℓ) (Pt := Pt) hN a]

private theorem pbytesEq32_ioW_le {pa pb : List UInt8}
    (ha : Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pa)
    (hb : Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pb) :
    (atomicPureOps ℓ Pt).ioW (.pbytesEq 32 32) (pa, pb) ≤ 1004 := by
  have ha1 : (pa.length + 31) / 32 ≤ 500 := ha.1
  have hb1 : (pb.length + 31) / 32 ≤ 500 := hb.1
  change (1 + ((pa.length + 31) / 32 + 1) + ((pb.length + 31) / 32 + 1)) + 1 ≤ 1004
  omega

private theorem pbytesEq32_work_le (hWin : RAMWordWindow w) {pa pb : List UInt8}
    (hb : Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pb) :
    rkPureOpW ℓ Pt w (.pbytesEq 32 32) (pa, pb) ≤ 32000 := by
  have hblen : (aEnc ℓ Pt (.pbytes 32) pb).length ≤ 2 ^ 17 := hb.2
  rw [aEnc_pbytes_length] at hblen
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  have hpb : pb.length ≤ 14563 := by omega
  have hmin : min pa.length pb.length ≤ 14563 := le_trans (Nat.min_le_right _ _) hpb
  have hdiv : min pa.length pb.length / w ≤ 14563 / 64 :=
    (Nat.div_le_div_left hWin.1 (by norm_num)).trans (Nat.div_le_div_right hmin)
  have hex := blobEqExtra_pbytes_le w pa pb
  dsimp only [rkPureOpW]
  omega

/-- Generic op-free leaf (`B = 0` or any `B`). -/
theorem noop_keok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : AE Γ t) (h0 : ExprOps (fun _ => False) e) {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  have hpure : ExprOps IsPureE2EOp e :=
    Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono (fun _ hf => hf.elim) e h0
  refine KEOK.pure e hpure (fun ρ hp hρ => ?_) (fun ρ hp _ => hq ρ hp) (fun ρ _ _ => ?_)
  · rw [exprFitsW_pureifyExpr]
    exact hfits ρ hp hρ
  · rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)]
    exact Nat.zero_le B

/-- One-line `KEOK` for any `isPureCtrl` expression. -/
theorem pureCtrl_keok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : AE Γ t) (hc : isPureCtrl e = true)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  noop_keok e (isPureCtrl_noOps e hc) (fun ρ _ _ => isPureCtrl_fits w (aEnc ℓ Pt) e hc ρ) hq

omit [BitCodec Pt] in
private theorem foldr_cnt_fst {α β : Type} (g : α → ℕ × β → β) (z : β) :
    ∀ l : List α, (l.foldr (fun y acc => (acc.1 + 1, g y acc)) (0, z)).1 = l.length
  | [] => rfl
  | _ :: l => by simp only [List.foldr_cons, foldr_cnt_fst g z l, List.length_cons]

omit [BitCodec Pt] in
private theorem foldr_cons_snd_len {α : Type} (f : α → ℕ × List α → α) :
    ∀ l : List α,
      (l.foldr (fun y acc => (acc.1 + 1, f y acc :: acc.2)) (0, [])).2.length = l.length
  | [] => rfl
  | _ :: l => by simp only [List.foldr_cons, List.length_cons, foldr_cons_snd_len f l]

omit [BitCodec Pt] in
private theorem foldr_opt_mem {α : Type} (p : α → ℕ × Option α → Bool) :
    ∀ (xs : List α) (y : α),
      (xs.foldr (fun x acc => (acc.1 + 1, if p x acc then some x else acc.2)) (0, none)).2 =
        some y → y ∈ xs
  | [], _, h => by simp at h
  | x :: xs, y, h => by
      rw [List.foldr_cons] at h
      dsimp only at h
      split at h
      · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (foldr_opt_mem p xs y h)

/-- Lifted `listGetOptE`: zero dynamic work; returns both exact evaluation and list membership. -/
theorem listGetOpt_lift_keok {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (K : ℕ) (lE : EE Γ (.list t)) (iE : EE Γ .nat)
    (hl : isPureCtrl (liftE2EExpr (Pt := Pt) lE) = true)
    (hi : isPureCtrl (liftE2EExpr (Pt := Pt) iE) = true)
    (hF : ∀ ρ, P ρ → Fits w (K + 1 + (liftE2EExpr (Pt := Pt) iE).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE)).eval ρ ∧
        (∀ x, y = some x → x ∈ (liftE2EExpr (Pt := Pt) lE).eval ρ)) 0 := by
  refine noop_keok _ ?_ (fun ρ hp _ => ?_) (fun ρ _ => ⟨rfl, fun x hx => ?_⟩)
  · simp only [listGetOptE, liftE2EExpr, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_true]
    exact ⟨isPureCtrl_noOps _ hl, isPureCtrl_noOps _ hi⟩
  · have hFle : ∀ m, m ≤ K + 1 + (liftE2EExpr (Pt := Pt) iE).eval ρ → Fits w m := fun m hm => by
      have := hF ρ hp; unfold Fits at this ⊢; omega
    have hK : Fits w K := hFle K (by omega)
    have h0 : Fits w 0 := hFle 0 (by omega)
    have h1 : Fits w 1 := hFle 1 (by omega)
    simp only [listGetOptE, liftE2EExpr, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
      Env.get, liftVar, isPureCtrl_fits w (aEnc ℓ Pt) _ hl ρ,
      isPureCtrl_fits w (aEnc ℓ Pt) _ hi ρ, foldr_cnt_fst, true_and, and_true, hK, h0, h1]
    intro j x _
    have htk := List.length_take_le K ((liftE2EExpr (Pt := Pt) lE).eval ρ)
    refine ⟨hFle _ (by simp only [List.length_drop]; omega),
      ⟨hFle _ (by simp only [List.length_drop]; omega),
        hFle _ (by simp only [List.length_drop]; omega)⟩, ?_⟩
    split <;> trivial
  · dsimp only [listGetOptE, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
      liftVar] at hx
    exact List.mem_of_mem_take (foldr_opt_mem _ _ x hx)

omit [BitCodec Pt] in
private theorem loopX_le_mul_mem {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map f).length • c :=
    List.sum_le_length_nsmul _ c (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hf x (List.mem_of_mem_take hx))
  rw [List.length_map, smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

/-- Minimal variable-only `KEOK` for the `respNotRevealedE` body on `p :: Δ`. -/
private theorem respNotRevealed_body_keok (hS : SetupFits32 S)
    {Δ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (liftTy (Pt := Pt)
      (.prod (e2eInstMetaTy S ℓ)
        (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv)))) :: Δ) → Prop}
    (nCorr : ℕ) (hFn : Fits w nCorr) :
    let pT := Ty.prod (e2eInstMetaTy S ℓ)
      (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
        (CryptoVerification.E2E.Costed.FinT S.N_recv)))
    let bodyE : AE (liftTy (Pt := Pt) pT :: Δ) .bool :=
      .caseOpt (.fst (.snd (.snd (.fst (.var .zero))))) (.bool false)
        (.caseOpt (.fst (.snd (.snd (.snd (.fst (.var (.succ .zero))))))) (.bool false)
          (.ite (.fst (.fst (.var (.succ (.succ .zero))))) (.bool true)
            (.not (.anyB nCorr (.snd (.var (.succ (.succ .zero))))
              (.and (aop (.finEq S.N_id)
                  (.pair (.fst (.var .zero)) (.var (.succ (.succ .zero)))))
                (aop (.finEq S.N_recv)
                  (.pair (.snd (.var .zero)) (.var (.succ .zero)))))))))
    KEOK S ℓ w cap MP hWin qc Q_dom P bodyE (fun ρ y => y = bodyE.eval ρ) (19200 * nCorr) := by
  intro pT bodyE
  have hpure : ExprOps IsPureE2EOp bodyE := by
    simp [bodyE, ExprOps, IsPureE2EOp]
  refine KEOK.pure bodyE hpure (fun ρ _ _ => ?_) (fun _ _ _ => rfl) (fun ρ _ _ => ?_)
  · match ρ with
    | .cons pVal ρ0 =>
      dsimp only [bodyE, aop, pureifyExpr, exprUnInl, exprFitsW, Expr.eval, env_get_zero_a,
        env_get_succ_a]
      refine ⟨trivial, ?_⟩
      cases pVal.1.2.2.1 with
      | none => trivial
      | some u =>
        dsimp only [env_get_zero_a, env_get_succ_a]
        refine ⟨trivial, ?_⟩
        cases pVal.1.2.2.2.1 with
        | none => trivial
        | some j =>
          dsimp only [env_get_zero_a, env_get_succ_a]
          refine ⟨trivial, ?_⟩
          refine (by intro Q d A B hA hB; cases d <;> assumption :
            ∀ {Q : Prop} {d : Decidable Q} {A B : Prop}, A → B → @ite Prop Q d A B) trivial ?_
          refine ⟨hFn, trivial, fun e _ => ?_⟩
          refine ⟨⟨⟨trivial, trivial⟩, trivial, ?_⟩,
            ⟨trivial, trivial⟩, trivial, ?_⟩
          · rw [finEq_ioW (ℓ := ℓ) (Pt := Pt) hS.1]
            exact fits_ioW hWin (by norm_num)
          · rw [finEq_ioW (ℓ := ℓ) (Pt := Pt) hS.2.1]
            exact fits_ioW hWin (by norm_num)
  · match ρ with
    | .cons pVal ρ0 =>
      dsimp only [bodyE, aop, pureifyExpr, exprUnInl, exprWork, Expr.eval, env_get_zero_a,
        env_get_succ_a]
      cases pVal.1.2.2.1 with
      | none => change 0 + 0 ≤ _; omega
      | some u =>
        cases pVal.1.2.2.2.1 with
        | none => change 0 + (0 + 0) ≤ _; omega
        | some j =>
          dsimp only [Option.elim]
          simp only [Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]
          refine (loopX_le_mul_mem nCorr 19200 pVal.2 (fun x _ => by
            rw [finEq_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1,
              finEq_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.2.1])).trans (by omega)

/-- Lifted `respNotRevealedE`: at most `19200 * nCorr` dynamic steps under `SetupFits32 S`. -/
theorem respNotRevealed_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr : ℕ) (hFn : Fits w nCorr)
    (imE : EE Γ (e2eInstMetaTy S ℓ))
    (revE : EE Γ (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (CryptoVerification.E2E.Costed.FinT S.N_recv))))
    (him : isPureCtrl (liftE2EExpr (Pt := Pt) imE) = true)
    (hrev : isPureCtrl (liftE2EExpr (Pt := Pt) revE) = true) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (respNotRevealedE nCorr imE revE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (respNotRevealedE nCorr imE revE)).eval ρ)
      (19200 * nCorr) := by
  have heq : liftE2EExpr (Pt := Pt) (respNotRevealedE nCorr imE revE) =
      .letE (.pair (liftE2EExpr (Pt := Pt) imE) (liftE2EExpr (Pt := Pt) revE))
        (.caseOpt (.fst (.snd (.snd (.fst (.var .zero))))) (.bool false)
          (.caseOpt (.fst (.snd (.snd (.snd (.fst (.var (.succ .zero))))))) (.bool false)
            (.ite (.fst (.fst (.var (.succ (.succ .zero))))) (.bool true)
              (.not (.anyB nCorr (.snd (.var (.succ (.succ .zero))))
                (.and (aop (.finEq S.N_id)
                    (.pair (.fst (.var .zero)) (.var (.succ (.succ .zero)))))
                  (aop (.finEq S.N_recv)
                    (.pair (.snd (.var .zero)) (.var (.succ .zero)))))))))) := rfl
  rw [heq]
  exact KEOK.mono (KEOK.letEq (Ba := 0) (Bb := 19200 * nCorr)
    (pureCtrl_keok _ (by simp [isPureCtrl, him, hrev]) (fun _ _ => rfl))
    (KEOK.conseq (respNotRevealed_body_keok hS nCorr hFn)
      (fun _ h _ => h)
      (fun ρ' y hp' _ hy => by
        match ρ' with
        | .cons pVal ρ0 =>
          dsimp only [envHd_cons, envTl_cons, Expr.eval] at hp' hy ⊢
          rw [← hp'.2]
          exact hy) le_rfl)) (by omega)

/-- Lifted `drvInstCleanDrvStateE`: `19200 * nCorr` dynamic steps. -/
theorem drvInstClean_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K nCorr : ℕ) (hFn : Fits w nCorr)
    (revE : EE Γ (.list (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
      (CryptoVerification.E2E.Costed.FinT S.N_recv))))
    (instsE : EE Γ (.list (e2eModelInstTy S ℓ)))
    (instMetaE : EE Γ (.list (e2eInstMetaTy S ℓ)))
    (ixE : EE Γ .nat)
    (hrev : isPureCtrl (liftE2EExpr (Pt := Pt) revE) = true)
    (hinsts : isPureCtrl (liftE2EExpr (Pt := Pt) instsE) = true)
    (hmetas : isPureCtrl (liftE2EExpr (Pt := Pt) instMetaE) = true)
    (hix : isPureCtrl (liftE2EExpr (Pt := Pt) ixE) = true)
    (hFK : ∀ ρ, P ρ → Fits w (K + 1 + (liftE2EExpr (Pt := Pt) ixE).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE K nCorr revE instsE instMetaE ixE))
      (fun ρ y => y =
        (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE K nCorr revE instsE instMetaE ixE)).eval ρ)
      (19200 * nCorr) := by
  unfold drvInstCleanDrvStateE eLet eCaseOpt
  dsimp only [v, ext_refl_wk, ext_step_wk, liftE2EExpr]
  refine KEOK.mono (KEOK.letEq (Ba := 0) (Bb := 19200 * nCorr)
    (pureCtrl_keok _ (by simp [isPureCtrl, hrev, hinsts, hmetas, hix]) (fun _ _ => rfl)) ?_)
    (by omega)
  refine KEOK.mono (KEOK.caseOptEq (Be := 0) (Bbody := 19200 * nCorr)
    (KEOK.conseq (listGetOpt_lift_keok K (.fst (.snd (.var .zero)))
        (.snd (.snd (.snd (.var .zero)))) rfl rfl (fun ρ' hp' => by
          match ρ' with
          | .cons x0 ρ0 =>
            obtain ⟨hP0, hx0⟩ := hp'
            dsimp only [envHd_cons, envTl_cons, Expr.eval] at hP0 hx0
            subst hx0
            exact hFK ρ0 hP0))
      (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
    (pureCtrl_keok _ rfl (fun ρ' hp' => by
      match ρ' with
      | .cons x0 ρ0 =>
        obtain ⟨⟨_, hx0⟩, hnone⟩ := hp'
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hx0 hnone ⊢
        subst hx0
        rw [← hnone])) ?_) (by omega)
  refine KEOK.mono (KEOK.caseOptEq (Be := 0) (Bbody := 19200 * nCorr)
    (KEOK.conseq (listGetOpt_lift_keok K (.fst (.snd (.snd (.var (.succ .zero)))))
        (.snd (.snd (.snd (.var (.succ .zero))))) rfl rfl (fun ρ'' hp'' => by
          match ρ'' with
          | .cons _ (.cons x0 ρ0) =>
            obtain ⟨⟨hP0, hx0⟩, _⟩ := hp''
            dsimp only [envHd_cons, envTl_cons, Expr.eval] at hP0 hx0
            subst hx0
            exact hFK ρ0 hP0))
      (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
    (pureCtrl_keok _ rfl (fun ρ'' hp'' => by
      match ρ'' with
      | .cons d (.cons x0 ρ0) =>
        obtain ⟨⟨⟨_, hx0⟩, hd⟩, hnone⟩ := hp''
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hx0 hd hnone ⊢
        subst hx0
        rw [← hd]
        dsimp only
        rw [← hnone])) ?_) (by omega)
  refine KEOK.mono (KEOK.and (Ba := 0) (Bb := 19200 * nCorr)
    (Qa := fun ρ3 b1 => b1 =
      (Expr.and (liftE2EExpr (Pt := Pt) (isSomeE (initPrinOptE (.fst (.var (.succ .zero))))))
        (.not (.fst (.snd (.var (liftVar .zero)))))).eval ρ3)
    (Qb := fun ρ3 b2 => b2 =
      (liftE2EExpr (Pt := Pt)
        (respNotRevealedE nCorr (.var .zero) (.fst (.var (.succ (.succ .zero)))))).eval ρ3)
    (pureCtrl_keok _ rfl (fun _ _ => rfl))
    (respNotRevealed_lift_keok hS nCorr hFn (.var .zero) (.fst (.var (.succ (.succ .zero))))
      rfl rfl)
    (fun ρ''' _ _ hP3 h1 h2 => by
      match ρ''' with
      | .cons im (.cons d (.cons x0 ρ0)) =>
        obtain ⟨⟨⟨_, hx0⟩, hd⟩, him⟩ := hP3
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hx0 hd him h1 h2 ⊢
        subst hx0 h1 h2
        rw [← hd]
        dsimp only
        rw [← him])) (by omega)

/-- Lifted `corrTblOfListE`: `4800 * nCorr` dynamic steps under `SetupFits32 S`. -/
theorem corrTbl_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr : ℕ) (hFn : Fits w nCorr)
    (cpE : EE Γ (.list (CryptoVerification.E2E.Costed.FinT S.N_id)))
    (hcp : isPureCtrl (liftE2EExpr (Pt := Pt) cpE) = true) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE)).eval ρ)
      (4800 * nCorr) := by
  have hpure : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE)) := by
    have h0 := isPureCtrl_noOps _ hcp
    have hpCp : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) cpE) :=
      Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono (fun _ hf => hf.elim) _ h0
    exact ⟨hpCp, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun _ _ _ => rfl) (fun ρ _ _ => ?_)
  · have hcpF : exprFitsW w (aEnc ℓ Pt) (pureifyExpr (liftE2EExpr (Pt := Pt) cpE) hpure.1) ρ := by
      rw [exprFitsW_pureifyExpr]; exact isPureCtrl_fits w (aEnc ℓ Pt) _ hcp ρ
    change Fits w nCorr ∧
      exprFitsW w (aEnc ℓ Pt) (pureifyExpr (liftE2EExpr (Pt := Pt) cpE) hpure.1) ρ ∧
      True ∧ _
    refine ⟨hFn, hcpF, trivial, fun _ u _ => ⟨trivial, ⟨trivial, fin_val_fits hWin hS.1 u, ?_⟩,
      trivial⟩⟩
    change Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.finVal S.N_id) u + 1))
    rw [finVal_ioW (ℓ := ℓ) (Pt := Pt) hS.1 u]
    exact fits_ioW hWin (by norm_num)
  · have hcpW : exprWork (rkPureOpW ℓ Pt w)
        (pureifyExpr (liftE2EExpr (Pt := Pt) cpE) hpure.1) ρ = 0 :=
      exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure.1 (isPureCtrl_noOps _ hcp))
    have heq : pureifyExpr (liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE)) hpure =
        .foldrB nCorr (pureifyExpr (liftE2EExpr (Pt := Pt) cpE) hpure.1)
          (.tconst (.bool false))
          (.tset (.var (.succ .zero)) (Expr.op (O := atomicPureOps ℓ Pt) (AtomicPureOp.finVal S.N_id) (.var .zero)) (.bool true)) := rfl
    rw [heq]
    dsimp only [exprWork]
    rw [hcpW, Nat.zero_add, Nat.mul_comm 4800 nCorr]
    apply foldrX_le_mul
    intro x _
    dsimp only [Expr.eval, env_get_zero_a]
    have hf := finVal_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 x
    omega

/-- Variable-only `KEOK` for the `eAny nPrins` scan inside `instIkACorrTblE`. -/
private theorem ikAny_var_keok (hS : SetupFits32 S) (nPrins : ℕ) (hFp : Fits w nPrins)
    {Δ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (liftTy (Pt := Pt) (.list (e2eMirrorPrinEntryTy S)) ::
      .tbl .bool :: .base (.pbytes 32) :: Δ) → Prop}
    (hPre : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) (envHd (envTl (envTl ρ))) ∧
      ∀ pe ∈ envHd ρ, Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pe.2) :
    let eScan : AE (liftTy (Pt := Pt) (.list (e2eMirrorPrinEntryTy S)) ::
        .tbl .bool :: .base (.pbytes 32) :: Δ) .bool :=
      .anyB nPrins (.var .zero)
        (.and (aop (.pbytesEq 32 32)
            (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))
          (.tget (.var (.succ (.succ .zero)))
            (aop (.finVal S.N_id) (.fst (.var .zero)))))
    KEOK S ℓ w cap MP hWin qc Q_dom P eScan (fun ρ y => y = eScan.eval ρ) (36800 * nPrins) := by
  intro eScan
  have hpure : ExprOps IsPureE2EOp eScan := by
    simp [eScan, ExprOps, IsPureE2EOp]
  refine KEOK.pure eScan hpure (fun ρ hp _ => ?_) (fun _ _ _ => rfl) (fun ρ hp _ => ?_)
  · match ρ with
    | .cons prVal (.cons ctVal (.cons ikVal ρ0)) =>
      obtain ⟨hikSat, hprSat⟩ := hPre _ hp
      dsimp only [envHd_cons, envTl_cons] at hikSat hprSat
      dsimp only [eScan, aop, pureifyExpr, exprUnInl, exprFitsW, Expr.eval, env_get_zero_a,
        env_get_succ_a]
      refine ⟨hFp, trivial, fun pe hpe => ?_⟩
      have hpeSat := hprSat pe (List.mem_of_mem_take hpe)
      refine ⟨⟨⟨trivial, trivial⟩, trivial,
          fits_ioW hWin ((pbytesEq32_ioW_le (Pt := Pt) hpeSat hikSat).trans (by norm_num))⟩,
        trivial, trivial, fin_val_fits hWin hS.1 pe.1, ?_⟩
      rw [finVal_ioW (ℓ := ℓ) (Pt := Pt) hS.1 pe.1]
      exact fits_ioW hWin (by norm_num)
  · match ρ with
    | .cons prVal (.cons ctVal (.cons ikVal ρ0)) =>
      obtain ⟨hikSat, hprSat⟩ := hPre _ hp
      dsimp only [envHd_cons, envTl_cons] at hikSat hprSat
      dsimp only [eScan, aop, pureifyExpr, exprUnInl, exprWork, Expr.eval, env_get_zero_a,
        env_get_succ_a]
      rw [Nat.zero_add]
      refine (loopX_le_mul_mem nPrins 36800 prVal (fun pe hpe => by
        have _ := hprSat pe hpe
        have hp1 := pbytesEq32_work_le (ℓ := ℓ) (Pt := Pt) hWin hikSat (pa := pe.2)
        have hp2 := finVal_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 pe.1
        omega)).trans (by omega)

/-- Variable-only `KEOK` for `.tget ct (finVal u)` on `u :: pr :: ct :: ik :: Δ`. -/
private theorem ikTgetFin_var_keok (hS : SetupFits32 S)
    {Δ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (Ty.base (S := atomicSig ℓ Pt) (.fin S.N_id) ::
      liftTy (Pt := Pt) (.list (e2eMirrorPrinEntryTy S)) :: .tbl .bool :: Δ) → Prop} :
    let eGet : AE (Ty.base (S := atomicSig ℓ Pt) (.fin S.N_id) ::
        liftTy (Pt := Pt) (.list (e2eMirrorPrinEntryTy S)) :: .tbl .bool :: Δ) .bool :=
      .tget (.var (.succ (.succ .zero))) (aop (.finVal S.N_id) (.var .zero))
    KEOK S ℓ w cap MP hWin qc Q_dom P eGet (fun ρ y => y = eGet.eval ρ) 4800 := by
  intro eGet
  have hpure : ExprOps IsPureE2EOp eGet := by
    simp [eGet, ExprOps, IsPureE2EOp]
  refine KEOK.pure eGet hpure (fun ρ _ _ => ?_) (fun _ _ _ => rfl) (fun ρ _ _ => ?_)
  · match ρ with
    | .cons u (.cons _ (.cons _ _)) =>
      dsimp only [eGet, aop, pureifyExpr, exprUnInl, exprFitsW, Expr.eval, env_get_zero_a,
        env_get_succ_a]
      refine ⟨trivial, trivial, fin_val_fits hWin hS.1 u, ?_⟩
      rw [finVal_ioW (ℓ := ℓ) (Pt := Pt) hS.1 u]
      exact fits_ioW hWin (by norm_num)
  · match ρ with
    | .cons u (.cons _ (.cons _ _)) =>
      dsimp only [eGet, aop, pureifyExpr, exprUnInl, exprWork, Expr.eval, env_get_zero_a,
        env_get_succ_a]
      rw [finVal_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 u]

/-- Lifted `instIkACorrListE`: `4800 * nCorr + (36800 * nPrins + 4800)` dynamic steps. -/
theorem instIkACorr_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr nPrins : ℕ)
    (hFc : Fits w nCorr) (hFp : Fits w nPrins)
    (sidE : EE Γ (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT S))
    (ikE : EE Γ (CryptoVerification.E2E.Costed.PB 32))
    (cpE : EE Γ (.list (CryptoVerification.E2E.Costed.FinT S.N_id)))
    (prE : EE Γ (.list (e2eMirrorPrinEntryTy S)))
    (hsid : isPureCtrl (liftE2EExpr (Pt := Pt) sidE) = true)
    (hik : isPureCtrl (liftE2EExpr (Pt := Pt) ikE) = true)
    (hcp : isPureCtrl (liftE2EExpr (Pt := Pt) cpE) = true)
    (hpr : isPureCtrl (liftE2EExpr (Pt := Pt) prE) = true)
    (hPre : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) ((liftE2EExpr (Pt := Pt) ikE).eval ρ) ∧
      ∀ pe ∈ (liftE2EExpr (Pt := Pt) prE).eval ρ,
        Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pe.2) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (liftE2EExpr (Pt := Pt) (instIkACorrListE nCorr nPrins sidE ikE cpE prE))
      (fun ρ y => y =
        (liftE2EExpr (Pt := Pt) (instIkACorrListE nCorr nPrins sidE ikE cpE prE)).eval ρ)
      (4800 * nCorr + (36800 * nPrins + 4800)) := by
  unfold instIkACorrListE instIkACorrTblE eLet orE eCaseOpt eAny e2ePureOp
  dsimp only [v, ext_refl_wk, ext_step_wk, liftE2EExpr, castExprTy, liftE2EOp, liftPureOp]
  have harg : KEOK S ℓ w cap MP hWin qc Q_dom P
      (.pair (liftE2EExpr (Pt := Pt) sidE)
        (.pair (liftE2EExpr (Pt := Pt) ikE)
          (.pair (liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE))
            (liftE2EExpr (Pt := Pt) prE))))
      (fun ρ x => x =
        ((liftE2EExpr (Pt := Pt) sidE).eval ρ,
         ((liftE2EExpr (Pt := Pt) ikE).eval ρ,
          ((liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE)).eval ρ,
           (liftE2EExpr (Pt := Pt) prE).eval ρ))))
      (4800 * nCorr) := by
    refine KEOK.conseq
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pair
        (pureCtrl_keok _ hsid (Q := fun ρ x => x = (liftE2EExpr (Pt := Pt) sidE).eval ρ)
          (B := 0) (fun _ _ => rfl))
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pair
          (pureCtrl_keok _ hik (Q := fun ρ x => x = (liftE2EExpr (Pt := Pt) ikE).eval ρ)
            (B := 0) (fun _ _ => rfl))
          (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.KEOK.pair
            (corrTbl_lift_keok hS nCorr hFc cpE hcp)
            (pureCtrl_keok _ hpr (Q := fun ρ x => x = (liftE2EExpr (Pt := Pt) prE).eval ρ)
              (B := 0) (fun _ _ => rfl)))))
      (fun _ h _ => h)
      (fun _ _ _ _ ⟨ha, hb, hc, hd⟩ => Prod.ext ha (Prod.ext hb (Prod.ext hc hd)))
      (by omega)
  refine KEOK.letEq harg ?_
  refine KEOK.mono (KEOK.letEq (Ba := 0) (Bb := 36800 * nPrins + 4800)
    (pureCtrl_keok _ rfl (fun _ _ => rfl)) ?_) (by omega)
  refine KEOK.mono (KEOK.letEq (Ba := 0) (Bb := 36800 * nPrins + 4800)
    (pureCtrl_keok _ rfl (fun _ _ => rfl)) ?_) (by omega)
  refine KEOK.mono (KEOK.letEq (Ba := 0) (Bb := 36800 * nPrins + 4800)
    (pureCtrl_keok _ rfl (fun _ _ => rfl)) ?_) (by omega)
  refine KEOK.mono (KEOK.letEq (Ba := 0) (Bb := 36800 * nPrins + 4800)
    (pureCtrl_keok _ rfl (fun _ _ => rfl)) ?_) (by omega)
  let e2eCtx4 : List (Ty (e2eSig ℓ)) :=
    .list (e2eMirrorPrinEntryTy S) ::
    .tbl .bool :: CryptoVerification.E2E.Costed.PB 32 ::
    Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT S ::
    .prod
      (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT S)
      (.prod (CryptoVerification.E2E.Costed.PB 32)
        (.prod (.tbl .bool) (.list (e2eMirrorPrinEntryTy S)))) :: Γ
  let ctx4 : List (Ty (atomicSig ℓ Pt)) := liftCtx (Pt := Pt) e2eCtx4
  let eL : AE ctx4 .bool :=
    .caseOpt (liftE2EExpr (Pt := Pt)
        (initPrinOptE (S := S) (Γ := e2eCtx4) (.var (.succ (.succ (.succ .zero))))))
      (.bool true)
      (.tget (.var (.succ (.succ .zero))) (aop (.finVal S.N_id) (.var .zero)))
  let eScan : AE ctx4 .bool :=
    .anyB nPrins (.var .zero)
      (.and (aop (.pbytesEq 32 32)
          (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero))))))
        (.tget (.var (.succ (.succ .zero)))
          (aop (.finVal S.N_id) (.fst (.var .zero)))))
  refine KEOK.conseq
    (KEOK.not
      (Qa := fun ρ4 b => b = ((!eL.eval ρ4) && (!eScan.eval ρ4)))
      (Q := fun ρ4 b => b = !((!eL.eval ρ4) && (!eScan.eval ρ4)))
      (KEOK.and (Ba := 4800) (Bb := 36800 * nPrins)
        (KEOK.not
          (Qa := fun ρ4 b => b = eL.eval ρ4)
          (Q := fun ρ4 b => b = (!eL.eval ρ4))
          (KEOK.mono (KEOK.caseOptEq (Be := 0) (Bbody := 4800)
            (pureCtrl_keok _ rfl (fun _ _ => rfl))
            (pureCtrl_keok _ rfl (fun ρ4 hp4 => by
              dsimp only [eL, Expr.eval]
              rw [← hp4.2]))
            (KEOK.conseq (ikTgetFin_var_keok hS)
              (fun _ h _ => h)
              (fun ρ5 y hp5 _ hy => by
                rcases ρ5 with _ | ⟨u, ρ4⟩
                dsimp only [eL, envHd_cons, envTl_cons, Expr.eval] at hp5 hy ⊢
                rw [← hp5.2]
                exact hy) le_rfl)) (by omega))
          (fun _ _ _ h => congrArg Bool.not h))
        (KEOK.not
          (Qa := fun ρ4 b => b = eScan.eval ρ4)
          (Q := fun ρ4 b => b = (!eScan.eval ρ4))
          (ikAny_var_keok hS nPrins hFp (fun ρ4 hp4 => by
            rcases ρ4 with _ | ⟨prVal, _ | ⟨ctVal, _ | ⟨ikVal, _ | ⟨sVal, _ | ⟨argsVal, ρ0⟩⟩⟩⟩⟩
            obtain ⟨⟨⟨⟨⟨hP0, hargs⟩, hs⟩, hikV⟩, hct⟩, hprV⟩ := hp4
            dsimp only [envHd_cons, envTl_cons, Expr.eval, env_get_zero_a, env_get_succ_a,
              liftVar] at hP0 hargs hs hikV hct hprV ⊢
            subst hargs hikV hprV
            exact hPre ρ0 hP0))
          (fun _ _ _ h => congrArg Bool.not h))
        (fun _ _ _ _ h1 h2 => by subst h1 h2; rfl))
      (fun _ _ _ h => congrArg Bool.not h))
    (fun _ h _ => h)
    (fun ρ4 y hp4 _ hy => by
      rcases ρ4 with _ | ⟨prVal, _ | ⟨ctVal, _ | ⟨ikVal, _ | ⟨sVal, _ | ⟨argsVal, ρ0⟩⟩⟩⟩⟩
      obtain ⟨⟨⟨⟨⟨_, hargs⟩, hs⟩, hikV⟩, hct⟩, hprV⟩ := hp4
      dsimp only [eL, eScan, envHd_cons, envTl_cons, Expr.eval, env_get_zero_a, env_get_succ_a,
        liftVar] at hargs hs hikV hct hprV hy ⊢
      subst hargs hs hikV hct hprV
      exact hy)
    (by omega)

private theorem KEOK.letEval {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE (a :: Γ) b} {Ba Bb : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea (fun ρ x => x = ea.eval ρ) Ba)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) eb
      (fun ρ' y => y = eb.eval ρ') Bb) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.letE ea eb)
      (fun ρ y => y = (Expr.letE ea eb).eval ρ) (Ba + Bb) :=
  KEOK.letEq ha (KEOK.conseq hb (fun _ h _ => h)
    (fun ρ' y hp' _ hy => by
      cases ρ' with
      | cons x ρ0 =>
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hp' hy ⊢
        rw [← hp'.2]; exact hy) le_rfl)

private theorem KEOK.caseOptEval {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ee : AE Γ (.opt a)} {en : AE Γ t} {es : AE (a :: Γ) t} {Be Bbody : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P ee (fun ρ x => x = ee.eval ρ) Be)
    (hn : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ none = ee.eval ρ) en
      (fun ρ y => y = en.eval ρ) Bbody)
    (hs : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ some (envHd ρ') = ee.eval (envTl ρ')) es
      (fun ρ' y => y = es.eval ρ') Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.caseOpt ee en es)
      (fun ρ y => y = (Expr.caseOpt ee en es).eval ρ) (Be + Bbody) :=
  KEOK.caseOptEq he
    (KEOK.conseq hn (fun _ h _ => h)
      (fun ρ y hp _ hy => by
        dsimp only [Expr.eval]; rw [← hp.2]; exact hy) le_rfl)
    (KEOK.conseq hs (fun _ h _ => h)
      (fun ρ' y hp' _ hy => by
        cases ρ' with
        | cons x ρ0 =>
          dsimp only [envHd_cons, envTl_cons, Expr.eval] at hp' hy ⊢
          rw [← hp'.2]; exact hy) le_rfl)

private theorem KEOK.iteEval {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ec : AE Γ .bool} {ea eb : AE Γ t} {Bc Bbody : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P ec (fun ρ x => x = ec.eval ρ) Bc)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea (fun ρ y => y = ea.eval ρ) Bbody)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P eb (fun ρ y => y = eb.eval ρ) Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.ite ec ea eb)
      (fun ρ y => y = (Expr.ite ec ea eb).eval ρ) (Bc + Bbody) :=
  KEOK.ite hc ha hb (fun ρ y _ =>
    ⟨fun hct hya => by
      change y = if ec.eval ρ = true then ea.eval ρ else eb.eval ρ
      rw [← hct]; simp only [↓reduceIte]; exact hya,
     fun hcf hyb => by
      change y = if ec.eval ρ = true then ea.eval ρ else eb.eval ρ
      rw [← hcf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hyb⟩)

end Leaves

/-! ## §4. `qenc` session-index clamp & `PrepFuel` assembly -/

/-- `qenc t = .inr p` clamps the session index: `p.1 ≤ 2 ^ (w - 2)`. -/
theorem qenc_idx_le {S : Setup} {ℓ w : ℕ} {Pt : Type} {t : (BhG S ℓ).Domain}
    {p : (Ty.prod .nat (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.smQT (ℓ := ℓ)))).denote}
    (h : (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr p) : p.1 ≤ 2 ^ (w - 2) := by
  rcases t with a | ⟨i, sq⟩
  · rcases a with _ | ⟨_⟩ <;> cases h
  · rw [← Sum.inr.inj h]; exact Nat.min_le_right _ _

/-- Total dynamic budget of `prepE` (`prepOuterB b + filterB nIO`). -/
@[expose] def prepB (b : QueryBudget) (nIO : ℕ) : ℕ :=
  prepOuterB b + filterB nIO

section Main

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop)
  (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)

set_option maxHeartbeats 800000 in
omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] qs G in
/-- Minimal-frame `KEOK` for `liftE2EExpr (prepLocalSmE2EE …)` on `[liftTy (prepLocalSmInTy S ℓ)]`. -/
private theorem prepLocalSm_min_keok (hS : SetupFits32 S) (k : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hℓ : ℓ < 10 ^ 6)
    (hFqOn : Fits w (onlineClampedBudget b).q_total)
    (hFitIdx : ∀ idx : ℕ, idx ≤ 2 ^ (w - 2) →
      Fits w (nInstOf S (onlineClampedBudget b) qStart + 1 + idx))
    (hFw : Fits w (16 * w * (sessionIOBound ℓ qep n + 4 * ℓ + 2 ^ 23))) :
    KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MP) hWin qc Q_dom
      (fun ρ1 : Env [liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)] =>
        Sat (aEnc ℓ Pt) (drvTy S ℓ Pt)
          (kindDrvShpK S ℓ (sessionIOBound ℓ qep n) k) (envHd ρ1).1 ∧
        (envHd ρ1).2.1 ≤ 2 ^ (w - 2) ∧
        SmQCtLe ℓ Pt (sessionIOBound ℓ qep n) (envHd ρ1).2.2)
      (liftE2EExpr (Pt := Pt)
        (prepLocalSmE2EE (S := S) (P := (mpArgsOfBundle MP).P) (C := (mpArgsOfBundle MP).sp.C)
          (K := (mpArgsOfBundle MP).sp.K) (decT := (mpArgsOfBundle MP).sp.decT)
          (encT := (mpArgsOfBundle MP).sp.encT)
          (nInstOf S (onlineClampedBudget b) qStart)
          (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total))
      (fun ρ1 y => y = (liftE2EExpr (Pt := Pt)
        (prepLocalSmE2EE (S := S) (P := (mpArgsOfBundle MP).P) (C := (mpArgsOfBundle MP).sp.C)
          (K := (mpArgsOfBundle MP).sp.K) (decT := (mpArgsOfBundle MP).sp.decT)
          (encT := (mpArgsOfBundle MP).sp.encT)
          (nInstOf S (onlineClampedBudget b) qStart)
          (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total)).eval ρ1)
      (prepB b (sessionIOBound ℓ qep n)) := by
  unfold prepLocalSmE2EE
  dsimp only [liftE2EExpr]
  refine KEOK.mono
    (B := 19200 * (onlineClampedBudget b).q_total +
      (41600 * (onlineClampedBudget b).q_total + 4800 + filterB (sessionIOBound ℓ qep n)))
    (KEOK.iteEval (Bc := 19200 * (onlineClampedBudget b).q_total)
      (Bbody := 41600 * (onlineClampedBudget b).q_total + 4800 + filterB (sessionIOBound ℓ qep n))
      (KEOK.not
        (Qa := fun ρ1 flag => flag = (liftE2EExpr (Pt := Pt)
          (drvInstCleanDrvStateE (S := S) (P := (mpArgsOfBundle MP).P)
            (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
            (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT)
            (nInstOf S (onlineClampedBudget b) qStart) (onlineClampedBudget b).q_total
            (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
            (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0)))).eval ρ1)
        (Q := fun ρ1 flag => flag = (Expr.not (liftE2EExpr (Pt := Pt)
          (drvInstCleanDrvStateE (S := S) (P := (mpArgsOfBundle MP).P)
            (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
            (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT)
            (nInstOf S (onlineClampedBudget b) qStart) (onlineClampedBudget b).q_total
            (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
            (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0))))).eval ρ1)
        (drvInstClean_lift_keok (Γ := [prepLocalSmInTy S ℓ])
          hS (nInstOf S (onlineClampedBudget b) qStart)
          (onlineClampedBudget b).q_total hFqOn
          (.fst (.fst (.snd (.snd (.fst .v0))))) (.fst (.snd (.snd (.snd (.fst .v0)))))
          (.fst (.snd (.snd (.snd (.snd (.fst .v0)))))) (.fst (.snd .v0))
          rfl rfl rfl rfl (fun ρ1 hp1 => by
            match ρ1 with
            | .cons inp _ => exact hFitIdx _ hp1.2.1))
        (fun _ _ _ h => congrArg Bool.not h))
      (pureCtrl_keok _ rfl (fun _ _ => rfl))
      ?_)
    (by unfold prepB prepOuterB; omega)
  refine KEOK.mono (B := 0 + (41600 * (onlineClampedBudget b).q_total + 4800 +
      filterB (sessionIOBound ℓ qep n)))
    (KEOK.caseOptEval (Be := 0)
      (Bbody := 41600 * (onlineClampedBudget b).q_total + 4800 + filterB (sessionIOBound ℓ qep n))
      (KEOK.conseq (listGetOpt_lift_keok (Γ := [prepLocalSmInTy S ℓ])
          (nInstOf S (onlineClampedBudget b) qStart)
          (.fst (.snd (.snd (.snd (.fst .v0))))) (.fst (.snd .v0))
          rfl rfl (fun ρ1 hp1 => by
            match ρ1 with
            | .cons inp _ => exact hFitIdx _ hp1.2.1))
        (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
      (pureCtrl_keok _ rfl (fun _ _ => rfl))
      ?_) (by omega)
  refine KEOK.mono (B := 0 + (41600 * (onlineClampedBudget b).q_total + 4800 +
      filterB (sessionIOBound ℓ qep n)))
    (KEOK.caseOptEval (Be := 0)
      (Bbody := 41600 * (onlineClampedBudget b).q_total + 4800 + filterB (sessionIOBound ℓ qep n))
      (KEOK.conseq (listGetOpt_lift_keok (Γ := [e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
          (nInstOf S (onlineClampedBudget b) qStart)
          (.fst (.snd (.snd (.snd (.snd (.fst .v1)))))) (.fst (.snd .v1))
          rfl rfl (fun ρ2 hp2 => by
            match ρ2 with
            | .cons _ (.cons inp _) => exact hFitIdx _ hp2.1.2.1))
        (fun _ h _ => h) (fun _ _ _ _ h => h.1) le_rfl)
      (pureCtrl_keok _ rfl (fun _ _ => rfl))
      ?_) (by omega)
  refine KEOK.mono
    (B := (4800 * (onlineClampedBudget b).q_total +
      (36800 * (onlineClampedBudget b).q_total + 4800)) + filterB (sessionIOBound ℓ qep n))
    (KEOK.letEval
      (Ba := 4800 * (onlineClampedBudget b).q_total +
        (36800 * (onlineClampedBudget b).q_total + 4800))
      (Bb := filterB (sessionIOBound ℓ qep n))
      (instIkACorr_lift_keok
        (Γ := [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
        hS (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total
        hFqOn hFqOn (.fst .v1) (.fst (.fst (.snd .v1))) (.fst (.snd (.fst .v2)))
        (.fst (.fst (.fst .v2))) rfl rfl rfl rfl (fun ρ3 hp3 => by
          match ρ3 with
          | .cons _ (.cons d (.cons inp _)) =>
            obtain ⟨⟨hPin, hdGet⟩, _⟩ := hp3
            dsimp only [envHd_cons, envTl_cons] at hPin hdGet
            have hdMem : d ∈ inp.1.2.2.2.1 := by
              dsimp only [listGetOptE, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                Env.get, liftVar] at hdGet
              exact List.mem_of_mem_take (foldr_opt_mem _ _ d hdGet.symm)
            have hdSat := hPin.1.2.2.2.1.2 d hdMem
            have hprList := hPin.1.1.1.2
            exact ⟨hdSat.2.1.1, fun pe hpe => (hprList pe hpe).2⟩))
      ?_) (by omega)
  refine KEOK.mono (B := 0 + filterB (sessionIOBound ℓ qep n))
    (KEOK.iteEval (Bc := 0) (Bbody := filterB (sessionIOBound ℓ qep n))
      (pureCtrl_keok _ rfl (fun _ _ => rfl))
      (KEOK.mono (B := 0) (noop_keok _ ?_ (fun ρ4 hp4 _ => ?_) (fun _ _ => rfl)) (Nat.zero_le _))
      ?_) (by omega)
  · simp [emptySmRespE, listSetE, setInstMetaAcceptE, liftE2EExpr, ExprOps,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  · match ρ4 with
    | .cons _ (.cons _ (.cons _ (.cons inp _))) =>
      obtain ⟨⟨⟨hPin, _⟩, _⟩, _⟩ := hp4
      dsimp only [envHd_cons, envTl_cons] at hPin
      have hFle : ∀ m0, m0 ≤ nInstOf S (onlineClampedBudget b) qStart + 1 + inp.2.1 →
          Fits w m0 := fun m0 hm0 => by
        have := hFitIdx inp.2.1 hPin.2.1; unfold Fits at this ⊢; omega
      have hK : Fits w (nInstOf S (onlineClampedBudget b) qStart) := hFle _ (by omega)
      have h0 : Fits w 0 := hFle 0 (by omega)
      have h1 : Fits w 1 := hFle 1 (by omega)
      simp only [emptySmRespE, listSetE, setInstMetaAcceptE, liftE2EExpr, exprFitsW,
        Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get, liftVar,
        foldr_cnt_fst, foldr_cons_snd_len, true_and, and_true, hK, h0, h1]
      intro j x _
      have htk := List.length_take_le (nInstOf S (onlineClampedBudget b) qStart)
        inp.1.2.2.2.2.1
      refine ⟨hFle _ (by simp only [List.length_drop]; omega),
        ⟨⟨hFle _ (by simp only [List.length_drop]; omega),
          hFle _ (by simp only [List.length_drop]; omega)⟩, ?_⟩,
        hFle _ (by simp only [List.length_drop]; omega)⟩
      split <;> trivial
  · refine KEOK.mono (B := 0 + filterB (sessionIOBound ℓ qep n))
      (KEOK.caseOptEval (Be := 0) (Bbody := filterB (sessionIOBound ℓ qep n))
        (pureCtrl_keok _ rfl (fun _ _ => rfl))
        (pureCtrl_keok _ rfl (fun _ _ => rfl))
        ?_) (by omega)
    refine KEOK.mono (B := filterB (sessionIOBound ℓ qep n) + 0)
      (KEOK.caseOptEval (a := liftTy (Pt := Pt) CryptoVerification.E2E.Costed.smQT)
        (Be := filterB (sessionIOBound ℓ qep n)) (Bbody := 0)
        (filterLocalSmQuery_lift_keok (MP := mpArgsOfBundle MP)
          (Γ := [Computational.Proofs.E2E.Dsl.M2Interfaces.e2eGsTy ℓ, .bool,
            e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
          hWin hS hPt hℓ hFw
          (.fst .v2) (.fst .v3) (.fst (.snd .v3)) (.snd (.snd .v4))
          rfl rfl rfl rfl (fun ρ5 hp5 => by
            match ρ5 with
            | .cons _ (.cons _ (.cons _ (.cons d (.cons inp _)))) =>
              obtain ⟨⟨⟨⟨hPin, hdGet⟩, _⟩, _⟩, _⟩ := hp5
              dsimp only [envHd_cons, envTl_cons] at hPin hdGet
              have hdMem : d ∈ inp.1.2.2.2.1 := by
                dsimp only [listGetOptE, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
                  Env.get, liftVar] at hdGet
                exact List.mem_of_mem_take (foldr_opt_mem _ _ d hdGet.symm)
              have hdSat := hPin.1.2.2.2.1.2 d hdMem
              exact ⟨hdSat.1, hdSat.2.1, hPin.2.2⟩))
        (pureCtrl_keok _ rfl (fun _ _ => rfl))
        (pureCtrl_keok _ rfl (fun _ _ => rfl))) (by omega)

attribute [local irreducible] prepLocalSmE2EE

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **(A2) Closed `PrepFuel` certificate** at `prepB b (sessionIOBound ℓ qep n)` under
`SetupFits32 S`. -/
theorem prepFuel (hS : SetupFits32 S) :
    PrepFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G
      (prepB b (sessionIOBound ℓ qep n)) := by
  intro hG m Γ'
  obtain ⟨hPt, hℓ, hFq, hFw⟩ := hG
  have hFqOn : Fits w (onlineClampedBudget b).q_total := by
    have h1 : (onlineClampedBudget b).q_total ≤ b.q_total := onlineClampedBudget_q_total_le b
    have h2 : b.q_total ≤ kindQTot b qStart qs := by unfold kindQTot; omega
    unfold Fits at hFq ⊢; omega
  have hFitIdx : ∀ idx : ℕ, idx ≤ 2 ^ (w - 2) →
      Fits w (nInstOf S (onlineClampedBudget b) qStart + 1 + idx) := by
    intro idx hidx
    have hK : nInstOf S (onlineClampedBudget b) qStart ≤ qStart := Nat.min_le_left _ _
    have hQ : qStart ≤ kindQTot b qStart qs := by unfold kindQTot; omega
    have hw : 64 ≤ w := hWin.1
    have h4 : 2 ^ w = 2 ^ (w - 2) * 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have h33 : (2 : ℕ) ^ 33 = 8589934592 := by norm_num
    unfold Fits at hFq ⊢
    rw [h4] at hFq ⊢
    rw [h33] at hFq
    generalize 2 ^ (w - 2) = a at hidx hFq ⊢
    omega
  have harg : KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MP) hWin qc Q_dom
      (Pre2 S ℓ MP qep w n b qStart qs G m)
      (.pair (.fst (.fst .v0)) (.snd .v0) :
        Expr (atomicE2EOps ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
          (mpArgsOfBundle MP).sp.K (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT)
          (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
      (fun ρ x => x = ((envHd ρ).1.1, (envHd ρ).2) ∧
        Sat (aEnc ℓ Pt) (drvTy S ℓ Pt)
          (kindDrvShpK S ℓ (sessionIOBound ℓ qep n) (kindQTot b qStart qs - (m + 1))) x.1 ∧
        x.2.1 ≤ 2 ^ (w - 2) ∧ SmQCtLe ℓ Pt (sessionIOBound ℓ qep n) x.2.2) 0 := by
    refine KEOK.struct _ rfl (fun ρ hp => ?_)
    match ρ with
    | .cons top (.cons qPair (.cons sPair ρrest)) =>
      obtain ⟨⟨⟨_, hR, t, htLen, htEnc⟩, _⟩, htop⟩ := hp
      dsimp only [envHd_cons, envTl_cons, topE, Expr.eval, Expr.v0, Expr.v1, Env.get] at hR htEnc htop ⊢
      subst htop
      have hShp := ((kindReach_iff S ℓ (sessionIOBound ℓ qep n) b qStart
        (kindQTot b qStart qs) (m + 1) sPair).1 hR).1.1
      exact ⟨rfl, hShp, qenc_idx_le htEnc, smQCtLe_of_qenc htLen htEnc⟩
  have hbody := prepLocalSm_min_keok S ℓ MP qep w n hWin b qStart qc Q_dom hS
    (kindQTot b qStart qs - (m + 1)) hPt hℓ hFqOn hFitIdx hFw
  refine KEOK.mono (B := 0 + prepB b (sessionIOBound ℓ qep n))
    (KEOK.appLiftE (Ba := 0)
      (Bf := prepB b (sessionIOBound ℓ qep n)) harg
      (KEOK.conseq hbody (fun _ h _ => by rcases h with ⟨_, _, _, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        (fun _ _ _ _ h => h) le_rfl)
      (fun ρ x y _ hQa hQb => by
        dsimp only [prepE, HaltedKindStepWalk.stOps,
          Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps,
          Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps,
          Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux.appLiftE, Expr.eval]
        rw [hQa.1] at hQb
        rw [wk1Expr_eval]
        rcases ρ with _ | ⟨_, _⟩
        exact hQb)) (by omega)

end Main

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK
