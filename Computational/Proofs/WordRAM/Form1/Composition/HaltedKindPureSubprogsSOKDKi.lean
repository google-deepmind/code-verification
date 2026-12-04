/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KindReach` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# `KEOK` Certificates for the `kindRed` `finish` & `kiQueryOk` Subprograms (`HaltedKindPureSubprogsSOKDKi`)

Untrusted, proofs only (`Computational/Proofs/`). Provides:

1. **`finishKind_kindOK`:** `KEOK` for `finishKindClampedE (onlineClampedBudget b) qStart (.fst .v0) .v1`
   under any precondition and for any budget `B` (the expression is op-free, so its dynamic work is
   `0`); the only static obligation is `Fits w nInst` for the `anyB` loop bound, discharged from
   `qStart ≤ qTot` and `Fits w (qTot + 2 ^ 33)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Ops Sig Ty Var atomicE2EOps atomicPureOps atomicSig)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy finishKindClampedE)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (exprOps_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KindReach)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp IsPureE2EOp exprUnInl
  exprUnInl_eval exprOps_exprUnInl)

/-! ## §1. Generic op-free helpers -/

section OpFree

private theorem loopX_eq_zero {α : Type} (K : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x, f x = 0) : loopX K xs f = 0 := by
  unfold loopX
  induction (xs.take K) with
  | nil => rfl
  | cons x tl ih => simp [hf x, ih]

private theorem foldrX_eq_zero {α β : Type} (f : α → β → β) {g : α → β → ℕ}
    (hg : ∀ x acc, g x acc = 0) : ∀ (xs : List α) (z : β), foldrX f g xs z = 0
  | [], _ => rfl
  | x :: xs, z => by
      simp [foldrX, hg, foldrX_eq_zero f hg xs z]

/-- Every op-free expression has zero dynamic work for every per-call weight. -/
theorem exprWork_eq_zero_of_noOps {S₀ : Sig} {O : Ops S₀}
    (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      ExprOps (fun _ => False) e → exprWork opX e ρ = 0
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _
  | _, _, .nat _, _, _ | _, _, .none, _, _ | _, _, .nil, _, _ => rfl
  | _, _, .op _ _, _, h => False.elim h.1
  | _, _, .mulK _ a, ρ, h | _, _, .divK _ a, ρ, h | _, _, .modK _ a, ρ, h
  | _, _, .not a, ρ, h | _, _, .fst a, ρ, h | _, _, .snd a, ρ, h
  | _, _, .inl a, ρ, h | _, _, .inr a, ρ, h | _, _, .some a, ρ, h
  | _, _, .len a, ρ, h | _, _, .tconst a, ρ, h =>
      exprWork_eq_zero_of_noOps opX a ρ h
  | _, _, .add a b, ρ, h | _, _, .sub a b, ρ, h | _, _, .lt a b, ρ, h
  | _, _, .eqN a b, ρ, h | _, _, .and a b, ρ, h | _, _, .pair a b, ρ, h
  | _, _, .cons a b, ρ, h | _, _, .take a b, ρ, h | _, _, .appendL _ a b, ρ, h
  | _, _, .tget a b, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX a ρ h.1, exprWork_eq_zero_of_noOps opX b ρ h.2]
  | _, _, .letE a b, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX a ρ h.1,
        exprWork_eq_zero_of_noOps opX b (.cons (a.eval ρ) ρ) h.2]
  | _, _, .ite c a b, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX c ρ h.1,
        exprWork_eq_zero_of_noOps opX a ρ h.2.1,
        exprWork_eq_zero_of_noOps opX b ρ h.2.2]
      rfl
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX e ρ h.1]
      cases e.eval ρ with
      | none => exact Nat.zero_add _ |>.trans (exprWork_eq_zero_of_noOps opX n ρ h.2.1)
      | some v =>
          exact Nat.zero_add _ |>.trans (exprWork_eq_zero_of_noOps opX s (.cons v ρ) h.2.2)
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX e ρ h.1]
      cases e.eval ρ with
      | inl x => exact Nat.zero_add _ |>.trans (exprWork_eq_zero_of_noOps opX l (.cons x ρ) h.2.1)
      | inr y => exact Nat.zero_add _ |>.trans (exprWork_eq_zero_of_noOps opX r (.cons y ρ) h.2.2)
  | _, _, .findB K l q, ρ, h | _, _, .anyB K l q, ρ, h | _, _, .mapB K l q, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX l ρ h.1,
        loopX_eq_zero K _ (fun x => exprWork_eq_zero_of_noOps opX q (.cons x ρ) h.2)]
  | _, _, .foldrB K l z f, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX l ρ h.1, exprWork_eq_zero_of_noOps opX z ρ h.2.1,
        foldrX_eq_zero _ (fun x acc => exprWork_eq_zero_of_noOps opX f _ h.2.2)]
  | _, _, .tset m i a, ρ, h => by
      dsimp only [exprWork]
      rw [exprWork_eq_zero_of_noOps opX m ρ h.1, exprWork_eq_zero_of_noOps opX i ρ h.2.1,
        exprWork_eq_zero_of_noOps opX a ρ h.2.2]

private theorem exprOps_mono {S₀ : Sig} {O : Ops S₀} {P Q : O.Op → Prop}
    (hPQ : ∀ o, P o → Q o) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (h : ExprOps P e) : ExprOps Q e :=
  Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono hPQ e h

/-- `exprFitsW` is invariant under the left projection `exprUnInl`. -/
theorem exprFitsW_exprUnInl {S₀ : Sig} {O₁ O₂ : Ops S₀} {w : ℕ}
    {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e)
    (ρ : Env Γ) :
    exprFitsW w enc (exprUnInl e h) ρ ↔ exprFitsW w enc e ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | op o a ih =>
    rcases o with o₁ | o₂
    · change (exprFitsW w enc (exprUnInl a h.2) ρ ∧
          Computational.Proofs.WordRAM.Compile.Interface.ValFitsW w enc (O₁.cod o₁)
            (O₁.eval o₁ ((exprUnInl a h.2).eval ρ)) ∧
          Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
            (O₁.ioW o₁ ((exprUnInl a h.2).eval ρ) + 1))) ↔
        (exprFitsW w enc a ρ ∧
          Computational.Proofs.WordRAM.Compile.Interface.ValFitsW w enc (O₁.cod o₁)
            (O₁.eval o₁ (a.eval ρ)) ∧
          Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
            (O₁.ioW o₁ (a.eval ρ) + 1)))
      rw [ih h.2 ρ, exprUnInl_eval a h.2 ρ]
    · exact nomatch h.1
  | mulK _ a ih =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ih h ρ, exprUnInl_eval a h ρ]
  | divK _ _ ih | modK _ _ ih =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ih h ρ]
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
    exact ih h ρ
  | add a b iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [iha h.1 ρ, ihb h.2 ρ, exprUnInl_eval a h.1 ρ, exprUnInl_eval b h.2 ρ]
  | cons _ l iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [iha h.1 ρ, ihb h.2 ρ, exprUnInl_eval l h.2 ρ]
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | take _ _ iha ihb | tget _ _ iha ihb | appendL _ _ _ iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [iha h.1 ρ, ihb h.2 ρ]
  | letE a _ iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [iha h.1 ρ, exprUnInl_eval a h.1 ρ, ihb h.2 (.cons (a.eval ρ) ρ)]
  | ite c _ _ ihc iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihc h.1 ρ, exprUnInl_eval c h.1 ρ]
    cases c.eval ρ
    · exact and_congr_right fun _ => ihb h.2.2 ρ
    · exact and_congr_right fun _ => iha h.2.1 ρ
  | caseOpt c _ _ ihc iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihc h.1 ρ, exprUnInl_eval c h.1 ρ]
    cases c.eval ρ with
    | none => exact and_congr_right fun _ => iha h.2.1 ρ
    | some x => exact and_congr_right fun _ => ihb h.2.2 (.cons x ρ)
  | caseSum c _ _ ihc iha ihb =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihc h.1 ρ, exprUnInl_eval c h.1 ρ]
    cases c.eval ρ with
    | inl x => exact and_congr_right fun _ => iha h.2.1 (.cons x ρ)
    | inr y => exact and_congr_right fun _ => ihb h.2.2 (.cons y ρ)
  | findB _ l _ ihl ihp | anyB _ l _ ihl ihp | mapB _ l _ ihl ihp =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihl h.1 ρ, exprUnInl_eval l h.1 ρ]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun x _ => ihp h.2 (.cons x ρ)
  | foldrB _ l z f ihl ihz ihf =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihl h.1 ρ, ihz h.2.1 ρ, exprUnInl_eval l h.1 ρ, exprUnInl_eval z h.2.1 ρ]
    have hf1 : (fun x acc => (exprUnInl f h.2.2).eval (.cons x (.cons acc ρ))) =
        (fun x acc => f.eval (.cons x (.cons acc ρ))) := by
      funext x acc; exact exprUnInl_eval f h.2.2 (.cons x (.cons acc ρ))
    rw [hf1]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    exact forall_congr' fun _ => forall_congr' fun _ =>
      imp_congr_right fun _ => ihf h.2.2 _
  | tset _ _ _ ihm ihi iha =>
    dsimp only [exprUnInl, exprFitsW]
    rw [ihm h.1 ρ, ihi h.2.1 ρ, iha h.2.2 ρ]

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
  {C : _root_.CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey}

theorem exprFitsW_pureifyExpr {w : ℕ}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (h : ExprOps IsPureE2EOp e) (ρ : Env Γ) :
    exprFitsW w enc (pureifyExpr e h) ρ ↔ exprFitsW w enc e ρ := by
  unfold pureifyExpr
  rw [exprFitsW_exprUnInl, exprFitsW_exprUnInl]

theorem exprOps_noOps_pureifyExpr
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (h : ExprOps IsPureE2EOp e)
    (h0 : ExprOps (fun _ => False) e) :
    ExprOps (fun _ => False) (pureifyExpr e h) := by
  unfold pureifyExpr
  refine exprOps_exprUnInl _ _ ?_
  refine exprOps_exprUnInl _ _ ?_
  exact exprOps_mono (fun _ hf => hf.elim) e h0

end OpFree

/-! ## §2. `finish`: `finishKindClampedE` -/

section Finish

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
  {C : _root_.CryptoGames.LibsignalSession.Crypto} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey}

/-- `finishKindClampedE` is op-free. -/
theorem finishKindClampedE_noOps (S : Setup) (b : QueryBudget) (qStart : ℕ) :
    ExprOps (fun _ => False)
      (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) b qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1) := by
  simp only [finishKindClampedE, Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishKindE,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, ExprOps,
    exprOps_renameM]
  simp [Computational.Proofs.E2E.Dsl.FreshnessSim.finishKindE,
    Computational.Proofs.E2E.Dsl.FreshnessSim.drvWonE,
    Computational.Proofs.E2E.Dsl.FreshnessSim.boolEqE,
    Computational.Proofs.E2E.Dsl.FreshnessSim.gsB,
    Computational.Proofs.E2E.Dsl.FreshnessSim.gsWin,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvB,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.miGs,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr,
    Expr.v0, Expr.v1, ExprOps]

/-- Static fits of `finishKindClampedE`: only the `anyB` loop bound `nInst` must fit. -/
theorem finishKindClampedE_fits (S : Setup) (b : QueryBudget) (qStart w : ℕ)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (hK : Fits w (min qStart (min b.q_total S.N_send_tot)))
    (ρ : Env [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) :
    exprFitsW w enc
      (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT)
        (encT := encT) b qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1) ρ := by
  simp only [finishKindClampedE, Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishKindE,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, exprFitsW]
  refine ⟨by simp [Expr.v0, Expr.v1, exprFitsW], ?_⟩
  generalize (Expr.eval _ ρ) = x
  refine (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.exprFitsW_renameM w enc _ _
    (Env.cons x Env.nil) _ (fun _ v => by cases v with | zero => rfl | succ v => nomatch v)).2 ?_
  simp only [Computational.Proofs.E2E.Dsl.FreshnessSim.finishKindE,
    Computational.Proofs.E2E.Dsl.FreshnessSim.drvWonE,
    Computational.Proofs.E2E.Dsl.FreshnessSim.boolEqE,
    Computational.Proofs.E2E.Dsl.FreshnessSim.gsB,
    Computational.Proofs.E2E.Dsl.FreshnessSim.gsWin,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvB,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.miGs,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.orE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr,
    exprFitsW, hK]
  simp only [ite_self, and_self, true_and]
  all_goals (try intro _ _)
  all_goals (try split)
  all_goals simp

end Finish

section FinishKEOK

/-- **`finish` certificate.** `finishKindClampedE` is op-free, so it is `KEOK` for any precondition,
any postcondition-free use and any budget; only the loop bound `nInst` must fit the word. -/
theorem finishKind_kindOK {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (b : QueryBudget) (qStart : ℕ)
    {P : Env [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool] → Prop} (B : ℕ)
    (hK : Fits w (min qStart (min b.q_total S.N_send_tot))) :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1)
      (fun _ _ => True) B := by
  have h0 := finishKindClampedE_noOps (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) S b qStart
  have hpure : ExprOps IsPureE2EOp
      (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) b qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1) :=
    exprOps_mono (fun _ hf => hf.elim) _ h0
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun _ _ _ => trivial) (fun ρ _ _ => ?_)
  · rw [exprFitsW_pureifyExpr]
    exact finishKindClampedE_fits S b qStart w _ hK ρ
  · rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)]
    exact Nat.zero_le B

end FinishKEOK

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
