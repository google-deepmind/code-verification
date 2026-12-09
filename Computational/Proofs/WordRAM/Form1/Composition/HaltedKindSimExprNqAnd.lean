/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# `KEOK` Rules for Boolean `not` / `and` (`HaltedKindSimExprNqAnd`)

Untrusted, proofs only.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Primitives Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicE2EOps atomicSig liftRen)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR RestQ guardQ liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK
  compOps_isPure_liftE_kind lowerKindE lowerKindE_pure pureifyComp pureifyExpr_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp IsPureE2EOp compOps_compUnInl
  compOps_isInl_of_pure compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envTl)

/-! ## §1. Private renaming & unpacking helpers -/

section Helpers

private theorem exprUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) (h' : ExprOps IsInlOp (e.renameM ξ)),
      exprUnInl (e.renameM ξ) h' = (exprUnInl e h).renameM ξ := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op o _ iha =>
    intro h h'; rcases o with o₁ | _
    · exact congrArg (Expr.op o₁) (iha ξ h.2 h'.2)
    · exact nomatch h.1
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha | inl _ iha
  | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
    intro h h'; dsimp only [Expr.renameM, exprUnInl]; rw [iha ξ h h']
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    intro h h'; dsimp only [Expr.renameM, exprUnInl]; rw [iha ξ h.1 h'.1, ihb ξ h.2 h'.2]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
    intro h h'; dsimp only [Expr.renameM, exprUnInl]; rw [iha ξ h.1 h'.1, ihb (liftRen ξ) h.2 h'.2]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
    intro h h'; dsimp only [Expr.renameM, exprUnInl]
    rw [iha ξ h.1 h'.1, ihb ξ h.2.1 h'.2.1, ihc ξ h.2.2 h'.2.2]
  | caseOpt _ _ _ iha ihb ihc =>
    intro h h'; dsimp only [Expr.renameM, exprUnInl]
    rw [iha ξ h.1 h'.1, ihb ξ h.2.1 h'.2.1, ihc (liftRen ξ) h.2.2 h'.2.2]
  | caseSum _ _ _ iha ihb ihc =>
    intro h h'; dsimp only [Expr.renameM, exprUnInl]
    rw [iha ξ h.1 h'.1, ihb (liftRen ξ) h.2.1 h'.2.1, ihc (liftRen ξ) h.2.2 h'.2.2]
  | foldrB _ _ _ _ iha ihb ihc =>
    intro h h'; dsimp only [Expr.renameM, exprUnInl]
    rw [iha ξ h.1 h'.1, ihb ξ h.2.1 h'.2.1, ihc (liftRen (liftRen ξ)) h.2.2 h'.2.2]

private theorem compUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c) (h' : CompOps IsInlOp (c.renameM ξ)),
      compUnInl (c.renameM ξ) h' = (compUnInl c h).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret e | sample _ e | query _ e =>
    intro h h'; dsimp only [Comp.renameM, compUnInl]; rw [exprUnInl_renameM ξ e h h']
  | bind _ _ ihc ihk =>
    intro h h'; dsimp only [Comp.renameM, compUnInl]; rw [ihc ξ h.1 h'.1, ihk (liftRen ξ) h.2 h'.2]
  | ite b _ _ ihc ihd =>
    intro h h'; dsimp only [Comp.renameM, compUnInl]
    rw [exprUnInl_renameM ξ b h.1 h'.1, ihc ξ h.2.1 h'.2.1, ihd ξ h.2.2 h'.2.2]
  | caseOpt e _ _ ihn ihs =>
    intro h h'; dsimp only [Comp.renameM, compUnInl]
    rw [exprUnInl_renameM ξ e h.1 h'.1, ihn ξ h.2.1 h'.2.1, ihs (liftRen ξ) h.2.2 h'.2.2]
  | caseSum e _ _ ihl ihr =>
    intro h h'; dsimp only [Comp.renameM, compUnInl]
    rw [exprUnInl_renameM ξ e h.1 h'.1, ihl (liftRen ξ) h.2.1 h'.2.1, ihr (liftRen ξ) h.2.2 h'.2.2]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    intro h h'; dsimp only [Comp.renameM, compUnInl]
    rw [exprUnInl_renameM ξ e h.1 h'.1, ih (liftRen ξ) h.2 h'.2]
  | consumeFirstM _ l _ mk ihp =>
    intro h h'; dsimp only [Comp.renameM, compUnInl]
    rw [exprUnInl_renameM ξ l h.1 h'.1, ihp (liftRen ξ) h.2.1 h'.2.1,
      exprUnInl_renameM (liftRen ξ) mk h.2.2 h'.2.2]
  | foldM _ l z _ ihf =>
    intro h h'; dsimp only [Comp.renameM, compUnInl]
    rw [exprUnInl_renameM ξ l h.1 h'.1, exprUnInl_renameM ξ z h.2.1 h'.2.1,
      ihf (liftRen (liftRen ξ)) h.2.2 h'.2.2]

private theorem compUnInl_congr {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} {d₁ d₂ : Comp (Ops.sum O₁ O₂) I Γ t}
    (hd : d₁ = d₂) (p₁ : CompOps IsInlOp d₁) (p₂ : CompOps IsInlOp d₂) :
    compUnInl d₁ p₁ = compUnInl d₂ p₂ := by
  subst hd; rfl

private theorem pureifyComp_wk1 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t)
    (hc : CompOps IsPureE2EOp c) (hw : CompOps IsPureE2EOp (Comp.wk1 (a := a) c)) :
    pureifyComp (Comp.wk1 (a := a) c) hw = Comp.wk1 (a := a) (pureifyComp c hc) := by
  let ξ : ∀ ⦃u⦄, Var Γ u → Var (a :: Γ) u := fun ⦃_⦄ v => Var.succ v
  dsimp only [pureifyComp, Comp.wk1]
  have hInner := compUnInl_renameM ξ c (compOps_isInl_of_pure c hc).1
    (compOps_isInl_of_pure (c.renameM ξ) hw).1
  have hpMid : CompOps IsInlOp ((compUnInl c (compOps_isInl_of_pure c hc).1).renameM ξ) :=
    (compOps_renameM _ ξ).2 (compOps_compUnInl c _ (compOps_isInl_of_pure c hc).2)
  exact (compUnInl_congr hInner _ hpMid).trans (compUnInl_renameM ξ _ _ hpMid)

private theorem inlR_renameM {S₀ : Sig} {O : Ops S₀} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    (I' : Iface S₀ T₁) (Rt : RestQ S₀ T₁) :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I' Γ t),
      Comp.inlR I' Rt (c.renameM ξ) = (Comp.inlR I' Rt c).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 ξ) (ih2 (liftRen ξ))
  | ite b _ _ ih1 ih2 => exact congrArg₂ (Comp.ite (b.renameM ξ)) (ih1 ξ) (ih2 ξ)
  | caseOpt e _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt (e.renameM ξ)) (ih1 ξ) (ih2 (liftRen ξ))
  | caseSum e _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum (e.renameM ξ)) (ih1 (liftRen ξ)) (ih2 (liftRen ξ))
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    dsimp only [Comp.renameM, Comp.inlR]; rw [ih (liftRen ξ)]
  | consumeFirstM _ _ _ _ ih => dsimp only [Comp.renameM, Comp.inlR]; rw [ih (liftRen ξ)]
  | foldM _ _ _ _ ih => dsimp only [Comp.renameM, Comp.inlR]; rw [ih (liftRen (liftRen ξ))]

private theorem pureifyComp_eq_of_eq {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t}
    (hc : c₁ = c₂) (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = pureifyComp c₂ h₂ := by
  subst hc; rfl

private theorem kindOK_ret_unpack {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred I}
    {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : Computational.Proofs.WordRAM.Compile.DynSites.SiteD O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc A Q_dom W P (.ret e) Q B) (ρ : Env Γ)
    (hp : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc e ρ ∧ Q ρ (e.eval ρ) ∧
      Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork W.f e ρ ≤ B :=
  ⟨h.sok.fits ρ hp hρ, h.sok.post ρ hp hρ (e.eval ρ) (by simp [wireEval, gsupp]), h.sok.dyn ρ hp hρ⟩

end Helpers

/-! ## §2. `KEOK.not` / `KEOK.and` / `KEOK.vacuous` -/

section Rules

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
    (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
  {Γ : List (Ty (atomicSig ℓ Pt))}

local notation "E2EO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

theorem KEOK.not {P : Env Γ → Prop} {ea : Expr E2EO Γ .bool}
    {Qa : Env Γ → Bool → Prop} {Q : Env Γ → Bool → Prop} {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba)
    (hQ : ∀ ρ x, P ρ → Qa ρ x → Q ρ (!x)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.not ea) Q Ba := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.not ea) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.not ea) hq
    have hpa : ExprOps IsPureE2EOp ea := hp
    unfold KEOK at ha ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.not ea) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => (kindOK_ret_unpack ha ρ hPρ hρ).1)
      (fun ρ hPρ hρ => by
        have hqa := (kindOK_ret_unpack ha ρ hPρ hρ).2.1
        rw [pureifyExpr_eval] at hqa; rw [pureifyExpr_eval (.not ea) hp ρ]; exact hQ ρ _ hPρ hqa)
      (fun ρ hPρ hρ => (kindOK_ret_unpack ha ρ hPρ hρ).2.2)
  · have hqf := Bool.eq_false_iff.2 hq
    have heq : Comp.inlR
        (Computational.Proofs.ReductionDsl.OpQuery.withOpQ
          (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
          (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP)
          (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _))
        (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (keyIndSpec S))
        (liftE _ _ _ _ (.not ea)) =
      .bind (Comp.inlR _ _ (liftE _ _ _ _ ea)) (.ret (.not (.var .zero))) := by
      dsimp only [liftE, guardQ]; simp only [hqf, Bool.false_eq_true, ↓reduceIte]; rfl
    have hL : lowerKindE S ℓ MP w (hwPos hWin) (.not ea) =
        .bind (lowerKindE S ℓ MP w (hwPos hWin) ea) (.ret (.not (.var .zero))) :=
      pureifyComp_eq_of_eq heq _ ⟨compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) ea, trivial⟩
    unfold KEOK; rw [hL]
    exact (ha.bind (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by dsimp only [exprFitsW])
      (fun | .cons x ρ, ⟨hP, hqa⟩, _ => hQ ρ x hP hqa)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KEOK.and {P : Env Γ → Prop} {ea eb : Expr E2EO Γ .bool}
    {Qa Qb : Env Γ → Bool → Prop} {Q : Env Γ → Bool → Prop} {Ba Bb : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Ba)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P eb Qb Bb)
    (hQ : ∀ ρ x y, P ρ → Qa ρ x → Qb ρ y → Q ρ (x && y)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.and ea eb) Q (Ba + Bb) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.and ea eb) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.and ea eb) hq
    have hpa : ExprOps IsPureE2EOp ea := hp.1
    have hpb : ExprOps IsPureE2EOp eb := hp.2
    unfold KEOK at ha hb ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) eb hpb] at hb
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.and ea eb) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => ⟨(kindOK_ret_unpack ha ρ hPρ hρ).1, (kindOK_ret_unpack hb ρ hPρ hρ).1⟩)
      (fun ρ hPρ hρ => by
        have hqa := (kindOK_ret_unpack ha ρ hPρ hρ).2.1
        have hqb := (kindOK_ret_unpack hb ρ hPρ hρ).2.1
        rw [pureifyExpr_eval] at hqa hqb; rw [pureifyExpr_eval (.and ea eb) hp ρ]
        exact hQ ρ _ _ hPρ hqa hqb)
      (fun ρ hPρ hρ =>
        Nat.add_le_add (kindOK_ret_unpack ha ρ hPρ hρ).2.2 (kindOK_ret_unpack hb ρ hPρ hρ).2.2)
  · have hqf := Bool.eq_false_iff.2 hq
    have hL : lowerKindE S ℓ MP w (hwPos hWin) (.and ea eb) =
        .bind (lowerKindE S ℓ MP w (hwPos hWin) ea)
          (.bind (lowerKindE S ℓ MP w (hwPos hWin) eb).wk1
            (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
      have heq : Comp.inlR
          (Computational.Proofs.ReductionDsl.OpQuery.withOpQ
            (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
            (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (keyIndSpec S))
            (modelRawTbl ℓ Pt (keyIndSpec S) MP)
            (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _))
          (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (keyIndSpec S))
          (liftE (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
            (Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (keyIndSpec S))
            (modelRawTbl ℓ Pt (keyIndSpec S) MP)
            (Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _) (.and ea eb)) =
          .bind (Comp.inlR _ _ (liftE _ _ _ _ ea))
            (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb)))
              (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
        dsimp only [liftE, guardQ]; simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        dsimp only [Comp.inlR, Comp.wk1]; rw [inlR_renameM]
      refine (pureifyComp_eq_of_eq heq _
        ⟨compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) ea,
         (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb),
         ⟨trivial, trivial⟩⟩).trans ?_
      dsimp only [pureifyComp, compUnInl]
      exact congrArg (Comp.bind _) (congrArg (Comp.bind · _)
        (pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb)
          ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w (hwPos hWin) eb))))
    unfold KEOK; rw [hL]
    exact (ha.bind ((hb.renameM (Q' := fun ρ' y => Qb (envTl ρ') y) (fun ⦃_⦄ v => .succ v)
      (fun | .cons _ ρ, ⟨hP, _⟩, hρ' => ⟨ρ, hP, hρ'.2, fun _ _ => rfl, fun _ h => h⟩)).bind
      (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by dsimp only [exprFitsW]; exact ⟨trivial, trivial⟩)
        (fun | .cons y (.cons x ρ), ⟨⟨hP, hqa⟩, hqb⟩, _ => hQ ρ x y hP hqa hqb)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KEOK.vacuous {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr E2EO Γ t) (Q : Env Γ → t.denote → Prop) (B : ℕ) (hP : ∀ ρ, ¬ P ρ) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B :=
  ⟨⟨fun ρ hp _ => absurd hp (hP ρ), fun ρ hp _ _ _ => absurd hp (hP ρ),
    fun ρ hp _ => absurd hp (hP ρ)⟩, fun ρ hp _ => absurd hp (hP ρ)⟩

end Rules

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
