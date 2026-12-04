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

Untrusted, proofs only (`Computational/Proofs/`). Provides, alongside D1's `HaltedKindSimExpr`
combinators:

1. **`lowerKindE_not_nq` / `lowerKindE_and_nq`:** the `qFree = false` lowerings
   `.bind (lowerKindE a) (.ret (.not (.var 0)))` and
   `.bind (lowerKindE a) (.bind (lowerKindE b).wk1 (.ret (.and (.var 1) (.var 0))))`.
2. **`KEOK.not` / `KEOK.and`:** compositional `KEOK` rules that handle both `qFree = true` and
   `qFree = false` internally (same shape as `KEOK.pair`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Primitives Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicE2EOps atomicPureOps atomicSig
  liftRen)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR RestQ guardQ liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK
  compOps_isPure_liftE_kind lowerKindE lowerKindE_pure pureifyComp pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK isPureE2EOp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface e2eKeyIndTargetIfaceR
  hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp IsPureE2EOp compOps_compUnInl
  compOps_isInl_of_pure compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)

/-! ## §1. Private renaming helpers (copied from `HaltedKindSimBase`, where they are private) -/

section Helpers

private theorem congrArg3 {α β γ δ : Type} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  subst ha hb hc; rfl

private theorem exprUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (e : Expr (Ops.sum O₁ O₂) Γ t)
      (h : ExprOps IsInlOp e)
      (h' : ExprOps IsInlOp (e.renameM ξ)),
      exprUnInl (e.renameM ξ) h' = (exprUnInl e h).renameM ξ := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op o a iha =>
      intro h h'
      rcases o with o₁ | _
      · exact congrArg (Expr.op o₁) (iha ξ h.2 h'.2)
      · exact nomatch h.1
  | mulK k a iha => intro h h'; exact congrArg (Expr.mulK k) (iha ξ h h')
  | divK k a iha => intro h h'; exact congrArg (Expr.divK k) (iha ξ h h')
  | modK k a iha => intro h h'; exact congrArg (Expr.modK k) (iha ξ h h')
  | not a iha => intro h h'; exact congrArg Expr.not (iha ξ h h')
  | fst a iha => intro h h'; exact congrArg Expr.fst (iha ξ h h')
  | snd a iha => intro h h'; exact congrArg Expr.snd (iha ξ h h')
  | inl a iha => intro h h'; exact congrArg Expr.inl (iha ξ h h')
  | inr a iha => intro h h'; exact congrArg Expr.inr (iha ξ h h')
  | some a iha => intro h h'; exact congrArg Expr.some (iha ξ h h')
  | len a iha => intro h h'; exact congrArg Expr.len (iha ξ h h')
  | tconst a iha => intro h h'; exact congrArg Expr.tconst (iha ξ h h')
  | add a b iha ihb => intro h h'; exact congrArg₂ Expr.add (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | sub a b iha ihb => intro h h'; exact congrArg₂ Expr.sub (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | lt a b iha ihb => intro h h'; exact congrArg₂ Expr.lt (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | eqN a b iha ihb => intro h h'; exact congrArg₂ Expr.eqN (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | and a b iha ihb => intro h h'; exact congrArg₂ Expr.and (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | pair a b iha ihb => intro h h'; exact congrArg₂ Expr.pair (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | cons a b iha ihb => intro h h'; exact congrArg₂ Expr.cons (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | take a b iha ihb => intro h h'; exact congrArg₂ Expr.take (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | appendL K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.appendL K) (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | tget a b iha ihb => intro h h'; exact congrArg₂ Expr.tget (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | letE a b iha ihb =>
      intro h h'; exact congrArg₂ Expr.letE (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | findB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.findB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | anyB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.anyB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | mapB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.mapB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | ite a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.ite (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1) (ihc ξ h.2.2 h'.2.2)
  | tset a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.tset (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1) (ihc ξ h.2.2 h'.2.2)
  | caseOpt a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.caseOpt (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1)
        (ihc (liftRen ξ) h.2.2 h'.2.2)
  | caseSum a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.caseSum (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2.1 h'.2.1)
        (ihc (liftRen ξ) h.2.2 h'.2.2)
  | foldrB K a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 (Expr.foldrB K) (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1)
        (ihc (liftRen (liftRen ξ)) h.2.2 h'.2.2)

private theorem compUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp (Ops.sum O₁ O₂) I Γ t)
      (h : CompOps IsInlOp c)
      (h' : CompOps IsInlOp (c.renameM ξ)),
      compUnInl (c.renameM ξ) h' = (compUnInl c h).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret e => intro h h'; exact congrArg Comp.ret (exprUnInl_renameM ξ e h h')
  | sample s e => intro h h'; exact congrArg (Comp.sample s) (exprUnInl_renameM ξ e h h')
  | query g e => intro h h'; exact congrArg (Comp.query g) (exprUnInl_renameM ξ e h h')
  | bind c k ihc ihk =>
      intro h h'; exact congrArg₂ Comp.bind (ihc ξ h.1 h'.1) (ihk (liftRen ξ) h.2 h'.2)
  | ite b c d ihc ihd =>
      intro h h'
      exact congrArg3 Comp.ite (exprUnInl_renameM ξ b h.1 h'.1)
        (ihc ξ h.2.1 h'.2.1) (ihd ξ h.2.2 h'.2.2)
  | caseOpt e n s ihn ihs =>
      intro h h'
      exact congrArg3 Comp.caseOpt (exprUnInl_renameM ξ e h.1 h'.1)
        (ihn ξ h.2.1 h'.2.1) (ihs (liftRen ξ) h.2.2 h'.2.2)
  | caseSum e l r ihl ihr =>
      intro h h'
      exact congrArg3 Comp.caseSum (exprUnInl_renameM ξ e h.1 h'.1)
        (ihl (liftRen ξ) h.2.1 h'.2.1) (ihr (liftRen ξ) h.2.2 h'.2.2)
  | iter n e body ihb =>
      intro h h'
      exact congrArg₂ (Comp.iter n) (exprUnInl_renameM ξ e h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | findM K l p ihp =>
      intro h h'
      exact congrArg₂ (Comp.findM K) (exprUnInl_renameM ξ l h.1 h'.1) (ihp (liftRen ξ) h.2 h'.2)
  | anyM K l p ihp =>
      intro h h'
      exact congrArg₂ (Comp.anyM K) (exprUnInl_renameM ξ l h.1 h'.1) (ihp (liftRen ξ) h.2 h'.2)
  | mapM K l f ihf =>
      intro h h'
      exact congrArg₂ (Comp.mapM K) (exprUnInl_renameM ξ l h.1 h'.1) (ihf (liftRen ξ) h.2 h'.2)
  | consumeFirstM K l p mk ihp =>
      intro h h'
      exact congrArg3 (Comp.consumeFirstM K) (exprUnInl_renameM ξ l h.1 h'.1)
        (ihp (liftRen ξ) h.2.1 h'.2.1) (exprUnInl_renameM (liftRen ξ) mk h.2.2 h'.2.2)
  | foldM K l z f ihf =>
      intro h h'
      exact congrArg3 (Comp.foldM K) (exprUnInl_renameM ξ l h.1 h'.1)
        (exprUnInl_renameM ξ z h.2.1 h'.2.1) (ihf (liftRen (liftRen ξ)) h.2.2 h'.2.2)

private theorem compUnInl_congr {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    {d₁ d₂ : Comp (Ops.sum O₁ O₂) I Γ t} (hd : d₁ = d₂)
    (p₁ : CompOps IsInlOp d₁) (p₂ : CompOps IsInlOp d₂) :
    compUnInl d₁ p₁ = compUnInl d₂ p₂ := by
  subst hd; rfl

private theorem pureifyComp_congr_renameM {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {c₁ : Comp (atomicE2EOps ℓ P C K decT encT) I Δ t}
    {c₂ : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t}
    (hc : c₁ = c₂.renameM ξ)
    (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = (pureifyComp c₂ h₂).renameM ξ := by
  subst hc
  dsimp only [pureifyComp]
  have hInner := compUnInl_renameM ξ c₂ (compOps_isInl_of_pure c₂ h₂).1
    (compOps_isInl_of_pure (c₂.renameM ξ) h₁).1
  have hpMid : CompOps IsInlOp
      ((compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1).renameM ξ) :=
    (compOps_renameM (compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1) ξ).2
      (compOps_compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1 (compOps_isInl_of_pure c₂ h₂).2)
  exact (compUnInl_congr hInner _ hpMid).trans
    (compUnInl_renameM ξ (compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1) _ hpMid)

private theorem inlR_renameM {S₀ : Sig} {O : Ops S₀} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    (I' : Iface S₀ T₁) (Rt : RestQ S₀ T₁) :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I' Γ t),
      Comp.inlR I' Rt (c.renameM ξ) = (Comp.inlR I' Rt c).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 ξ) (ih2 (liftRen ξ))
  | ite b _ _ ih1 ih2 => exact congrArg₂ (Comp.ite (b.renameM ξ)) (ih1 ξ) (ih2 ξ)
  | caseOpt e _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt (e.renameM ξ)) (ih1 ξ) (ih2 (liftRen ξ))
  | caseSum e _ _ ih1 ih2 =>
      exact congrArg₂ (Comp.caseSum (e.renameM ξ)) (ih1 (liftRen ξ)) (ih2 (liftRen ξ))
  | iter n e _ ih => exact congrArg (Comp.iter n (e.renameM ξ)) (ih (liftRen ξ))
  | findM K l _ ih => exact congrArg (Comp.findM K (l.renameM ξ)) (ih (liftRen ξ))
  | anyM K l _ ih => exact congrArg (Comp.anyM K (l.renameM ξ)) (ih (liftRen ξ))
  | mapM K l _ ih => exact congrArg (Comp.mapM K (l.renameM ξ)) (ih (liftRen ξ))
  | consumeFirstM K l _ mk ih =>
      exact congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (ih (liftRen ξ))
  | foldM K l z _ ih =>
      exact congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (ih (liftRen (liftRen ξ)))

private theorem pureifyComp_wk1 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t)
    (hc : CompOps IsPureE2EOp c) (hw : CompOps IsPureE2EOp (Comp.wk1 (a := a) c)) :
    pureifyComp (Comp.wk1 (a := a) c) hw = Comp.wk1 (a := a) (pureifyComp c hc) :=
  pureifyComp_congr_renameM (fun ⦃_⦄ v => Var.succ (u := a) v) rfl hw hc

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
      Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork W.f e ρ ≤ B := by
  have hf : exprFitsW w enc e ρ := h.sok.fits ρ hp hρ
  have hmem : e.eval ρ ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp I A
      (Computational.Proofs.WordRAM.Compile.Interface.wireEval (Comp.ret e : Comp O I Γ t) ρ) := by
    simp [Computational.Proofs.WordRAM.Compile.Interface.wireEval,
      Computational.Proofs.WordRAM.Compile.Interface.gsupp]
  exact ⟨hf, h.sok.post ρ hp hρ (e.eval ρ) hmem, h.sok.dyn ρ hp hρ⟩

end Helpers

/-! ## §2. `qFree = false` lowerings for `not` / `and` -/

section Lowerings

/-- Non-pure (`qFree = false`) `not` expression lowering. -/
theorem lowerKindE_not_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.not ea) = false) :
    lowerKindE S ℓ MP w hw (.not ea) =
      .bind (lowerKindE S ℓ MP w hw ea) (.ret (.not (.var .zero))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.not ea)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ea)) (.ret (.not (.var .zero))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    rfl
  dsimp only [lowerKindE]
  exact pureifyComp_eq_of_eq heq _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea, trivial⟩

/-- Non-pure (`qFree = false`) `and` expression lowering. -/
theorem lowerKindE_and_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (ea eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.and ea eb) = false) :
    lowerKindE S ℓ MP w hw (.and ea eb) =
      .bind (lowerKindE S ℓ MP w hw ea)
        (.bind (lowerKindE S ℓ MP w hw eb).wk1
          (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.and ea eb)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ea))
      (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb)))
        (.ret (.and (.var (.succ .zero)) (.var .zero)))) := by
    dsimp only [liftE, guardQ]
    simp only [hq, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR, Comp.wk1]
    rw [inlR_renameM]
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb),
     ⟨trivial, trivial⟩⟩).trans ?_
  dsimp only [pureifyComp, pureifyExpr, compUnInl, exprUnInl]
  refine congrArg (Comp.bind _)
    (congrArg (Comp.bind · (.ret (.and (.var (.succ .zero)) (.var .zero)))) ?_)
  exact pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w hw eb)
    ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb))

end Lowerings

/-! ## §3. `KEOK.not` / `KEOK.and` -/

section Rules

/-- Compositional `not` rule for `KEOK` (handles both `qFree = true` and `qFree = false`). -/
theorem KEOK.not {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    {ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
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
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqa
        rw [HaltedKindSimBase.pureifyExpr_eval (.not ea) hp ρ]
        exact hQ ρ _ hPρ hqa)
      (fun ρ hPρ hρ => (kindOK_ret_unpack ha ρ hPρ hρ).2.2)
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.not ea) = false :=
      Bool.eq_false_iff.2 hq
    unfold KEOK
    rw [lowerKindE_not_nq S ℓ MP w (hwPos hWin) ea hqf]
    refine (ha.bind (KindOK.ret _ _ _ (B := 0)
      (fun _ _ _ => by dsimp only [exprFitsW])
      (fun ρ' ⟨hP, hqa⟩ _ => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact hQ ρ x hP hqa)
      (fun _ _ _ => le_rfl))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Compositional `and` rule for `KEOK` (handles both `qFree = true` and `qFree = false`). -/
theorem KEOK.and {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    {ea eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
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
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqa hqb
        rw [HaltedKindSimBase.pureifyExpr_eval (.and ea eb) hp ρ]
        exact hQ ρ _ _ hPρ hqa hqb)
      (fun ρ hPρ hρ =>
        Nat.add_le_add (kindOK_ret_unpack ha ρ hPρ hρ).2.2 (kindOK_ret_unpack hb ρ hPρ hρ).2.2)
  · have hqf : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.and ea eb) = false :=
      Bool.eq_false_iff.2 hq
    unfold KEOK
    rw [lowerKindE_and_nq S ℓ MP w (hwPos hWin) ea eb hqf]
    refine (ha.bind ((hb.renameM (Q' := fun ρ' y => Qb (envTl ρ') y) (fun ⦃_⦄ v => .succ v)
      (fun ρ' ⟨hP, _⟩ hρ' => by
        rcases ρ' with _ | ⟨x, ρ⟩
        exact ⟨ρ, hP, hρ'.2, fun _ _ => rfl, fun _ h => h⟩)).bind
      (KindOK.ret _ _ _ (B := 0) (fun _ _ _ => by dsimp only [exprFitsW]; exact ⟨trivial, trivial⟩)
        (fun ρ'' ⟨⟨hP, hqa⟩, hqb⟩ _ => by
          rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩
          exact hQ ρ x y hP hqa hqb)
        (fun _ _ _ => le_rfl)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Vacuous `KEOK`: an unsatisfiable precondition certifies any expression at budget `0` (used for
the dead `some`-arms of branch-sensitive `caseOpt` / `ite`). -/
theorem KEOK.vacuous {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) (hP : ∀ ρ, ¬ P ρ) :
    KEOK S ℓ w cap MP hWin qc Q_dom P e Q B := by
  unfold KEOK
  exact ⟨⟨fun ρ hp _ => absurd hp (hP ρ), fun ρ hp _ _ _ => absurd hp (hP ρ),
    fun ρ hp _ => absurd hp (hP ρ)⟩, fun ρ hp _ => absurd hp (hP ρ)⟩

end Rules

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExprNqAnd
