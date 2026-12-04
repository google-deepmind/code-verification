/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KESuppNF` in exported combinator statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp
-- proof-setup: allow-public-import (`KESuppNF.of_qFree` reused from the sibling expression file)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK

/-!
# Extra `KESuppNF` combinators: `findB`, `cons`, `appendL`, `nil` (`HaltedKindKSuppExtra`, #66 Track B)

Untrusted, proofs only. Generic NF support-triple rules for expression nodes that may contain tabled
ops. They carry no size, fits or cost content. (`pair`/`ite`/`caseOpt` live in the canonical
`HaltedKindKSuppCong`; `some`/`fst`/`snd`/`letE`/`of_qFree` in `HaltedKindKSuppExpr`.)

* `lowerKindE_cons_nq` / `lowerKindE_appendL_nq`: the `qFree = false` lowerings
  `.bind (lowerKindE a) (.bind (lowerKindE b).wk1 (.ret (· (.var 1) (.var 0))))`.
* `KESuppNF.findB_nq` (`qFree … = false`) / `KESuppNF.findB` (`qFree`-agnostic): every found element
  is a member of the `K`-prefix of some support point of the list argument.
* `KESuppNF.cons{,_nq}` / `KESuppNF.appendL{,_nq}`: the output is built from support points of the
  components (`x :: l`, resp. `(l₁ ++ l₂).take K`). `KESuppNF.nil`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExtra

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Primitives Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicE2EOps atomicSig liftRen)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR RestQ guardQ liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_findML_mem)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (compOps_isPure_liftE_kind
  lowerKindE lowerKindE_findB_nq pureifyComp pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface e2eKeyIndTargetIfaceR)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp IsPureE2EOp compOps_compUnInl
  compOps_isInl_of_pure compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (CSuppNF.bind CSuppNF.ret
  CSuppNF.wk1 KESuppNF eval_v0_envHd kESuppNF_iff_cSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.of_qFree
  eval_mem_supp_of_qFree)

/-! ## §1. Private renaming helpers (copied from `HaltedKindSimExprNqAnd`, where they are private) -/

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

end Helpers

/-! ## §2. `qFree = false` lowerings for `cons` / `appendL` -/

section Lowerings

/-- Non-pure (`qFree = false`) `cons` expression lowering. -/
theorem lowerKindE_cons_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a) (eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons ea eb) = false) :
    lowerKindE S ℓ MP w hw (.cons ea eb) =
      .bind (lowerKindE S ℓ MP w hw ea)
        (.bind (lowerKindE S ℓ MP w hw eb).wk1
          (.ret (.cons (.var (.succ .zero)) (.var .zero)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.cons ea eb)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ea))
      (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb)))
        (.ret (.cons (.var (.succ .zero)) (.var .zero)))) := by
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
    (congrArg (Comp.bind · (.ret (.cons (.var (.succ .zero)) (.var .zero)))) ?_)
  exact pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w hw eb)
    ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb))

/-- Non-pure (`qFree = false`) `appendL` expression lowering. -/
theorem lowerKindE_appendL_nq (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} (K : ℕ)
    (ea eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL K ea eb) = false) :
    lowerKindE S ℓ MP w hw (.appendL K ea eb) =
      .bind (lowerKindE S ℓ MP w hw ea)
        (.bind (lowerKindE S ℓ MP w hw eb).wk1
          (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))) := by
  have heq : Comp.inlR
      (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
      (e2eRest ℓ Pt (keyIndSpec S))
      (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
        (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw))
        (.appendL K ea eb)) =
    .bind (Comp.inlR _ _ (liftE _ _ _ _ ea))
      (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb)))
        (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))) := by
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
    (congrArg (Comp.bind · (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))) ?_)
  exact pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w hw eb)
    ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb))

end Lowerings

/-! ## §3. Rules -/

section Rules

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}

set_option hygiene false in
/-- Local abbreviation for the E2E op set (section-variable capture). -/
local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

variable {A : _root_.Computational.Proofs.WordRAM.Compile.Interface.AnsPred
  (compKindIface S ℓ Pt MP w hw)}

/-- **`findB`** whose list / predicate may contain tabled ops (`lowerKindE_findB_nq`): every
found element lies in the `K`-prefix of a support point of the list argument. -/
theorem KESuppNF.findB_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (K : ℕ) (el : Expr KO Γ (.list a)) (ep : Expr KO (a :: Γ) .bool)
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.findB K el ep) = false)
    {Rl : Env Γ → (Ty.list a).denote → Prop}
    (hl : KESuppNF S ℓ MP w hw A P el Rl) :
    KESuppNF S ℓ MP w hw A P (.findB K el ep)
      (fun ρ y => ∃ l, Rl ρ l ∧ ∀ v, y = some v → v ∈ l.take K) := by
  refine kESuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindE_findB_nq S ℓ MP w hw K el ep hq]
  refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 hl) ?_
  intro ρ' hp y hy
  refine ⟨envHd ρ', hp.2, fun v hv => ?_⟩
  subst hv
  simp only [wireEval] at hy
  have hmem := gsupp_findML_mem A _ _ v hy
  rwa [eval_v0_envHd] at hmem

/-- **`findB`** (both `qFree` cases). -/
theorem KESuppNF.findB {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (K : ℕ) {el : Expr KO Γ (.list a)} {ep : Expr KO (a :: Γ) .bool}
    {Rl : Env Γ → (Ty.list a).denote → Prop}
    (hl : KESuppNF S ℓ MP w hw A P el Rl) :
    KESuppNF S ℓ MP w hw A P (.findB K el ep)
      (fun ρ y => ∃ l, Rl ρ l ∧ ∀ v, y = some v → v ∈ l.take K) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.findB K el ep) = true
  · obtain ⟨hql, -⟩ := Bool.and_eq_true_iff.1 hq
    refine KESuppNF.of_qFree hq fun ρ hp => ⟨el.eval ρ, hl ρ hp _ (eval_mem_supp_of_qFree hql ρ),
      fun v hv => ?_⟩
    simp only [Expr.eval] at hv
    exact List.mem_of_find?_eq_some hv
  · exact KESuppNF.findB_nq K el ep (Bool.eq_false_iff.2 hq) hl

/-- **`cons`** whose components may contain tabled ops (`lowerKindE_cons_nq`). -/
theorem KESuppNF.cons_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (ex : Expr KO Γ a) (el : Expr KO Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons ex el) = false)
    {Rx : Env Γ → a.denote → Prop} {Rl : Env Γ → (Ty.list a).denote → Prop}
    (hx : KESuppNF S ℓ MP w hw A P ex Rx) (hl : KESuppNF S ℓ MP w hw A P el Rl) :
    KESuppNF S ℓ MP w hw A P (.cons ex el)
      (fun ρ y => ∃ x l, Rx ρ x ∧ Rl ρ l ∧ y = x :: l) := by
  refine kESuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindE_cons_nq S ℓ MP w hw ex el hq]
  refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 hx)
    (CSuppNF.bind ((CSuppNF.wk1 (kESuppNF_iff_cSuppNF.1 hl)).conseq (fun _ h => h.1)
      fun _ _ _ h => h) (CSuppNF.ret _ fun ρ'' hp => ?_))
  match ρ'', hp with
  | .cons _ (.cons _ _), hp => exact ⟨_, _, hp.1.2, hp.2, rfl⟩

/-- **`cons`** (both `qFree` cases). -/
theorem KESuppNF.cons {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ex : Expr KO Γ a} {el : Expr KO Γ (.list a)}
    {Rx : Env Γ → a.denote → Prop} {Rl : Env Γ → (Ty.list a).denote → Prop}
    (hx : KESuppNF S ℓ MP w hw A P ex Rx) (hl : KESuppNF S ℓ MP w hw A P el Rl) :
    KESuppNF S ℓ MP w hw A P (.cons ex el)
      (fun ρ y => ∃ x l, Rx ρ x ∧ Rl ρ l ∧ y = x :: l) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons ex el) = true
  · obtain ⟨hqx, hql⟩ := Bool.and_eq_true_iff.1 hq
    exact KESuppNF.of_qFree hq fun ρ hp =>
      ⟨_, _, hx ρ hp _ (eval_mem_supp_of_qFree hqx ρ), hl ρ hp _ (eval_mem_supp_of_qFree hql ρ),
        rfl⟩
  · exact KESuppNF.cons_nq ex el (Bool.eq_false_iff.2 hq) hx hl

/-- **`appendL`** whose components may contain tabled ops (`lowerKindE_appendL_nq`). -/
theorem KESuppNF.appendL_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (K : ℕ) (ea eb : Expr KO Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL K ea eb) = false)
    {Ra Rb : Env Γ → (Ty.list a).denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea Ra) (hb : KESuppNF S ℓ MP w hw A P eb Rb) :
    KESuppNF S ℓ MP w hw A P (.appendL K ea eb)
      (fun ρ y => ∃ l₁ l₂, Ra ρ l₁ ∧ Rb ρ l₂ ∧ y = (l₁ ++ l₂).take K) := by
  refine kESuppNF_iff_cSuppNF.2 ?_
  rw [lowerKindE_appendL_nq S ℓ MP w hw K ea eb hq]
  refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 ha)
    (CSuppNF.bind ((CSuppNF.wk1 (kESuppNF_iff_cSuppNF.1 hb)).conseq (fun _ h => h.1)
      fun _ _ _ h => h) (CSuppNF.ret _ fun ρ'' hp => ?_))
  match ρ'', hp with
  | .cons _ (.cons _ _), hp => exact ⟨_, _, hp.1.2, hp.2, rfl⟩

/-- **`appendL`** (both `qFree` cases). -/
theorem KESuppNF.appendL {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (K : ℕ) {ea eb : Expr KO Γ (.list a)}
    {Ra Rb : Env Γ → (Ty.list a).denote → Prop}
    (ha : KESuppNF S ℓ MP w hw A P ea Ra) (hb : KESuppNF S ℓ MP w hw A P eb Rb) :
    KESuppNF S ℓ MP w hw A P (.appendL K ea eb)
      (fun ρ y => ∃ l₁ l₂, Ra ρ l₁ ∧ Rb ρ l₂ ∧ y = (l₁ ++ l₂).take K) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL K ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    exact KESuppNF.of_qFree hq fun ρ hp =>
      ⟨_, _, ha ρ hp _ (eval_mem_supp_of_qFree hqa ρ), hb ρ hp _ (eval_mem_supp_of_qFree hqb ρ),
        rfl⟩
  · exact KESuppNF.appendL_nq K ea eb (Bool.eq_false_iff.2 hq) ha hb

/-- **`nil`**: pure. -/
theorem KESuppNF.nil {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} : KESuppNF S ℓ MP w hw A P (.nil : Expr KO Γ (.list a)) (fun _ y => y = []) :=
  KESuppNF.of_qFree rfl fun _ _ => rfl

end Rules

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExtra
