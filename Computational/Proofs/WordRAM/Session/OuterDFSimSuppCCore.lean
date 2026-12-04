/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import OpQTbl appears in exported signatures

/-!
# `SuppE`/`SuppC` core (`OuterDFSimSuppCCore`, #22)

Untrusted, proofs only. The structural over-approximations `SuppE`/`SuppC` with their
tabled-op-free evaluation and renaming lemmas; the `gsupp` bridge lives in `OuterDFSimSuppC`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var liftRen)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore

section SuppEngine

/-- Post-op output relation for a tabled or untabled operation `o` under `tbl`. -/
@[expose] def OpPostVal {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (o : O.Op) (v : (O.cod o).denote) : Prop :=
  if h : (tbl o).isSome then
    ∃ (x : (O.dom o).denote) (r : ((tbl o).get h).raw.denote),
      v = ((tbl o).get h).post.eval (.cons r (.cons x .nil))
  else
    True

/-- Structural relational over-approximation of `gsupp _ _ (wireEval (liftE _ _ tbl _ e) ρ)`. -/
@[expose] def SuppE {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Env Γ → t.denote → Prop
  | _, _, .var x, ρ, v => v = ρ.get x
  | _, _, .pair a b, ρ, v => ∃ va vb, SuppE tbl a ρ va ∧ SuppE tbl b ρ vb ∧ v = (va, vb)
  | _, _, .fst a, ρ, v => ∃ va, SuppE tbl a ρ va ∧ v = va.1
  | _, _, .snd a, ρ, v => ∃ va, SuppE tbl a ρ va ∧ v = va.2
  | _, _, .inl a, ρ, v => ∃ va, SuppE tbl a ρ va ∧ v = .inl va
  | _, _, .inr a, ρ, v => ∃ va, SuppE tbl a ρ va ∧ v = .inr va
  | _, _, .none, _, v => v = none
  | _, _, .some a, ρ, v => ∃ va, SuppE tbl a ρ va ∧ v = some va
  | _, _, .letE a b, ρ, v => ∃ va, SuppE tbl a ρ va ∧ SuppE tbl b (.cons va ρ) v
  | _, _, .ite c a b, ρ, v =>
      ∃ vc, SuppE tbl c ρ vc ∧ (if vc then SuppE tbl a ρ v else SuppE tbl b ρ v)
  | _, _, .caseOpt e n s, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧ match ve with
        | none => SuppE tbl n ρ v
        | some x => SuppE tbl s (.cons x ρ) v
  | _, _, .caseSum e l r, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧ match ve with
        | .inl x => SuppE tbl l (.cons x ρ) v
        | .inr y => SuppE tbl r (.cons y ρ) v
  | _, _, .appendL K a b, ρ, v =>
      ∃ va vb, SuppE tbl a ρ va ∧ SuppE tbl b ρ vb ∧ v = (va ++ vb).take K
  | _, _, .op o a, ρ, v =>
      if qFree tbl (.op o a) then v = (Expr.op o a).eval ρ else OpPostVal tbl o v
  | _, _, e, ρ, v =>
      if qFree tbl e then v = e.eval ρ else True

/-- Structural relational over-approximation of `gsupp _ _ (wireEval (liftC _ _ tbl _ c) ρ)`. -/
@[expose] def SuppC {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S₀ T} (tbl : OpQTbl O T') :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Env Γ → t.denote → Prop
  | _, _, .ret e, ρ, v => SuppE tbl e ρ v
  | _, _, .bind c k, ρ, v => ∃ vc, SuppC tbl c ρ vc ∧ SuppC tbl k (.cons vc ρ) v
  | _, _, .ite b c d, ρ, v =>
      ∃ vb, SuppE tbl b ρ vb ∧ (if vb then SuppC tbl c ρ v else SuppC tbl d ρ v)
  | _, _, .caseOpt e n s, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧ match ve with
        | none => SuppC tbl n ρ v
        | some x => SuppC tbl s (.cons x ρ) v
  | _, _, .caseSum e l r, ρ, v =>
      ∃ ve, SuppE tbl e ρ ve ∧ match ve with
        | .inl x => SuppC tbl l (.cons x ρ) v
        | .inr y => SuppC tbl r (.cons y ρ) v
  | _, _, _, _, _ => True

theorem liftE_of_qFree' {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : qFree tbl e = true) : liftE I E tbl stbl e = .ret e := by
  cases e with
  | op o a =>
      have ho : (tbl o).isSome = false := by
        dsimp only [qFree] at h
        cases h0 : (tbl o).isSome
        · rfl
        · simp [h0] at h
      simp [liftE, ho, guardQ, h]
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | _ => simp [liftE, guardQ, h]

theorem suppE_eval_of_qFree {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      qFree tbl e = true → SuppE tbl e ρ (e.eval ρ)
  | _, _, .var _, _, _ => rfl
  | _, _, .none, _, _ => rfl
  | _, _, .pair a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨a.eval ρ, b.eval ρ, suppE_eval_of_qFree tbl a ρ ha, suppE_eval_of_qFree tbl b ρ hb, rfl⟩
  | _, _, .fst a, ρ, h => ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ h, rfl⟩
  | _, _, .snd a, ρ, h => ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ h, rfl⟩
  | _, _, .inl a, ρ, h => ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ h, rfl⟩
  | _, _, .inr a, ρ, h => ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ h, rfl⟩
  | _, _, .some a, ρ, h => ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ h, rfl⟩
  | _, _, .letE a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ ha, suppE_eval_of_qFree tbl b _ hb⟩
  | _, _, .ite c a b, ρ, h => by
      obtain ⟨hca, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 hca
      refine ⟨c.eval ρ, suppE_eval_of_qFree tbl c ρ hc, ?_⟩
      dsimp only [Expr.eval]
      split_ifs <;> [exact suppE_eval_of_qFree tbl a ρ ha; exact suppE_eval_of_qFree tbl b ρ hb]
  | _, _, .caseOpt e n s, ρ, h => by
      obtain ⟨he0, hs⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨he, hn⟩ := Bool.and_eq_true_iff.1 he0
      refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ he, ?_⟩
      dsimp only [Expr.eval]
      cases e.eval ρ with
      | none => exact suppE_eval_of_qFree tbl n ρ hn
      | some x => exact suppE_eval_of_qFree tbl s (.cons x ρ) hs
  | _, _, .caseSum e l r, ρ, h => by
      obtain ⟨he0, hr⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨he, hl⟩ := Bool.and_eq_true_iff.1 he0
      refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ he, ?_⟩
      dsimp only [Expr.eval]
      cases e.eval ρ with
      | inl x => exact suppE_eval_of_qFree tbl l (.cons x ρ) hl
      | inr y => exact suppE_eval_of_qFree tbl r (.cons y ρ) hr
  | _, _, .appendL _ a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨a.eval ρ, b.eval ρ, suppE_eval_of_qFree tbl a ρ ha, suppE_eval_of_qFree tbl b ρ hb, rfl⟩
  | _, _, .op _ _, _, h => by simp [SuppE, h]
  | _, _, .unit, _, h | _, _, .bool _, _, h | _, _, .nat _, _, h | _, _, .nil, _, h
  | _, _, .add _ _, _, h | _, _, .sub _ _, _, h | _, _, .mulK _ _, _, h | _, _, .divK _ _, _, h
  | _, _, .modK _ _, _, h | _, _, .lt _ _, _, h | _, _, .eqN _ _, _, h | _, _, .not _, _, h
  | _, _, .and _ _, _, h | _, _, .cons _ _, _, h | _, _, .len _, _, h | _, _, .take _ _, _, h
  | _, _, .findB _ _ _, _, h | _, _, .anyB _ _ _, _, h | _, _, .mapB _ _ _, _, h
  | _, _, .foldrB _ _ _ _, _, h | _, _, .tconst _, _, h | _, _, .tget _ _, _, h
  | _, _, .tset _ _ _, _, h => by simp [SuppE, h]

/-- On a tabled-op-free expression `SuppE` is exact. -/
theorem suppE_eq_eval_of_qFree {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) {v : t.denote},
      qFree tbl e = true → SuppE tbl e ρ v → v = e.eval ρ := by
  intro Γ t e
  induction e with
  | var _ => intro _ _ _ hv; exact hv
  | unit => intro _ _ _ _; rfl
  | none => intro _ _ _ hv; exact hv
  | pair a b iha ihb =>
      intro ρ _ h hv
      obtain ⟨va, vb, hva, hvb, rfl⟩ := hv
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact Prod.ext (iha ρ ha hva) (ihb ρ hb hvb)
  | fst a iha =>
      intro ρ _ h hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact congrArg Prod.fst (iha ρ h hva)
  | snd a iha =>
      intro ρ _ h hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact congrArg Prod.snd (iha ρ h hva)
  | inl a iha =>
      intro ρ _ h hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact congrArg Sum.inl (iha ρ h hva)
  | inr a iha =>
      intro ρ _ h hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact congrArg Sum.inr (iha ρ h hva)
  | some a iha =>
      intro ρ _ h hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact congrArg some (iha ρ h hva)
  | letE a b iha ihb =>
      intro ρ _ h hv
      obtain ⟨va, hva, hvb⟩ := hv
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      rw [iha ρ ha hva] at hvb
      exact ihb _ hb hvb
  | ite c a b ihc iha ihb =>
      intro ρ _ h hv
      obtain ⟨vc, hvc, hbr⟩ := hv
      obtain ⟨hca, hb⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 hca
      rw [ihc ρ hc hvc] at hbr
      dsimp only [Expr.eval]
      split_ifs at hbr ⊢ <;> [exact iha ρ ha hbr; exact ihb ρ hb hbr]
  | caseOpt e n s ihe ihn ihs =>
      intro ρ _ h hv
      obtain ⟨ve, hve, hbr⟩ := hv
      obtain ⟨he0, hs⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨he, hn⟩ := Bool.and_eq_true_iff.1 he0
      rw [ihe ρ he hve] at hbr
      dsimp only [Expr.eval]
      cases hOpt : e.eval ρ with
      | none => rw [hOpt] at hbr; exact ihn ρ hn hbr
      | some x => rw [hOpt] at hbr; exact ihs (.cons x ρ) hs hbr
  | caseSum e l r ihe ihl ihr =>
      intro ρ _ h hv
      obtain ⟨ve, hve, hbr⟩ := hv
      obtain ⟨he0, hr⟩ := Bool.and_eq_true_iff.1 h
      obtain ⟨he, hl⟩ := Bool.and_eq_true_iff.1 he0
      rw [ihe ρ he hve] at hbr
      dsimp only [Expr.eval]
      cases hSum : e.eval ρ with
      | inl x => rw [hSum] at hbr; exact ihl (.cons x ρ) hl hbr
      | inr y => rw [hSum] at hbr; exact ihr (.cons y ρ) hr hbr
  | appendL _ a b iha ihb =>
      intro ρ _ h hv
      obtain ⟨va, vb, hva, hvb, rfl⟩ := hv
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      rw [iha ρ ha hva, ihb ρ hb hvb]
      rfl
  | op _ _ _ =>
      intro _ _ h hv
      simp only [SuppE, h, ↓reduceIte] at hv
      exact hv
  | bool _ | nat _ | nil | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | not _ | and _ _ | cons _ _ | len _ | take _ _ | findB _ _ _ | anyB _ _ _
  | mapB _ _ _ | foldrB _ _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      intro _ _ h hv
      simp only [SuppE, h, ↓reduceIte] at hv
      exact hv

end SuppEngine

section Rename

open _root_.ReductionDsl (get_liftRen)

theorem qFree_renameM' {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      qFree tbl (e.renameM ξ) = qFree tbl e := by
  intro Γ Δ t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha => intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha => intro ξ; exact iha ξ
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ]
  | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb (liftRen ξ)]
  | ite a b c iha ihb ihc | tset a b c iha ihb ihc =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ, ihc ξ]
  | caseOpt a b c iha ihb ihc =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ, ihc (liftRen ξ)]
  | caseSum a b c iha ihb ihc =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb (liftRen ξ), ihc (liftRen ξ)]
  | foldrB _ a b c iha ihb ihc =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ, ihc (liftRen (liftRen ξ))]

private theorem suppE_catchall_renameM {S₀ : Sig} {O : Ops S₀} {ι' : Type}
    {T' : OracleSpec ι'} (tbl : OpQTbl O T') {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {ρ : Env Γ} {ρ' : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) {v : t.denote}
    (h : if qFree tbl (e.renameM ξ) then v = (e.renameM ξ).eval ρ' else True) :
    if qFree tbl e then v = e.eval ρ else True := by
  rwa [qFree_renameM' tbl e ξ, Expr.renameM_eval e hξ] at h

/-- `SuppE` transports backwards along a variable renaming. -/
theorem suppE_of_renameM {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (ρ : Env Γ) (ρ' : Env Δ), (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      ∀ {v : t.denote}, SuppE tbl (e.renameM ξ) ρ' v → SuppE tbl e ρ v := by
  intro Γ Δ t e
  induction e generalizing Δ with
  | var x => intro ξ ρ ρ' hξ v hv; simp only [Expr.renameM, SuppE] at hv ⊢; rw [hv, hξ]
  | none => intro ξ ρ ρ' hξ v hv; exact hv
  | pair a b iha ihb =>
      intro ξ ρ ρ' hξ v hv
      obtain ⟨va, vb, ha, hb, rfl⟩ := hv
      exact ⟨va, vb, iha ξ ρ ρ' hξ ha, ihb ξ ρ ρ' hξ hb, rfl⟩
  | fst a iha => intro ξ ρ ρ' hξ v hv; obtain ⟨va, ha, rfl⟩ := hv; exact ⟨va, iha ξ ρ ρ' hξ ha, rfl⟩
  | snd a iha => intro ξ ρ ρ' hξ v hv; obtain ⟨va, ha, rfl⟩ := hv; exact ⟨va, iha ξ ρ ρ' hξ ha, rfl⟩
  | inl a iha => intro ξ ρ ρ' hξ v hv; obtain ⟨va, ha, rfl⟩ := hv; exact ⟨va, iha ξ ρ ρ' hξ ha, rfl⟩
  | inr a iha => intro ξ ρ ρ' hξ v hv; obtain ⟨va, ha, rfl⟩ := hv; exact ⟨va, iha ξ ρ ρ' hξ ha, rfl⟩
  | some a iha =>
      intro ξ ρ ρ' hξ v hv; obtain ⟨va, ha, rfl⟩ := hv; exact ⟨va, iha ξ ρ ρ' hξ ha, rfl⟩
  | letE a b iha ihb =>
      intro ξ ρ ρ' hξ v hv
      obtain ⟨va, ha, hb⟩ := hv
      exact ⟨va, iha ξ ρ ρ' hξ ha, ihb (liftRen ξ) _ _ (get_liftRen hξ va) hb⟩
  | ite c a b ihc iha ihb =>
      intro ξ ρ ρ' hξ v hv
      obtain ⟨vc, hc, hab⟩ := hv
      refine ⟨vc, ihc ξ ρ ρ' hξ hc, ?_⟩
      cases vc
      · exact ihb ξ ρ ρ' hξ hab
      · exact iha ξ ρ ρ' hξ hab
  | caseOpt e n s ihe ihn ihs =>
      intro ξ ρ ρ' hξ v hv
      obtain ⟨ve, he, hns⟩ := hv
      refine ⟨ve, ihe ξ ρ ρ' hξ he, ?_⟩
      cases ve with
      | none => exact ihn ξ ρ ρ' hξ hns
      | some x => exact ihs (liftRen ξ) _ _ (get_liftRen hξ x) hns
  | caseSum e l r ihe ihl ihr =>
      intro ξ ρ ρ' hξ v hv
      obtain ⟨ve, he, hlr⟩ := hv
      refine ⟨ve, ihe ξ ρ ρ' hξ he, ?_⟩
      cases ve with
      | inl x => exact ihl (liftRen ξ) _ _ (get_liftRen hξ x) hlr
      | inr y => exact ihr (liftRen ξ) _ _ (get_liftRen hξ y) hlr
  | appendL _ a b iha ihb =>
      intro ξ ρ ρ' hξ v hv
      obtain ⟨va, vb, ha, hb, rfl⟩ := hv
      exact ⟨va, vb, iha ξ ρ ρ' hξ ha, ihb ξ ρ ρ' hξ hb, rfl⟩
  | op o a iha =>
      intro ξ ρ ρ' hξ v hv
      have hq : qFree tbl (Expr.op o (Expr.renameM ξ a)) = qFree tbl (Expr.op o a) :=
        qFree_renameM' tbl (Expr.op o a) ξ
      have he : (Expr.op o (Expr.renameM ξ a)).eval ρ' = (Expr.op o a).eval ρ := Expr.renameM_eval (Expr.op o a) hξ
      simp only [Expr.renameM, SuppE] at hv ⊢
      rwa [hq, he] at hv
  | unit | bool _ | nat _ | nil | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | not _ | and _ _ | cons _ _ | len _ | take _ _ | findB _ _ _ | anyB _ _ _
  | mapB _ _ _ | foldrB _ _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      intro ξ ρ ρ' hξ v hv
      exact suppE_catchall_renameM tbl _ ξ hξ hv

/-- `SuppC` transports backwards along a variable renaming. -/
theorem suppC_of_renameM {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S₀ T} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (ρ : Env Γ) (ρ' : Env Δ), (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      ∀ {v : t.denote}, SuppC tbl (c.renameM ξ) ρ' v → SuppC tbl c ρ v
  | _, _, _, .ret e, ξ, ρ, ρ', hξ, _, hv => suppE_of_renameM tbl e ξ ρ ρ' hξ hv
  | _, _, _, .bind c k, ξ, ρ, ρ', hξ, _, hv => by
      obtain ⟨vc, hc, hk⟩ := hv
      exact ⟨vc, suppC_of_renameM tbl c ξ ρ ρ' hξ hc,
        suppC_of_renameM tbl k (liftRen ξ) _ _ (get_liftRen hξ vc) hk⟩
  | _, _, _, .ite b c d, ξ, ρ, ρ', hξ, _, hv => by
      obtain ⟨vb, hb, hcd⟩ := hv
      refine ⟨vb, suppE_of_renameM tbl b ξ ρ ρ' hξ hb, ?_⟩
      cases vb
      · exact suppC_of_renameM tbl d ξ ρ ρ' hξ hcd
      · exact suppC_of_renameM tbl c ξ ρ ρ' hξ hcd
  | _, _, _, .caseOpt e n s, ξ, ρ, ρ', hξ, _, hv => by
      obtain ⟨ve, he, hns⟩ := hv
      refine ⟨ve, suppE_of_renameM tbl e ξ ρ ρ' hξ he, ?_⟩
      cases ve with
      | none => exact suppC_of_renameM tbl n ξ ρ ρ' hξ hns
      | some x => exact suppC_of_renameM tbl s (liftRen ξ) _ _ (get_liftRen hξ x) hns
  | _, _, _, .caseSum e l r, ξ, ρ, ρ', hξ, _, hv => by
      obtain ⟨ve, he, hlr⟩ := hv
      refine ⟨ve, suppE_of_renameM tbl e ξ ρ ρ' hξ he, ?_⟩
      cases ve with
      | inl x => exact suppC_of_renameM tbl l (liftRen ξ) _ _ (get_liftRen hξ x) hlr
      | inr y => exact suppC_of_renameM tbl r (liftRen ξ) _ _ (get_liftRen hξ y) hlr
  | _, _, _, .sample _ _, _, _, _, _, _, _ => by simp [SuppC]
  | _, _, _, .query _ _, _, _, _, _, _, _ => by simp [SuppC]
  | _, _, _, .iter _ _ _, _, _, _, _, _, _ => by simp [SuppC]
  | _, _, _, .findM _ _ _, _, _, _, _, _, _ => by simp [SuppC]
  | _, _, _, .anyM _ _ _, _, _, _, _, _, _ => by simp [SuppC]
  | _, _, _, .mapM _ _ _, _, _, _, _, _, _ => by simp [SuppC]
  | _, _, _, .consumeFirstM _ _ _ _, _, _, _, _, _, _ => by simp [SuppC]
  | _, _, _, .foldM _ _ _ _, _, _, _, _, _, _ => by simp [SuppC]

end Rename

end Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore
