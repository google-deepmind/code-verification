/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import

/-!
# Word-size side conditions: expression results fit (Phase R, Phase 2)

Untrusted. `exprFitsW_val`: if every value of the environment fits a `w`-bit word
(`EnvFitsW`) and the expression's `NatsFit` condition holds (`exprFitsW`), then its result fits
(`ValFitsW`). Every constructor of `Expr` is covered; shrinking constructors (`sub`, `divK`,
`modK`, `take`, projections, `findB`) inherit the bound from their arguments, growing ones
(`add`, `mulK`, `cons`, `op`, `appendL` through `Fits w K`) take it from `exprFitsW`, and the
list loops (`mapB`, `foldrB`) use the per-element / per-accumulator `exprFitsW` hypotheses.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Fits

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW EnvFitsW exprFitsW)

variable {S : Sig} {O : Ops S}

/-- Variables of a fitting environment fit. -/
theorem envFitsW_get (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ρ : Env Γ) (v : Var Γ t),
      EnvFitsW w enc ρ → ValFitsW w enc t (ρ.get v)
  | _, _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ ρ, .succ v, h => envFitsW_get w enc ρ v h.2

/-- `foldr` induction with the suffix-indexed step hypothesis used by `exprFitsW` for `foldrB`. -/
theorem foldr_prop {α β : Type} (P : β → Prop) (f : α → β → β) (z : β) (hz : P z) :
    ∀ (l : List α), (∀ (j : Nat) (x : α), l[j]? = some x →
      P ((l.drop (j + 1)).foldr f z) → P (f x ((l.drop (j + 1)).foldr f z))) →
      P (l.foldr f z)
  | [], _ => hz
  | x :: l, h => by
    have ih := foldr_prop P f z hz l (fun j y hy hp => h (j + 1) y (by simpa using hy) hp)
    have := h 0 x rfl (by simpa using ih)
    simpa using this

/-- **Expression results fit.** -/
theorem exprFitsW_val (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ (ρ : Env Γ), EnvFitsW w enc ρ → exprFitsW w enc e ρ → ValFitsW w enc t (e.eval ρ) := by
  induction e with
  | var v => intro ρ hρ _; exact envFitsW_get w enc ρ v hρ
  | unit | bool | lt | eqN | not | and | none | anyB | nil =>
    intros; simp [ValFitsW, Expr.eval, Fits]
  | nat n => intro ρ _ h; exact h
  | add a b _ _ => intro ρ _ h; exact h.2.2
  | sub a b iha _ =>
    intro ρ hρ h
    have ha := iha ρ hρ h.1
    simp only [ValFitsW, Fits, Expr.eval] at ha ⊢; omega
  | mulK k a _ => intro ρ _ h; exact h.2.2
  | divK k a iha =>
    intro ρ hρ h
    have ha := iha ρ hρ h.2
    have := Nat.div_le_self (a.eval ρ) k
    simp only [ValFitsW, Fits, Expr.eval] at ha ⊢; omega
  | modK k a iha =>
    intro ρ hρ h
    have ha := iha ρ hρ h.2
    have := Nat.mod_le (a.eval ρ) k
    simp only [ValFitsW, Fits, Expr.eval] at ha ⊢; omega
  | ite c a b _ iha ihb =>
    intro ρ hρ h
    simp only [exprFitsW] at h
    simp only [Expr.eval]
    cases hc : c.eval ρ
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ihb ρ hρ h.2
    · simp only [hc, ↓reduceIte] at h ⊢; exact iha ρ hρ h.2
  | pair a b iha ihb => intro ρ hρ h; exact ⟨iha ρ hρ h.1, ihb ρ hρ h.2⟩
  | fst a iha => intro ρ hρ h; exact (iha ρ hρ h).1
  | snd a iha => intro ρ hρ h; exact (iha ρ hρ h).2
  | inl a iha => intro ρ hρ h; exact iha ρ hρ h
  | inr a iha => intro ρ hρ h; exact iha ρ hρ h
  | some a iha => intro ρ hρ h; exact iha ρ hρ h
  | caseOpt e n s ihe ihn ihs =>
    intro ρ hρ h
    have he := ihe ρ hρ h.1
    have h2 := h.2
    simp only [Expr.eval]
    revert he h2
    rcases e.eval ρ with _ | x
    · intro _ h2; exact ihn ρ hρ h2
    · intro he h2; exact ihs _ ⟨he, hρ⟩ h2
  | caseSum e l r ihe ihl ihr =>
    intro ρ hρ h
    have he := ihe ρ hρ h.1
    have h2 := h.2
    simp only [Expr.eval]
    revert he h2
    rcases e.eval ρ with x | y
    · intro he h2; exact ihl _ ⟨he, hρ⟩ h2
    · intro he h2; exact ihr _ ⟨he, hρ⟩ h2
  | letE e b ihe ihb =>
    intro ρ hρ h
    exact ihb _ ⟨ihe ρ hρ h.1, hρ⟩ h.2
  | op o a _ => intro ρ _ h; exact h.2.1
  | cons x l ihx ihl =>
    intro ρ hρ h
    have hx := ihx ρ hρ h.1
    have hl := ihl ρ hρ h.2.1
    simp only [ValFitsW, Expr.eval, List.length_cons, List.mem_cons] at hl ⊢
    refine ⟨h.2.2, ?_⟩
    rintro y (rfl | hy)
    · exact hx
    · exact hl.2 y hy
  | len l ihl =>
    intro ρ hρ h
    exact (ihl ρ hρ h).1
  | take n l _ ihl =>
    intro ρ hρ h
    have hl := ihl ρ hρ h.2
    simp only [ValFitsW, Fits, Expr.eval] at hl ⊢
    refine ⟨by have := List.length_take_le' (n.eval ρ) (l.eval ρ); omega, fun y hy => ?_⟩
    exact hl.2 y (List.mem_of_mem_take hy)
  | appendL K a b iha ihb =>
    intro ρ hρ h
    have hK := h.1
    have ha := iha ρ hρ h.2.1
    have hb := ihb ρ hρ h.2.2
    simp only [ValFitsW, Fits, Expr.eval] at ha hb hK ⊢
    refine ⟨by have := List.length_take_le K (a.eval ρ ++ b.eval ρ); omega, fun y hy => ?_⟩
    rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
    · exact ha.2 y hy
    · exact hb.2 y hy
  | findB K l p ihl _ =>
    intro ρ hρ h
    have hl := ihl ρ hρ h.2.1
    simp only [ValFitsW] at hl
    simp only [Expr.eval]
    rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
    · trivial
    · exact hl.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | mapB K l f ihl ihf =>
    intro ρ hρ h
    have hK := h.1
    have hl := ihl ρ hρ h.2.1
    have hfx := h.2.2
    simp only [ValFitsW, Fits] at hl hK
    simp only [ValFitsW, Fits, Expr.eval, List.length_map, List.mem_map]
    refine ⟨by have := List.length_take_le K (l.eval ρ); omega, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact ihf _ ⟨hl.2 x (List.mem_of_mem_take hx), hρ⟩ (hfx x hx)
  | foldrB K l z f ihl ihz ihf =>
    intro ρ hρ h
    have hl := ihl ρ hρ h.2.1
    have hz := ihz ρ hρ h.2.2.1
    have hstep := h.2.2.2
    simp only [ValFitsW] at hl
    simp only [Expr.eval]
    refine foldr_prop (ValFitsW w enc _) (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (z.eval ρ) hz ((l.eval ρ).take K) ?_
    intro j x hx hacc
    have hmem : x ∈ (l.eval ρ).take K := List.mem_of_getElem? hx
    exact ihf _ ⟨hl.2 x (List.mem_of_mem_take hmem), hacc, hρ⟩ (hstep j x hx)
  | tconst a iha =>
    intro ρ hρ h
    exact fun _ _ => iha ρ hρ h
  | tget m i ihm ihi =>
    intro ρ hρ h
    exact ihm ρ hρ h.1 _ (ihi ρ hρ h.2)
  | tset m i a ihm _ iha =>
    intro ρ hρ h j hj
    simp only [Expr.eval]
    split
    · exact iha ρ hρ h.2.2
    · exact ihm ρ hρ h.1 j hj

end Computational.Proofs.WordRAM.Compile.Fits
