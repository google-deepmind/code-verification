/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.QueryEmul -- proof-setup: allow-public-import

/-!
# Environment-conditioned structural program relations (`CRelP`, `CElimP`)

`CRel`/`CElim` (`QueryEmul`) relate two programs over a common context in *every* environment.
Refinements that thread auxiliary state (e.g. a shadow copy of part of the reduction state) need
atoms that only hold under an invariant linking environment entries. `CRelP skip Pre c' c` is
`CRel` with an environment precondition `Pre`:

* `atom` needs the `Emul` only on environments satisfying `Pre`;
* binders (`bind`, `caseOpt`, `caseSum`) pass `Pre` to the extended environment's tail (`Env.tl`);
* `letRet` (a `bind` of a `ret`) additionally records that the new head is the bound value, so
  invariants on `let`-bound state updates are available to later atoms;
* `ofCRel` embeds unconditioned `CRel` facts.

`CRelP.eval` / `CElimP.eval` give the relations on evaluations for every `Pre`-environment.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Comp Ops Iface Env Expr)

namespace Computational.Proofs.ReductionDsl.QueryEmul

section Conditioned

variable {S : Sig} {ι : Type} {T : OracleSpec.{0} ι} {O : Ops S} {I : ReductionDsl.Iface S T}

/-- Head of a non-empty environment. -/
@[expose] def Env.hd {t : Ty S} {Γ : List (Ty S)} : Env (t :: Γ) → t.denote
  | .cons x _ => x

/-- Tail of a non-empty environment. -/
@[expose] def Env.tl {t : Ty S} {Γ : List (Ty S)} : Env (t :: Γ) → Env Γ
  | .cons _ ρ => ρ

@[simp] theorem Env.hd_cons {t : Ty S} {Γ : List (Ty S)} (x : t.denote) (ρ : Env Γ) :
    Env.hd (Env.cons x ρ) = x := rfl

@[simp] theorem Env.tl_cons {t : Ty S} {Γ : List (Ty S)} (x : t.denote) (ρ : Env Γ) :
    Env.tl (Env.cons x ρ) = ρ := rfl

theorem Env.get_succ {t u : Ty S} {Γ : List (Ty S)} (ρ : Env (t :: Γ))
    (w : ReductionDsl.Var Γ u) : ρ.get (.succ w) = (Env.tl ρ).get w := by
  cases ρ; rfl

theorem Env.get_zero {t : Ty S} {Γ : List (Ty S)} (ρ : Env (t :: Γ)) :
    ρ.get .zero = Env.hd ρ := by
  cases ρ; rfl

/-- `CRel` under an environment precondition; see the module docstring. -/
inductive CRelP (skip : ι → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → (Env Γ → Prop) → Comp O I Γ t → Comp O I Γ t → Prop
  | ofCRel {Γ t} {Pre : Env Γ → Prop} {c' c : Comp O I Γ t} :
      CRel skip c' c → CRelP skip Pre c' c
  | atom {Γ t} {Pre : Env Γ → Prop} {c' c : Comp O I Γ t} :
      (∀ ρ, Pre ρ → Emul skip (· = ·) (c'.eval ρ) (c.eval ρ)) → CRelP skip Pre c' c
  | bind {Γ t u} {Pre : Env Γ → Prop} {c' c : Comp O I Γ t} {k' k : Comp O I (t :: Γ) u} :
      CRelP skip Pre c' c → CRelP skip (fun ρ => Pre (Env.tl ρ)) k' k →
        CRelP skip Pre (.bind c' k') (.bind c k)
  | letRet {Γ t u} {Pre : Env Γ → Prop} (e : Expr O Γ t) {k' k : Comp O I (t :: Γ) u} :
      CRelP skip (fun ρ => Pre (Env.tl ρ) ∧ Env.hd ρ = e.eval (Env.tl ρ)) k' k →
        CRelP skip Pre (.bind (.ret e) k') (.bind (.ret e) k)
  | ite {Γ t} {Pre : Env Γ → Prop} (b : Expr O Γ .bool) {c' c d' d : Comp O I Γ t} :
      CRelP skip Pre c' c → CRelP skip Pre d' d → CRelP skip Pre (.ite b c' d') (.ite b c d)
  | caseOpt {Γ t u} {Pre : Env Γ → Prop} (e : Expr O Γ (.opt t)) {n' n : Comp O I Γ u}
      {s' s : Comp O I (t :: Γ) u} :
      CRelP skip Pre n' n → CRelP skip (fun ρ => Pre (Env.tl ρ)) s' s →
        CRelP skip Pre (.caseOpt e n' s') (.caseOpt e n s)
  | caseSum {Γ t u v} {Pre : Env Γ → Prop} (e : Expr O Γ (.sum t u))
      {l' l : Comp O I (t :: Γ) v} {r' r : Comp O I (u :: Γ) v} :
      CRelP skip (fun ρ => Pre (Env.tl ρ)) l' l → CRelP skip (fun ρ => Pre (Env.tl ρ)) r' r →
        CRelP skip Pre (.caseSum e l' r') (.caseSum e l r)

theorem CRelP.refl {skip : ι → Prop} {Γ : List (Ty S)} {t : Ty S} {Pre : Env Γ → Prop}
    (c : Comp O I Γ t) : CRelP skip Pre c c :=
  .ofCRel (.refl c)

/-- `CRelP`-related programs have `Emul`-related evaluations on every `Pre`-environment. -/
theorem CRelP.eval {skip : ι → Prop} {Γ : List (Ty S)} {t : Ty S} {Pre : Env Γ → Prop}
    {c' c : Comp O I Γ t} (h : CRelP skip Pre c' c) :
    ∀ ρ, Pre ρ → Emul skip (· = ·) (c'.eval ρ) (c.eval ρ) := by
  induction h with
  | ofCRel h => exact fun ρ _ => h.eval ρ
  | atom h => exact h
  | bind _ _ ihc ihk =>
    intro ρ hρ
    simp only [Comp.eval]
    exact (ihc ρ hρ).bind fun x' x hx => hx ▸ ihk (.cons x' ρ) hρ
  | letRet e _ ihk =>
    intro ρ hρ
    simp only [Comp.eval, pure_bind]
    exact ihk (.cons (e.eval ρ) ρ) ⟨hρ, rfl⟩
  | ite b _ _ ihc ihd =>
    intro ρ hρ
    simp only [Comp.eval]
    cases b.eval ρ
    · simpa using ihd ρ hρ
    · simpa using ihc ρ hρ
  | caseOpt e _ _ ihn ihs =>
    intro ρ hρ
    simp only [Comp.eval]
    cases e.eval ρ with
    | none => exact ihn ρ hρ
    | some x => exact ihs (.cons x ρ) hρ
  | caseSum e _ _ ihl ihr =>
    intro ρ hρ
    simp only [Comp.eval]
    cases e.eval ρ with
    | inl x => exact ihl (.cons x ρ) hρ
    | inr y => exact ihr (.cons y ρ) hρ

/-- `CElim` under an environment precondition. -/
inductive CElimP (φ : QueryImpl T (OracleComp T)) :
    {Γ : List (Ty S)} → {t : Ty S} → (Env Γ → Prop) → Comp O I Γ t → Comp O I Γ t → Prop
  | ofCElim {Γ t} {Pre : Env Γ → Prop} {c' c : Comp O I Γ t} :
      CElim φ c' c → CElimP φ Pre c' c
  | atom {Γ t} {Pre : Env Γ → Prop} {c' c : Comp O I Γ t} :
      (∀ ρ, Pre ρ → simulateQ φ (c'.eval ρ) = simulateQ φ (c.eval ρ)) → CElimP φ Pre c' c
  | bind {Γ t u} {Pre : Env Γ → Prop} {c' c : Comp O I Γ t} {k' k : Comp O I (t :: Γ) u} :
      CElimP φ Pre c' c → CElimP φ (fun ρ => Pre (Env.tl ρ)) k' k →
        CElimP φ Pre (.bind c' k') (.bind c k)
  | letRet {Γ t u} {Pre : Env Γ → Prop} (e : Expr O Γ t) {k' k : Comp O I (t :: Γ) u} :
      CElimP φ (fun ρ => Pre (Env.tl ρ) ∧ Env.hd ρ = e.eval (Env.tl ρ)) k' k →
        CElimP φ Pre (.bind (.ret e) k') (.bind (.ret e) k)
  | ite {Γ t} {Pre : Env Γ → Prop} (b : Expr O Γ .bool) {c' c d' d : Comp O I Γ t} :
      CElimP φ Pre c' c → CElimP φ Pre d' d → CElimP φ Pre (.ite b c' d') (.ite b c d)
  | caseOpt {Γ t u} {Pre : Env Γ → Prop} (e : Expr O Γ (.opt t)) {n' n : Comp O I Γ u}
      {s' s : Comp O I (t :: Γ) u} :
      CElimP φ Pre n' n → CElimP φ (fun ρ => Pre (Env.tl ρ)) s' s →
        CElimP φ Pre (.caseOpt e n' s') (.caseOpt e n s)
  | caseSum {Γ t u v} {Pre : Env Γ → Prop} (e : Expr O Γ (.sum t u))
      {l' l : Comp O I (t :: Γ) v} {r' r : Comp O I (u :: Γ) v} :
      CElimP φ (fun ρ => Pre (Env.tl ρ)) l' l → CElimP φ (fun ρ => Pre (Env.tl ρ)) r' r →
        CElimP φ Pre (.caseSum e l' r') (.caseSum e l r)

theorem CElimP.refl {φ : QueryImpl T (OracleComp T)} {Γ : List (Ty S)} {t : Ty S}
    {Pre : Env Γ → Prop} (c : Comp O I Γ t) : CElimP φ Pre c c :=
  .ofCElim (.refl c)

/-- `CElimP`-related programs have equal `φ`-re-interpreted evaluations on every
`Pre`-environment. -/
theorem CElimP.eval {φ : QueryImpl T (OracleComp T)} {Γ : List (Ty S)} {t : Ty S}
    {Pre : Env Γ → Prop} {c' c : Comp O I Γ t} (h : CElimP φ Pre c' c) :
    ∀ ρ, Pre ρ → simulateQ φ (c'.eval ρ) = simulateQ φ (c.eval ρ) := by
  induction h with
  | ofCElim h => exact fun ρ _ => h.eval ρ
  | atom h => exact h
  | bind _ _ ihc ihk =>
    intro ρ hρ
    simp only [Comp.eval, simulateQ_bind]
    rw [ihc ρ hρ]
    congr 1; funext x; exact ihk (.cons x ρ) hρ
  | letRet e _ ihk =>
    intro ρ hρ
    simp only [Comp.eval, pure_bind]
    exact ihk (.cons (e.eval ρ) ρ) ⟨hρ, rfl⟩
  | ite b _ _ ihc ihd =>
    intro ρ hρ
    simp only [Comp.eval]
    cases b.eval ρ
    · simpa using ihd ρ hρ
    · simpa using ihc ρ hρ
  | caseOpt e _ _ ihn ihs =>
    intro ρ hρ
    simp only [Comp.eval]
    cases e.eval ρ with
    | none => exact ihn ρ hρ
    | some x => exact ihs (.cons x ρ) hρ
  | caseSum e _ _ ihl ihr =>
    intro ρ hρ
    simp only [Comp.eval]
    cases e.eval ρ with
    | inl x => exact ihl (.cons x ρ) hρ
    | inr y => exact ihr (.cons y ρ) hρ

end Conditioned

end Computational.Proofs.ReductionDsl.QueryEmul
