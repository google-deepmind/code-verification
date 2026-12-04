/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Size  -- proof-setup: allow-public-import

/-!
# Size bounds on the guarded wire support (`GsuppFits`)

Untrusted. The guarded-support analogue of `ReductionDsl.Comp.fits_eval`:

  `Comp.fits_gsupp : Env.Fits B ρ → y ∈ gsupp I A (wireEval c ρ) →
     t.Fits (B + c.cost + c.nq * aB) y`

under `OpsSizeHonest O`, `SampSizeHonest I.smp` and an answer guard whose accepted answers fit
`aB` (`hA : ∀ g x y, A g x y → (I.cod g).Fits aB y`). No bridge / decoder surjectivity is needed:
the guard itself bounds the answers.

* Monadic structure of `gsupp`: `gsupp_pure_subset`, `gsupp_bind_subset`, `mem_gsupp_bind`,
  `gsupp_query_inr_subset`, `gsupp_coins_subset` (coins stay inside the sampler's support).
* Loop lemmas: `gsupp_iterM_fits`, `gsupp_foldML_fits`, `gsupp_findML_mem`, `gsupp_mapML_mem`,
  `gsupp_consumeFirstML_mem`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.GsuppFits

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface iterM findML anyML mapML consumeFirstML foldML
  OpsSizeHonest SampSizeHonest)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireCoins wireEval AnsPred ansGuard
  gsupp)
open OracleComp OracleSpec

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-! ## Monadic structure of the guarded support -/

theorem gsupp_pure_subset (A : AnsPred I) {α : Type} (a : α) :
    gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) ⊆ {a} := by
  intro x hx
  simpa [gsupp] using hx

theorem gsupp_bind_subset (A : AnsPred I) {α β : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α)
    (f : α → OracleComp (unifSpec + wireSpec I) β) :
    gsupp I A (oa >>= f) ⊆ ⋃ x ∈ gsupp I A oa, gsupp I A (f x) := by
  intro y hy
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM] at hy
  obtain ⟨o, ho, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
  rcases o with _ | x
  · simp at hy
  · exact Set.mem_biUnion (x := x) ho hy

theorem mem_gsupp_bind {A : AnsPred I} {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {f : α → OracleComp (unifSpec + wireSpec I) β} {y : β} (hy : y ∈ gsupp I A (oa >>= f)) :
    ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (f x) := by
  have := gsupp_bind_subset A oa f hy
  simpa only [Set.mem_iUnion, exists_prop] using this

theorem mem_gsupp_pure {A : AnsPred I} {α : Type} {a y : α}
    (hy : y ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α)) : y = a :=
  gsupp_pure_subset A a hy

theorem gsupp_query_inr_subset (A : AnsPred I) (g : I.Tag) (x : (I.dom g).denote) :
    gsupp I A (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩)) ⊆ {y | A g x y} := by
  classical
  intro y hy
  have hy' : (some y : Option ((unifSpec + wireSpec I).Range (.inr ⟨g, x⟩))) ∈
      support (simulateQ (ansGuard I A)
        (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩))).run := hy
  rw [simulateQ_HasQuery_query] at hy'
  simp only [ansGuard, OptionT.run_bind, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind,
    Option.elim_some, mem_support_bind_iff] at hy'
  obtain ⟨a, -, ha⟩ := hy'
  by_cases hA : A g x a
  · rw [ite_eq_left hA] at ha
    have hya : (some y : Option (wireSpec I ⟨g, x⟩)) = some a := by
      simpa [OptionT.run_pure] using ha
    cases Option.some.inj hya
    exact hA
  · rw [ite_eq_right hA] at ha
    simp [OptionT.run_failure] at ha

/-- Coin runs stay inside the support of the sampled `ProbComp`. -/
theorem gsupp_coins_subset (A : AnsPred I) {α : Type} (p : ProbComp α) :
    gsupp I A (simulateQ (wireCoins I) p) ⊆ support p := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro y hy
    rw [simulateQ_pure] at hy
    simpa using mem_gsupp_pure hy
  | query_bind t mx ih =>
    intro y hy
    rw [simulateQ_query_bind] at hy
    obtain ⟨u, -, hy⟩ := mem_gsupp_bind hy
    rw [mem_support_bind_iff]
    exact ⟨u, by simp only [support_liftM]; exact ⟨u, rfl⟩, ih u hy⟩

/-! ## Loop lemmas -/

section Loops

variable (A : AnsPred I) {α β : Type}

theorem gsupp_iterM_fits (P : ℕ → α → Prop) (D : ℕ)
    (f : α → OracleComp (unifSpec + wireSpec I) α)
    (hf : ∀ B a, P B a → ∀ y ∈ gsupp I A (f a), P (B + D) y) :
    ∀ (n B : ℕ) (a : α), P B a → ∀ y ∈ gsupp I A (iterM f n a), P (B + n * D) y
  | 0, B, a, ha, y, hy => by
    simp only [iterM] at hy; cases mem_gsupp_pure hy; simpa using ha
  | n + 1, B, a, ha, y, hy => by
    simp only [iterM] at hy
    obtain ⟨z, hz, hy⟩ := mem_gsupp_bind hy
    have := gsupp_iterM_fits P D f hf n (B + D) z (hf B a ha z hz) y hy
    rwa [show B + (n + 1) * D = B + D + n * D by ring]

theorem gsupp_foldML_fits (P : ℕ → β → Prop) (Q : α → Prop) (D : ℕ)
    (f : α → β → OracleComp (unifSpec + wireSpec I) β)
    (hf : ∀ B x b, Q x → P B b → ∀ b' ∈ gsupp I A (f x b), P (B + D) b') :
    ∀ (xs : List α) (B : ℕ) (b : β), (∀ x ∈ xs, Q x) → P B b →
      ∀ y ∈ gsupp I A (foldML f b xs), P (B + xs.length * D) y
  | [], B, b, _, hb, y, hy => by
    simp only [foldML] at hy; cases mem_gsupp_pure hy; simpa using hb
  | x :: xs, B, b, hxs, hb, y, hy => by
    simp only [foldML] at hy
    obtain ⟨b', hb', hy⟩ := mem_gsupp_bind hy
    have := gsupp_foldML_fits P Q D f hf xs (B + D) b' (fun z hz => hxs z (by simp [hz]))
      (hf B x b (hxs x (by simp)) hb b' hb') y hy
    simp only [List.length_cons]
    rwa [show B + (xs.length + 1) * D = B + D + xs.length * D by ring]

theorem gsupp_findML_mem (p : α → OracleComp (unifSpec + wireSpec I) Bool) :
    ∀ (xs : List α) (v : α), some v ∈ gsupp I A (findML p xs) → v ∈ xs
  | [], v, h => by simp only [findML] at h; cases mem_gsupp_pure h
  | x :: xs, v, h => by
    simp only [findML] at h
    obtain ⟨b, -, h⟩ := mem_gsupp_bind h
    split at h
    · cases mem_gsupp_pure h; simp
    · exact List.mem_cons_of_mem _ (gsupp_findML_mem p xs v h)

theorem gsupp_mapML_mem (f : α → OracleComp (unifSpec + wireSpec I) β) :
    ∀ (xs : List α) (ys : List β), ys ∈ gsupp I A (mapML f xs) →
      ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, y ∈ gsupp I A (f x)
  | [], ys, h => by simp only [mapML] at h; cases mem_gsupp_pure h; simp
  | x :: xs, ys, h => by
    simp only [mapML] at h
    obtain ⟨y, hy, h⟩ := mem_gsupp_bind h
    obtain ⟨ys', hys', h⟩ := mem_gsupp_bind h
    cases mem_gsupp_pure h
    obtain ⟨hl, hm⟩ := gsupp_mapML_mem f xs ys' hys'
    refine ⟨by simp [hl], ?_⟩
    rintro z (_ | ⟨_, hz⟩)
    · exact ⟨x, by simp, hy⟩
    · obtain ⟨x', hx', hz'⟩ := hm z hz; exact ⟨x', by simp [hx'], hz'⟩

theorem gsupp_consumeFirstML_mem (p : α → OracleComp (unifSpec + wireSpec I) Bool) (mk : α → α) :
    ∀ (xs : List α) (r : Bool × List α), r ∈ gsupp I A (consumeFirstML p mk xs) →
      r.2.length = xs.length ∧ ∀ y ∈ r.2, ∃ x ∈ xs, y = x ∨ y = mk x
  | [], r, h => by simp only [consumeFirstML] at h; cases mem_gsupp_pure h; simp
  | x :: xs, r, h => by
    simp only [consumeFirstML] at h
    obtain ⟨b, -, h⟩ := mem_gsupp_bind h
    split at h
    · cases mem_gsupp_pure h
      refine ⟨by simp, ?_⟩
      rintro y (_ | ⟨_, hy⟩)
      · exact ⟨x, by simp, Or.inr rfl⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, Or.inl rfl⟩
    · obtain ⟨r', hr', h⟩ := mem_gsupp_bind h
      cases mem_gsupp_pure h
      obtain ⟨hl, hm⟩ := gsupp_consumeFirstML_mem p mk xs r' hr'
      refine ⟨by simp [hl], ?_⟩
      rintro y (_ | ⟨_, hy⟩)
      · exact ⟨x, by simp, Or.inl rfl⟩
      · obtain ⟨x', hx', h'⟩ := hm y hy; exact ⟨x', by simp [hx'], h'⟩

end Loops

/-! ## Reachable values fit -/

open _root_.ReductionDsl (Ty.fits_mono Env.fits_cons Env.fits_mono Expr.fits_eval Comp.nq)

variable {O : Ops S}

/-- **Guarded-support size bound.** Every value in the guarded support of `wireEval c ρ` fits
the input bound plus `c.cost + c.nq * aB`, when every answer accepted by the guard fits `aB`. -/
theorem Comp.fits_gsupp (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (A : AnsPred I)
    (aB : ℕ) (hA : ∀ g x y, A g x y → (I.cod g).Fits aB y)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ (B : ℕ) (ρ : Env Γ), Env.Fits B ρ → ∀ y ∈ gsupp I A (wireEval c ρ),
      t.Fits (B + c.cost + c.nq * aB) y := by
  induction c with
  | ret e =>
    intro B ρ hρ y hy
    simp only [wireEval] at hy; cases mem_gsupp_pure hy
    exact Ty.fits_mono (by simp only [Comp.cost]; omega) _ _ (Expr.fits_eval hO e B ρ hρ)
  | bind c k ihc ihk =>
    intro B ρ hρ y hy
    simp only [wireEval] at hy
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    have h1 := ihc B ρ hρ x hx
    have h2 := ihk _ _ (Env.fits_cons h1 (Env.fits_mono (by omega) ρ hρ)) y hy
    refine Ty.fits_mono ?_ _ _ h2
    simp only [Comp.nq, Comp.cost, Comp.queries, Nat.add_mul]; omega
  | ite b c d ihc ihd =>
    intro B ρ hρ y hy
    have hl := Nat.mul_le_mul_right aB (le_max_left c.nq d.nq)
    have hr := Nat.mul_le_mul_right aB (le_max_right c.nq d.nq)
    simp only [wireEval] at hy
    split at hy
    · exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihc B ρ hρ y hy)
    · exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihd B ρ hρ y hy)
  | caseOpt e n s ihn ihs =>
    intro B ρ hρ y hy
    have he := Expr.fits_eval hO e B ρ hρ
    have hl := Nat.mul_le_mul_right aB (le_max_left n.nq s.nq)
    have hr := Nat.mul_le_mul_right aB (le_max_right n.nq s.nq)
    simp only [wireEval] at hy
    split at hy
    · exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihn B ρ hρ y hy)
    · next x hx =>
      rw [hx] at he
      exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihs _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)) y hy)
  | caseSum e l r ihl ihr =>
    intro B ρ hρ y hy
    have he := Expr.fits_eval hO e B ρ hρ
    have hl := Nat.mul_le_mul_right aB (le_max_left l.nq r.nq)
    have hr := Nat.mul_le_mul_right aB (le_max_right l.nq r.nq)
    simp only [wireEval] at hy
    split at hy
    · next x hx =>
      rw [hx] at he
      exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihl _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)) y hy)
    · next x hx =>
      rw [hx] at he
      exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
        (ihr _ _ (Env.fits_cons he (Env.fits_mono (by omega) ρ hρ)) y hy)
  | sample s e =>
    intro B ρ hρ y hy
    simp only [wireEval] at hy
    have := hS s _ _ (Expr.fits_eval hO e B ρ hρ) y (gsupp_coins_subset A _ hy)
    exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries]; omega) _ _ this
  | query g e =>
    intro B ρ hρ y hy
    simp only [wireEval] at hy
    exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries]; omega) _ _
      (hA g _ y (gsupp_query_inr_subset A g _ hy))
  | iter n e body ihb =>
    intro B ρ hρ y hy
    simp only [wireEval] at hy
    have he := Expr.fits_eval hO e B ρ hρ
    have key := gsupp_iterM_fits A (fun A a => B ≤ A ∧ Ty.Fits A _ a)
      (body.cost + body.nq * aB) (fun a => wireEval body (.cons a ρ))
      (fun A a ha y hy => ⟨by omega, Ty.fits_mono (by omega) _ _ (ihb _ _ (Env.fits_cons ha.2
        (Env.fits_mono ha.1 ρ hρ)) y hy)⟩) n (B + e.cost) (e.eval ρ) ⟨by omega, he⟩ y hy
    have e1 : n * (body.cost + body.nq * aB) = n * body.cost + n * body.nq * aB := by ring
    have e2 : n * (body.cost + 1) = n * body.cost + n := by ring
    exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _ key.2
  | findM K l p _ =>
    intro B ρ hρ y hy
    have hl := Expr.fits_eval hO l B ρ hρ
    simp only [Ty.Fits] at hl
    simp only [wireEval] at hy
    rcases y with _ | v
    · trivial
    · exact Ty.fits_mono (by simp only [Comp.cost]; omega) _ _
        (hl.2 v (List.mem_of_mem_take (gsupp_findML_mem A _ _ v hy)))
  | anyM => intros; trivial
  | mapM K l f ihf =>
    intro B ρ hρ y hy
    have hl := Expr.fits_eval hO l B ρ hρ
    simp only [Ty.Fits] at hl
    simp only [wireEval] at hy
    obtain ⟨hlen, hm⟩ := gsupp_mapML_mem A _ _ y hy
    have := List.length_take_le' K (l.eval ρ)
    simp only [Ty.Fits]
    refine ⟨by simp only [Comp.cost]; omega, fun z hz => ?_⟩
    obtain ⟨x, hx, hz⟩ := hm z hz
    have hK1 : 1 ≤ K := by
      rcases Nat.eq_zero_or_pos K with rfl | h
      · simp at hx
      · exact h
    have h1 : f.cost + 1 ≤ K * (f.cost + 1) := Nat.le_mul_of_pos_left _ hK1
    have h2 : f.nq * aB ≤ K * f.nq * aB := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hK1
    exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _
      (ihf _ _ (Env.fits_cons (hl.2 x (List.mem_of_mem_take hx))
        (Env.fits_mono (by omega) ρ hρ)) z hz)
  | consumeFirstM K l p mk _ =>
    intro B ρ hρ y hy
    have hl := Expr.fits_eval hO l B ρ hρ
    simp only [Ty.Fits] at hl
    simp only [wireEval] at hy
    obtain ⟨hlen, hm⟩ := gsupp_consumeFirstML_mem A _ _ _ y hy
    have := List.length_take_le' K (l.eval ρ)
    refine ⟨trivial, ?_⟩
    simp only [Ty.Fits]
    refine ⟨by simp only [Comp.cost]; omega, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl | rfl⟩ := hm z hz
    · exact Ty.fits_mono (by simp only [Comp.cost]; omega) _ _
        (hl.2 _ (List.mem_of_mem_take hx))
    · have hK1 : 1 ≤ K := by
        rcases Nat.eq_zero_or_pos K with rfl | h
        · simp at hx
        · exact h
      have h1 : p.cost + mk.cost + 1 ≤ K * (p.cost + mk.cost + 1) :=
        Nat.le_mul_of_pos_left _ hK1
      exact Ty.fits_mono (by simp only [Comp.cost]; omega) _ _
        (Expr.fits_eval hO mk _ _ (Env.fits_cons (hl.2 x (List.mem_of_mem_take hx))
          (Env.fits_mono (by omega) ρ hρ)))
  | foldM K l z f ihf =>
    intro B ρ hρ y hy
    have hl := Expr.fits_eval hO l B ρ hρ
    have hz := Expr.fits_eval hO z B ρ hρ
    simp only [Ty.Fits] at hl
    simp only [wireEval] at hy
    have key := gsupp_foldML_fits A (fun A b => B + l.cost ≤ A ∧ Ty.Fits A _ b)
      (fun x => Ty.Fits (B + l.cost) _ x) (f.cost + f.nq * aB)
      (fun x acc => wireEval f (.cons x (.cons acc ρ)))
      (fun A x b hx hb b' hb' => ⟨by omega, Ty.fits_mono (by omega) _ _ (ihf _ _
        (Env.fits_cons (Ty.fits_mono hb.1 _ _ hx) (Env.fits_cons hb.2
          (Env.fits_mono (by omega) ρ hρ))) b' hb')⟩)
      ((l.eval ρ).take K) (B + l.cost + z.cost) (z.eval ρ)
      (fun x hx => hl.2 x (List.mem_of_mem_take hx))
      ⟨by omega, Ty.fits_mono (by omega) _ _ hz⟩ y hy
    have hK := Nat.mul_le_mul_right (f.cost + f.nq * aB) (List.length_take_le K (l.eval ρ))
    have e1 : K * (f.cost + f.nq * aB) = K * f.cost + K * f.nq * aB := by ring
    have e2 : K * (f.cost + 1) = K * f.cost + K := by ring
    exact Ty.fits_mono (by simp only [Comp.nq, Comp.cost, Comp.queries] at *; omega) _ _ key.2

end Computational.Proofs.WordRAM.Compile.GsuppFits
