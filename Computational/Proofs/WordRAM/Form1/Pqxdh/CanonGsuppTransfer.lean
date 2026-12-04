/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp  -- proof-setup: allow-public-import

/-!
# Transferring guarded supports and `compFitsW` along structural `Comp` rewrites

Untrusted, proof-side only.

The compiled-simulation bundles are stated on the *canonical, re-sampled* reductions
(`reSampR f (canonAuthSigDdhR W (pqSigDdhToAuthR R))`), while value-range / reach facts
(`NatRangeReach.natRange_holes`) are proved on the raw reduction `R`. All three transforms are
structural: they keep every `Comp` node and change only `sample` / `query` leaves (and the
interface). This file gives a generic simulation relation `CompSim L c c'` (same skeleton, leaves
related by `L`) and proves:

* `CompSim.gsupp_subset`: guarded supports shrink (`gsupp I' A' (wireEval c' ρ) ⊆
  gsupp I A (wireEval c ρ)`) whenever the leaves do;
* `CompSim.fitsW`: `compFitsW w enc A c ρ → compFitsW w enc A' c' ρ` whenever the leaves do;

together with the loop monotonicity lemmas (`gsupp_iterM_mono`, `gsupp_findML_mono`, ...) and the
`reSampC` instance (`compSim_reSampC`, `gsupp_reSampC_subset`, `compFitsW_reSampC`). The
`mapQueryComp` / `pqSigDdhToAuthC` instances only need `compSim_of_*` skeleton lemmas, given at the
end via the generic leaf constructor.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface iterM findML anyML mapML consumeFirstML
  foldML)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireCoins wireEval AnsPred ansGuard
  gsupp ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC)
open OracleComp OracleSpec

/-! ## Single-interface helpers -/

section One

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem mem_gsupp_bind_iff (A : AnsPred I) {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (f : α → OracleComp (unifSpec + wireSpec I) β) (y : β) :
    y ∈ gsupp I A (oa >>= f) ↔ ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (f x) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM]
  constructor
  · intro hy
    obtain ⟨o, ho, hy⟩ := (mem_support_bind_iff _ _ _).1 hy
    rcases o with _ | x
    · simp at hy
    · exact ⟨x, ho, hy⟩
  · rintro ⟨x, hx, hy⟩
    exact (mem_support_bind_iff _ _ _).2 ⟨some x, hx, hy⟩

@[simp] theorem gsupp_pure (A : AnsPred I) {α : Type} (a : α) :
    gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) = {a} := by
  ext y; simp [gsupp]

/-- Every coin outcome is guard-reachable. -/
theorem mem_gsupp_coin (A : AnsPred I) (n : ℕ) (u : Fin (n + 1)) :
    u ∈ gsupp I A (wireCoins I n) := by
  simp [gsupp, wireCoins, ansGuard]

/-- Coin runs reach the whole support of the sampled `ProbComp`. -/
theorem support_subset_gsupp_coins (A : AnsPred I) {α : Type} (p : ProbComp α) :
    support p ⊆ gsupp I A (simulateQ (wireCoins I) p) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro y hy
    simp only [support_pure, Set.mem_singleton_iff] at hy
    subst hy
    simp
  | query_bind t mx ih =>
    intro y hy
    rw [simulateQ_query_bind]
    rw [mem_support_bind_iff] at hy
    obtain ⟨u, -, hy⟩ := hy
    refine (mem_gsupp_bind_iff A _ _ y).2 ⟨u, ?_, ih u hy⟩
    exact mem_gsupp_coin A t u

theorem gsupp_coins_eq (A : AnsPred I) {α : Type} (p : ProbComp α) :
    gsupp I A (simulateQ (wireCoins I) p) = support p := by
  refine Set.Subset.antisymm ?_ (support_subset_gsupp_coins A p)
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro y hy
    rw [simulateQ_pure, gsupp_pure] at hy
    simpa using hy
  | query_bind t mx ih =>
    intro y hy
    rw [simulateQ_query_bind] at hy
    obtain ⟨u, -, hy⟩ := (mem_gsupp_bind_iff A _ _ y).1 hy
    rw [mem_support_bind_iff]
    exact ⟨u, by simp; trivial, ih u hy⟩

end One

/-! ## Two-interface monotonicity -/

section Two

variable {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T}
  {I' : Iface S T'} (A : AnsPred I) (A' : AnsPred I')

theorem gsupp_pure_mono {α : Type} (a : α) :
    gsupp I' A' (pure a : OracleComp (unifSpec + wireSpec I') α) ⊆
      gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by
  simp

theorem gsupp_bind_mono {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {oa' : OracleComp (unifSpec + wireSpec I') α}
    {f : α → OracleComp (unifSpec + wireSpec I) β} {f' : α → OracleComp (unifSpec + wireSpec I') β}
    (h : gsupp I' A' oa' ⊆ gsupp I A oa)
    (hf : ∀ x ∈ gsupp I' A' oa', gsupp I' A' (f' x) ⊆ gsupp I A (f x)) :
    gsupp I' A' (oa' >>= f') ⊆ gsupp I A (oa >>= f) := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := (mem_gsupp_bind_iff A' _ _ y).1 hy
  exact (mem_gsupp_bind_iff A _ _ y).2 ⟨x, h hx, hf x hx hy⟩

theorem gsupp_iterM_mono {α : Type} {f : α → OracleComp (unifSpec + wireSpec I) α}
    {f' : α → OracleComp (unifSpec + wireSpec I') α}
    (hf : ∀ a, gsupp I' A' (f' a) ⊆ gsupp I A (f a)) :
    ∀ (n : ℕ) (a : α), gsupp I' A' (iterM f' n a) ⊆ gsupp I A (iterM f n a)
  | 0, a => by simp only [iterM]; exact gsupp_pure_mono A A' a
  | n + 1, a => by
    simp only [iterM]
    exact gsupp_bind_mono A A' (hf a) fun x _ => gsupp_iterM_mono hf n x

theorem gsupp_findML_mono {α : Type} {p : α → OracleComp (unifSpec + wireSpec I) Bool}
    {p' : α → OracleComp (unifSpec + wireSpec I') Bool}
    (hp : ∀ a, gsupp I' A' (p' a) ⊆ gsupp I A (p a)) :
    ∀ xs : List α, gsupp I' A' (findML p' xs) ⊆ gsupp I A (findML p xs)
  | [] => by simp only [findML]; exact gsupp_pure_mono A A' _
  | x :: xs => by
    simp only [findML]
    refine gsupp_bind_mono A A' (hp x) fun b _ => ?_
    cases b
    · exact gsupp_findML_mono hp xs
    · exact gsupp_pure_mono A A' _

theorem gsupp_anyML_mono {α : Type} {p : α → OracleComp (unifSpec + wireSpec I) Bool}
    {p' : α → OracleComp (unifSpec + wireSpec I') Bool}
    (hp : ∀ a, gsupp I' A' (p' a) ⊆ gsupp I A (p a)) :
    ∀ xs : List α, gsupp I' A' (anyML p' xs) ⊆ gsupp I A (anyML p xs)
  | [] => by simp only [anyML]; exact gsupp_pure_mono A A' _
  | x :: xs => by
    simp only [anyML]
    refine gsupp_bind_mono A A' (hp x) fun b _ => ?_
    cases b
    · exact gsupp_anyML_mono hp xs
    · exact gsupp_pure_mono A A' _

theorem gsupp_mapML_mono {α β : Type} {f : α → OracleComp (unifSpec + wireSpec I) β}
    {f' : α → OracleComp (unifSpec + wireSpec I') β}
    (hf : ∀ a, gsupp I' A' (f' a) ⊆ gsupp I A (f a)) :
    ∀ xs : List α, gsupp I' A' (mapML f' xs) ⊆ gsupp I A (mapML f xs)
  | [] => by simp only [mapML]; exact gsupp_pure_mono A A' _
  | x :: xs => by
    simp only [mapML]
    exact gsupp_bind_mono A A' (hf x) fun _ _ =>
      gsupp_bind_mono A A' (gsupp_mapML_mono hf xs) fun _ _ => gsupp_pure_mono A A' _

theorem gsupp_consumeFirstML_mono {α : Type} {p : α → OracleComp (unifSpec + wireSpec I) Bool}
    {p' : α → OracleComp (unifSpec + wireSpec I') Bool} (mk : α → α)
    (hp : ∀ a, gsupp I' A' (p' a) ⊆ gsupp I A (p a)) :
    ∀ xs : List α, gsupp I' A' (consumeFirstML p' mk xs) ⊆ gsupp I A (consumeFirstML p mk xs)
  | [] => by simp only [consumeFirstML]; exact gsupp_pure_mono A A' _
  | x :: xs => by
    simp only [consumeFirstML]
    refine gsupp_bind_mono A A' (hp x) fun b _ => ?_
    cases b
    · exact gsupp_bind_mono A A' (gsupp_consumeFirstML_mono mk hp xs) fun _ _ =>
        gsupp_pure_mono A A' _
    · exact gsupp_pure_mono A A' _

theorem gsupp_foldML_mono {α β : Type} {f : α → β → OracleComp (unifSpec + wireSpec I) β}
    {f' : α → β → OracleComp (unifSpec + wireSpec I') β}
    (hf : ∀ x b, gsupp I' A' (f' x b) ⊆ gsupp I A (f x b)) :
    ∀ (b : β) (xs : List α), gsupp I' A' (foldML f' b xs) ⊆ gsupp I A (foldML f b xs)
  | b, [] => by simp only [foldML]; exact gsupp_pure_mono A A' _
  | b, x :: xs => by
    simp only [foldML]
    exact gsupp_bind_mono A A' (hf x b) fun b' _ => gsupp_foldML_mono hf b' xs

end Two

/-! ## The structural simulation relation -/

section Sim

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {I' : Iface S T'}

/-- `CompSim L c c'`: `c` and `c'` have the same `Comp` skeleton (same expressions, loop bounds
and binders) except at leaves, where `L` relates them. -/
inductive CompSim (L : ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Comp O I' Γ t → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Comp O I' Γ t → Prop
  | leaf {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {c' : Comp O I' Γ t} :
      L c c' → CompSim L c c'
  | ret {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : CompSim L (.ret e) (.ret e)
  | bind {Γ : List (Ty S)} {t u : Ty S} {c : Comp O I Γ t} {c' : Comp O I' Γ t}
      {k : Comp O I (t :: Γ) u} {k' : Comp O I' (t :: Γ) u} :
      CompSim L c c' → CompSim L k k' → CompSim L (.bind c k) (.bind c' k')
  | ite {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) {c d : Comp O I Γ t}
      {c' d' : Comp O I' Γ t} :
      CompSim L c c' → CompSim L d d' → CompSim L (.ite b c d) (.ite b c' d')
  | caseOpt {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) {n : Comp O I Γ u}
      {n' : Comp O I' Γ u} {s : Comp O I (t :: Γ) u} {s' : Comp O I' (t :: Γ) u} :
      CompSim L n n' → CompSim L s s' → CompSim L (.caseOpt e n s) (.caseOpt e n' s')
  | caseSum {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u)) {l : Comp O I (t :: Γ) v}
      {l' : Comp O I' (t :: Γ) v} {r : Comp O I (u :: Γ) v} {r' : Comp O I' (u :: Γ) v} :
      CompSim L l l' → CompSim L r r' → CompSim L (.caseSum e l r) (.caseSum e l' r')
  | iter {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t) {body : Comp O I (t :: Γ) t}
      {body' : Comp O I' (t :: Γ) t} :
      CompSim L body body' → CompSim L (.iter n e body) (.iter n e body')
  | findM {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
      {p : Comp O I (t :: Γ) .bool} {p' : Comp O I' (t :: Γ) .bool} :
      CompSim L p p' → CompSim L (.findM K l p) (.findM K l p')
  | anyM {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
      {p : Comp O I (t :: Γ) .bool} {p' : Comp O I' (t :: Γ) .bool} :
      CompSim L p p' → CompSim L (.anyM K l p) (.anyM K l p')
  | mapM {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
      {f : Comp O I (t :: Γ) u} {f' : Comp O I' (t :: Γ) u} :
      CompSim L f f' → CompSim L (.mapM K l f) (.mapM K l f')
  | consumeFirstM {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
      {p : Comp O I (t :: Γ) .bool} {p' : Comp O I' (t :: Γ) .bool} (mk : Expr O (t :: Γ) t) :
      CompSim L p p' → CompSim L (.consumeFirstM K l p mk) (.consumeFirstM K l p' mk)
  | foldM {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t)) (z : Expr O Γ u)
      {f : Comp O I (t :: u :: Γ) u} {f' : Comp O I' (t :: u :: Γ) u} :
      CompSim L f f' → CompSim L (.foldM K l z f) (.foldM K l z f')

variable {L : ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Comp O I' Γ t → Prop}

/-- **Guarded supports shrink along `CompSim`** when they shrink at the leaves. -/
theorem CompSim.gsupp_subset (A : AnsPred I) (A' : AnsPred I')
    (hL : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (c' : Comp O I' Γ t), L c c' →
      ∀ ρ : Env Γ, gsupp I' A' (wireEval c' ρ) ⊆ gsupp I A (wireEval c ρ))
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {c' : Comp O I' Γ t} (h : CompSim L c c') :
    ∀ ρ : Env Γ, gsupp I' A' (wireEval c' ρ) ⊆ gsupp I A (wireEval c ρ) := by
  induction h with
  | leaf hl => exact hL _ _ hl
  | ret e => intro ρ; exact gsupp_pure_mono A A' _
  | bind _ _ ih1 ih2 =>
    intro ρ
    exact gsupp_bind_mono A A' (ih1 ρ) fun x _ => ih2 (.cons x ρ)
  | ite b _ _ ih1 ih2 =>
    intro ρ
    simp only [wireEval]
    split
    · exact ih1 ρ
    · exact ih2 ρ
  | caseOpt e _ _ ih1 ih2 =>
    intro ρ
    simp only [wireEval]
    split
    · exact ih1 ρ
    · exact ih2 _
  | caseSum e _ _ ih1 ih2 =>
    intro ρ
    simp only [wireEval]
    split
    · exact ih1 _
    · exact ih2 _
  | iter n e _ ih =>
    intro ρ
    exact gsupp_iterM_mono A A' (fun a => ih (.cons a ρ)) n _
  | findM K l _ ih =>
    intro ρ
    exact gsupp_findML_mono A A' (fun a => ih (.cons a ρ)) _
  | anyM K l _ ih =>
    intro ρ
    exact gsupp_anyML_mono A A' (fun a => ih (.cons a ρ)) _
  | mapM K l _ ih =>
    intro ρ
    exact gsupp_mapML_mono A A' (fun a => ih (.cons a ρ)) _
  | consumeFirstM K l mk _ ih =>
    intro ρ
    exact gsupp_consumeFirstML_mono A A' _ (fun a => ih (.cons a ρ)) _
  | foldM K l z _ ih =>
    intro ρ
    exact gsupp_foldML_mono A A' (fun x acc => ih (.cons x (.cons acc ρ))) _ _

/-- **`compFitsW` transfers along `CompSim`** when guarded supports shrink and `compFitsW`
transfers at the leaves. -/
theorem CompSim.fitsW (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (A' : AnsPred I')
    (hL : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (c' : Comp O I' Γ t), L c c' →
      ∀ ρ : Env Γ, gsupp I' A' (wireEval c' ρ) ⊆ gsupp I A (wireEval c ρ))
    (hLf : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (c' : Comp O I' Γ t), L c c' →
      ∀ ρ : Env Γ, compFitsW w enc A c ρ → compFitsW w enc A' c' ρ)
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {c' : Comp O I' Γ t} (h : CompSim L c c') :
    ∀ ρ : Env Γ, compFitsW w enc A c ρ → compFitsW w enc A' c' ρ := by
  induction h with
  | leaf hl => exact hLf _ _ hl
  | ret e => intro ρ hc; exact hc
  | bind hc hk ih1 ih2 =>
    intro ρ hc'
    refine ⟨ih1 ρ hc'.1, fun x hx => ?_⟩
    have := hc'.2 x (CompSim.gsupp_subset A A' hL hc ρ hx)
    exact ⟨this.1, ih2 _ this.2⟩
  | ite b _ _ ih1 ih2 =>
    intro ρ hc
    refine ⟨hc.1, ?_⟩
    have h2 := hc.2
    by_cases hb : b.eval ρ = true
    · simp only [hb] at h2 ⊢; exact ih1 ρ h2
    · simp only [hb] at h2 ⊢; exact ih2 ρ h2
  | caseOpt e _ _ ih1 ih2 =>
    intro ρ hc
    refine ⟨hc.1, ?_⟩
    have h2 := hc.2
    rcases hx : e.eval ρ with _ | x <;> simp only [hx] at h2 ⊢
    · exact ih1 ρ h2
    · exact ih2 _ h2
  | caseSum e _ _ ih1 ih2 =>
    intro ρ hc
    refine ⟨hc.1, ?_⟩
    have h2 := hc.2
    rcases hx : e.eval ρ with x | y <;> simp only [hx] at h2 ⊢
    · exact ih1 _ h2
    · exact ih2 _ h2
  | iter n e hb ih =>
    intro ρ hc
    refine ⟨hc.1, hc.2.1, fun j hj a ha => ?_⟩
    have := hc.2.2 j hj a
      (gsupp_iterM_mono A A' (fun a => CompSim.gsupp_subset A A' hL hb (.cons a ρ)) j _ ha)
    exact ⟨this.1, ih _ this.2⟩
  | findM K l _ ih =>
    intro ρ hc
    exact ⟨hc.1, hc.2.1, fun x hx => ih _ (hc.2.2 x hx)⟩
  | anyM K l _ ih =>
    intro ρ hc
    exact ⟨hc.1, hc.2.1, fun x hx => ih _ (hc.2.2 x hx)⟩
  | mapM K l _ ih =>
    intro ρ hc
    exact ⟨hc.1, hc.2.1, fun x hx => ih _ (hc.2.2 x hx)⟩
  | consumeFirstM K l mk _ ih =>
    intro ρ hc
    exact ⟨hc.1, hc.2.1, fun x hx => ⟨ih _ (hc.2.2 x hx).1, (hc.2.2 x hx).2⟩⟩
  | foldM K l z hf ih =>
    intro ρ hc
    refine ⟨hc.1, hc.2.1, hc.2.2.1, fun j hj x hx acc hacc => ?_⟩
    have := hc.2.2.2 j hj x hx acc
      (gsupp_foldML_mono A A' (fun x acc => CompSim.gsupp_subset A A' hL hf
        (.cons x (.cons acc ρ))) _ _
        hacc)
    exact ⟨this.1, ih _ this.2⟩

theorem CompSim.mono {L₁ L₂ : ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Comp O I' Γ t → Prop}
    (hL : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (c' : Comp O I' Γ t), L₁ c c' → L₂ c c')
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {c' : Comp O I' Γ t} (h : CompSim L₁ c c') :
    CompSim L₂ c c' := by
  induction h with
  | leaf hl => exact .leaf (hL _ _ hl)
  | ret e => exact .ret e
  | bind _ _ ih1 ih2 => exact .bind ih1 ih2
  | ite b _ _ ih1 ih2 => exact .ite b ih1 ih2
  | caseOpt e _ _ ih1 ih2 => exact .caseOpt e ih1 ih2
  | caseSum e _ _ ih1 ih2 => exact .caseSum e ih1 ih2
  | iter n e _ ih => exact .iter n e ih
  | findM K l _ ih => exact .findM K l ih
  | anyM K l _ ih => exact .anyM K l ih
  | mapM K l _ ih => exact .mapM K l ih
  | consumeFirstM K l mk _ ih => exact .consumeFirstM K l mk ih
  | foldM K l z _ ih => exact .foldM K l z ih

/-- The leaf obligation bundle: guarded supports shrink and `compFitsW` transfers. -/
@[expose] def LeafOK (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (A' : AnsPred I') {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (c' : Comp O I' Γ t) :
    Prop :=
  (∀ ρ : Env Γ, gsupp I' A' (wireEval c' ρ) ⊆ gsupp I A (wireEval c ρ)) ∧
    (∀ ρ : Env Γ, compFitsW w enc A c ρ → compFitsW w enc A' c' ρ)

/-- `CompSim` with `LeafOK` leaves: both transfers at once. -/
theorem CompSim.leafOK {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {A' : AnsPred I'} {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {c' : Comp O I' Γ t}
    (h : CompSim (LeafOK w enc A A') c c') : LeafOK w enc A A' c c' :=
  ⟨h.gsupp_subset A A' (fun _ _ hl => hl.1), h.fitsW w enc A A' (fun _ _ hl => hl.1)
    (fun _ _ hl => hl.2)⟩

end Sim

/-! ## Instance: `reSampC` -/

section ReSamp

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- `reSampC f c` simulates `c` with `L` at the leaves (`sample` / `query` are its only leaves). -/
theorem compSim_reSampC (f : SampFn I)
    {L : ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Comp O (reSampI I f) Γ t → Prop}
    (hs : ∀ {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)),
      L (.sample s e) (reSampC f (.sample s e)))
    (hq : ∀ {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)),
      L (.query g e) (reSampC f (.query g e))) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompSim L c (reSampC f c)
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (compSim_reSampC f hs hq c) (compSim_reSampC f hs hq k)
  | _, _, .ite b c d => .ite b (compSim_reSampC f hs hq c) (compSim_reSampC f hs hq d)
  | _, _, .caseOpt e n s => .caseOpt e (compSim_reSampC f hs hq n) (compSim_reSampC f hs hq s)
  | _, _, .caseSum e l r => .caseSum e (compSim_reSampC f hs hq l) (compSim_reSampC f hs hq r)
  | _, _, .sample s e => .leaf (hs s e)
  | _, _, .query g e => .leaf (hq g e)
  | _, _, .iter n e body => .iter n e (compSim_reSampC f hs hq body)
  | _, _, .findM K l p => .findM K l (compSim_reSampC f hs hq p)
  | _, _, .anyM K l p => .anyM K l (compSim_reSampC f hs hq p)
  | _, _, .mapM K l g => .mapM K l (compSim_reSampC f hs hq g)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l mk (compSim_reSampC f hs hq p)
  | _, _, .foldM K l z g => .foldM K l z (compSim_reSampC f hs hq g)

/-- The `reSampC` leaves are `LeafOK` (same guard) as soon as each new sampler's support lies in
the old one's. -/
theorem reSampC_leafOK (f : SampFn I) (hf : ∀ s x, support (f s x) ⊆ support (I.smp.samp s x))
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      LeafOK (I' := reSampI I f) w enc A A c (reSampC f c) := by
  intro Γ t c
  refine (compSim_reSampC f (L := LeafOK (I' := reSampI I f) w enc A A)
    (fun s e => ⟨fun ρ => ?_, fun ρ hc => ?_⟩) (fun g e => ⟨fun ρ => ?_, fun ρ hc => ?_⟩)
    c).leafOK
  · show gsupp (reSampI I f) A (simulateQ (wireCoins (reSampI I f)) (f s (e.eval ρ))) ⊆
      gsupp I A (simulateQ (wireCoins I) (I.smp.samp s (e.eval ρ)))
    exact fun y hy => support_subset_gsupp_coins A _
      (hf s _ ((gsupp_coins_eq (I := reSampI I f) A _).subset hy))
  · exact ⟨hc.1, fun x hx => hc.2 x (hf s _ hx)⟩
  · exact fun y hy => hy
  · exact hc

theorem gsupp_reSampC_subset (f : SampFn I)
    (hf : ∀ s x, support (f s x) ⊆ support (I.smp.samp s x)) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    gsupp (reSampI I f) A (wireEval (reSampC f c) ρ) ⊆ gsupp I A (wireEval c ρ) :=
  (reSampC_leafOK f hf 0 (fun _ _ => []) A c).1 ρ

theorem compFitsW_reSampC (f : SampFn I)
    (hf : ∀ s x, support (f s x) ⊆ support (I.smp.samp s x)) (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ)
    (h : compFitsW w enc A c ρ) : compFitsW (I := reSampI I f) w enc A (reSampC f c) ρ :=
  (reSampC_leafOK f hf w enc A c).2 ρ h

end ReSamp

/-! ## Reflexive leaves -/

/-! ## Instances: `mapQueryComp` (canonical normalizers) and `pqSigDdhToAuthC` -/

section Canon

open _root_.ReductionDsl (pqAtomicSig pqAtomicOps pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)

/-- `pqSigDdhToAuthC c` simulates `c`, with `L` at the leaves. -/
theorem compSim_pqSigDdhToAuthC {O : Ops pqAtomicSig}
    {L : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp O pqSigAndDdhIface Γ t → Comp O pqAuthSigAndDdhIface Γ t → Prop}
    (hs : ∀ {Γ : List (Ty pqAtomicSig)} (s : pqSigAndDdhIface.smp.Samp)
      (e : Expr O Γ (pqSigAndDdhIface.smp.sDom s)),
      L (.sample s e) (pqSigDdhToAuthC (.sample s e)))
    (hq : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqSigAndDdhIface.Tag)
      (e : Expr O Γ (pqSigAndDdhIface.dom g)),
      L (.query g e) (pqSigDdhToAuthC (.query g e))) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp O pqSigAndDdhIface Γ t),
      CompSim L c (pqSigDdhToAuthC c)
  | _, _, .ret e => .ret e
  | _, _, .bind c k =>
      .bind (compSim_pqSigDdhToAuthC hs hq c) (compSim_pqSigDdhToAuthC hs hq k)
  | _, _, .ite b c d =>
      .ite b (compSim_pqSigDdhToAuthC hs hq c) (compSim_pqSigDdhToAuthC hs hq d)
  | _, _, .caseOpt e n s =>
      .caseOpt e (compSim_pqSigDdhToAuthC hs hq n) (compSim_pqSigDdhToAuthC hs hq s)
  | _, _, .caseSum e l r =>
      .caseSum e (compSim_pqSigDdhToAuthC hs hq l) (compSim_pqSigDdhToAuthC hs hq r)
  | _, _, .sample s e => .leaf (hs s e)
  | _, _, .query g e => .leaf (hq g e)
  | _, _, .iter n e body => .iter n e (compSim_pqSigDdhToAuthC hs hq body)
  | _, _, .findM K l p => .findM K l (compSim_pqSigDdhToAuthC hs hq p)
  | _, _, .anyM K l p => .anyM K l (compSim_pqSigDdhToAuthC hs hq p)
  | _, _, .mapM K l g => .mapM K l (compSim_pqSigDdhToAuthC hs hq g)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l mk (compSim_pqSigDdhToAuthC hs hq p)
  | _, _, .foldM K l z g => .foldM K l z (compSim_pqSigDdhToAuthC hs hq g)

/-- `pqSigDdhToAuthC` transfers guarded supports and `compFitsW` from guard `A` to guard `A'`
whenever `A'` (at the embedded tag) implies `A`; samplers are shared. -/
theorem pqSigDdhToAuthC_leafOK {O : Ops pqAtomicSig} (w : ℕ)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : AnsPred pqSigAndDdhIface) (A' : AnsPred pqAuthSigAndDdhIface)
    (hq : ∀ {Γ : List (Ty pqAtomicSig)} (g : pqSigAndDdhIface.Tag)
      (e : Expr O Γ (pqSigAndDdhIface.dom g)),
      LeafOK w enc A A' (.query g e) (pqSigDdhToAuthC (.query g e)))
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp O pqSigAndDdhIface Γ t) :
    LeafOK w enc A A' c (pqSigDdhToAuthC c) :=
  (compSim_pqSigDdhToAuthC (L := LeafOK w enc A A')
    (fun s e => ⟨fun ρ y hy => by
        have h1 := gsupp_coins_eq A' (pqSigAndDdhIface.smp.samp s (e.eval ρ))
        have h2 := gsupp_coins_eq A (pqSigAndDdhIface.smp.samp s (e.eval ρ))
        simp only [pqSigDdhToAuthC, wireEval] at hy ⊢
        rw [h2]; rw [h1] at hy; exact hy,
      fun ρ hc => by simp only [pqSigDdhToAuthC, compFitsW] at hc ⊢; exact hc⟩) hq c).leafOK

end Canon

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
