/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# `compFitsW` results fit, and environment-aware `compFitsW` combinators (`CompFitsVal`)

Untrusted, proof-only, generic over the signature, operators and interface.

* `compFitsW_val`: under `EnvFitsW` and `compFitsW`, every value in the guarded wire support
  satisfies `ValFitsW` (all 13 `Comp` constructors).
* Environment-aware introduction rules `compFitsW_retE`, `compFitsW_bindE`, `compFitsW_letE`,
  `compFitsW_iteE`, `compFitsW_caseOptE`, `compFitsW_caseSumE`, `compFitsW_sampleE`,
  `compFitsW_queryE`, `compFitsW_iterInvE` / `compFitsW_iterE`, `compFitsW_findME`,
  `compFitsW_anyME`, `compFitsW_mapME`, `compFitsW_consumeFirstME`, `compFitsW_foldMInvE` /
  `compFitsW_foldME`: each continuation obligation receives `EnvFitsW` of the extended
  environment, discharged via `compFitsW_val` / `exprFitsW_val`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompFitsVal

open _root_.MainSecurity (Fits)
open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface iterM findML anyML mapML consumeFirstML foldML)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW EnvFitsW exprFitsW wireSpec wireCoins
  wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure
  gsupp_query_inr_subset gsupp_coins_subset gsupp_findML_mem gsupp_mapML_mem
  gsupp_consumeFirstML_mem)

/-! ## 1. Monad algebra -/

theorem iterM_succ_right {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (f : α → m α) :
    ∀ (j : Nat) (x : α), iterM f (j + 1) x = iterM f j x >>= f
  | 0, x => by simp [iterM]
  | j + 1, x => by
    rw [iterM, iterM, bind_assoc]
    exact bind_congr (fun y => iterM_succ_right f j y)

theorem foldML_append_single {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f : α → β → m β) (x : α) :
    ∀ (xs : List α) (z : β), foldML f z (xs ++ [x]) = foldML f z xs >>= fun acc => f x acc
  | [], z => by simp [foldML]
  | a :: xs, z => by
    simp only [List.cons_append, foldML, bind_assoc]
    exact bind_congr fun b' => foldML_append_single f x xs b'

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem eq_of_mem_gsupp_retW (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    {ρ : Env Γ} {x : t.denote} (hx : x ∈ gsupp I A (wireEval (Comp.ret e : Comp O I Γ t) ρ)) :
    x = e.eval ρ := mem_gsupp_pure hx

/-! ## 2. `compFitsW_val` -/

/-- **Computation results fit.** Under `EnvFitsW` and `compFitsW`, every value in the guarded
wire support `gsupp` satisfies `ValFitsW`. -/
theorem compFitsW_val (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ (ρ : Env Γ), EnvFitsW w enc ρ → compFitsW w enc A c ρ →
      ∀ v ∈ gsupp I A (wireEval c ρ), ValFitsW w enc t v := by
  induction c with
  | ret e =>
    intro ρ hρ hc v hv
    rw [eq_of_mem_gsupp_retW A hv]
    exact exprFitsW_val w enc e ρ hρ hc
  | bind c k _ ihk =>
    intro ρ hρ hc v hv
    obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
    obtain ⟨hvx, hck⟩ := hc.2 x hx
    exact ihk (.cons x ρ) ⟨hvx, hρ⟩ hck v hv'
  | ite b c d ihc ihd =>
    intro ρ hρ hc v hv
    simp only [compFitsW] at hc
    simp only [wireEval] at hv
    cases hb : b.eval ρ
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc hv
      exact ihd ρ hρ hc.2 v hv
    · simp only [hb, ↓reduceIte] at hc hv
      exact ihc ρ hρ hc.2 v hv
  | caseOpt e n s ihn ihs =>
    intro ρ hρ hc v hv
    have he := exprFitsW_val w enc e ρ hρ hc.1
    have h2 := hc.2
    simp only [wireEval] at hv
    rcases hex : e.eval ρ with _ | x
    · simp only [hex] at h2 hv
      exact ihn ρ hρ h2 v hv
    · simp only [hex, ValFitsW] at he h2 hv
      exact ihs (.cons x ρ) ⟨he, hρ⟩ h2 v hv
  | caseSum e l r ihl ihr =>
    intro ρ hρ hc v hv
    have he := exprFitsW_val w enc e ρ hρ hc.1
    have h2 := hc.2
    simp only [wireEval] at hv
    rcases hex : e.eval ρ with x | y
    · simp only [hex, ValFitsW] at he h2 hv
      exact ihl (.cons x ρ) ⟨he, hρ⟩ h2 v hv
    · simp only [hex, ValFitsW] at he h2 hv
      exact ihr (.cons y ρ) ⟨he, hρ⟩ h2 v hv
  | sample s e =>
    intro ρ _ hc v hv
    exact hc.2 v (gsupp_coins_subset A _ hv)
  | query g e =>
    intro ρ _ hc v hv
    exact hc.2 v (gsupp_query_inr_subset A g (e.eval ρ) hv)
  | iter n e body ihb =>
    intro ρ hρ hc v hv
    cases n with
    | zero =>
      have heq : v = e.eval ρ := mem_gsupp_pure (by simpa [wireEval, iterM] using hv)
      rw [heq]
      exact exprFitsW_val w enc e ρ hρ hc.2.1
    | succ m =>
      simp only [wireEval, iterM_succ_right] at hv
      obtain ⟨a, ha, hv'⟩ := mem_gsupp_bind hv
      obtain ⟨hva, hcb⟩ := hc.2.2 m (Nat.lt_succ_self m) a ha
      exact ihb (.cons a ρ) ⟨hva, hρ⟩ hcb v hv'
  | findM K l p _ =>
    intro ρ hρ hc v hv
    have hl := exprFitsW_val w enc l ρ hρ hc.2.1
    rcases v with _ | x
    · trivial
    · exact hl.2 x (List.mem_of_mem_take (gsupp_findML_mem A _ _ x hv))
  | anyM _ _ _ _ =>
    intros; trivial
  | mapM K l f ihf =>
    intro ρ hρ hc v hv
    have hK := hc.1
    have hl := exprFitsW_val w enc l ρ hρ hc.2.1
    obtain ⟨hlen, hmem⟩ := gsupp_mapML_mem A _ _ _ hv
    simp only [ValFitsW, Fits] at hl hK ⊢
    refine ⟨by have := List.length_take_le K (l.eval ρ); omega, fun y hy => ?_⟩
    obtain ⟨x, hx, hy'⟩ := hmem y hy
    exact ihf (.cons x ρ) ⟨hl.2 x (List.mem_of_mem_take hx), hρ⟩ (hc.2.2 x hx) y hy'
  | consumeFirstM K l p mk _ =>
    intro ρ hρ hc v hv
    have hl := exprFitsW_val w enc l ρ hρ hc.2.1
    obtain ⟨hlen, hmem⟩ := gsupp_consumeFirstML_mem A _ _ _ _ hv
    refine ⟨trivial, ?_⟩
    simp only [ValFitsW, Fits] at hl ⊢
    refine ⟨by have := List.length_take_le' K (l.eval ρ); omega, fun y hy => ?_⟩
    obtain ⟨x, hx, hy' | rfl⟩ := hmem y hy
    · rw [hy']; exact hl.2 x (List.mem_of_mem_take hx)
    · exact exprFitsW_val w enc mk (.cons x ρ) ⟨hl.2 x (List.mem_of_mem_take hx), hρ⟩
        (hc.2.2 x hx).2
  | foldM K l z f ihf =>
    intro ρ hρ hc v hv
    have hl := exprFitsW_val w enc l ρ hρ hc.2.1
    have hz := exprFitsW_val w enc z ρ hρ hc.2.2.1
    let m := min K (l.eval ρ).length
    have hm_le_len : m ≤ (l.eval ρ).length := Nat.min_le_right _ _
    have htake : (l.eval ρ).take K = (l.eval ρ).take m := by
      simp [m, List.take_eq_take_iff]
    suffices ∀ j ≤ m,
        ∀ b ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)),
          ValFitsW w enc _ b by
      apply this m le_rfl v
      simpa only [wireEval, ← htake] using hv
    intro j hj
    induction j with
    | zero =>
      intro b hb
      have heq : b = z.eval ρ := mem_gsupp_pure (by simpa [foldML] using hb)
      rwa [heq]
    | succ j ih =>
      intro b hb
      have hj_lt : j < (l.eval ρ).length := by omega
      have hget : (l.eval ρ)[j]? = some ((l.eval ρ)[j]'hj_lt) := List.getElem?_eq_getElem hj_lt
      rw [List.take_add_one, hget, Option.toList_some, foldML_append_single] at hb
      obtain ⟨acc, hacc, hb'⟩ := mem_gsupp_bind hb
      have hcf := hc.2.2.2 j (by omega) _ hget acc hacc
      have hx_fit := hl.2 _ (List.getElem_mem hj_lt)
      exact ihf (.cons ((l.eval ρ)[j]'hj_lt) (.cons acc ρ)) (by simp only [EnvFitsW]; exact ⟨hx_fit, hcf.1, hρ⟩)
        hcf.2 b hb'

/-! ## 3. Environment-aware `compFitsW` combinators (all 13 `Comp` constructors) -/

section GenericCompCombinators

variable {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}

theorem compFitsW_retE {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {ρ : Env Γ}
    (he : exprFitsW w enc e ρ) : compFitsW w enc A (.ret e : Comp O I Γ t) ρ := he

theorem compFitsW_bindE {Γ : List (Ty S)} {t u : Ty S}
    {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ}
    (hρ : EnvFitsW w enc ρ) (hc : compFitsW w enc A c ρ)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), EnvFitsW w enc (.cons x ρ) →
      compFitsW w enc A k (.cons x ρ)) :
    compFitsW w enc A (.bind c k) ρ := by
  refine ⟨hc, fun x hx => ?_⟩
  have hv := compFitsW_val w enc A c ρ hρ hc x hx
  exact ⟨hv, hk x hx ⟨hv, hρ⟩⟩

theorem compFitsW_letE {Γ : List (Ty S)} {t u : Ty S}
    {e : Expr O Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ}
    (hρ : EnvFitsW w enc ρ) (he : exprFitsW w enc e ρ)
    (hk : EnvFitsW w enc (.cons (e.eval ρ) ρ) → compFitsW w enc A k (.cons (e.eval ρ) ρ)) :
    compFitsW w enc A (.bind (.ret e) k) ρ := by
  refine compFitsW_bindE hρ he (fun x hx hxρ => ?_)
  have hxeq : x = e.eval ρ := eq_of_mem_gsupp_retW A hx
  subst hxeq
  exact hk hxρ

theorem compFitsW_iteE {Γ : List (Ty S)} {t : Ty S}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    (hb : exprFitsW w enc b ρ)
    (hc : b.eval ρ = true → compFitsW w enc A c ρ)
    (hd : b.eval ρ = false → compFitsW w enc A d ρ) :
    compFitsW w enc A (.ite b c d) ρ := by
  refine ⟨hb, ?_⟩
  cases h : b.eval ρ with
  | true => simp only [ite_true]; exact hc h
  | false => simp only [Bool.false_eq_true, ite_false]; exact hd h

theorem compFitsW_caseOptE {Γ : List (Ty S)} {t u : Ty S}
    {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u} {ρ : Env Γ}
    (hρ : EnvFitsW w enc ρ) (he : exprFitsW w enc e ρ)
    (hn : e.eval ρ = .none → compFitsW w enc A n ρ)
    (hs : ∀ x, e.eval ρ = .some x → EnvFitsW w enc (.cons x ρ) →
      compFitsW w enc A s (.cons x ρ)) :
    compFitsW w enc A (.caseOpt e n s) ρ := by
  have hv := exprFitsW_val w enc e ρ hρ he
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | none => exact hn h
  | some x =>
    have hvx : ValFitsW w enc t x := by simpa [ValFitsW, h] using hv
    exact hs x h ⟨hvx, hρ⟩

theorem compFitsW_caseSumE {Γ : List (Ty S)} {t₁ t₂ u : Ty S}
    {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u} {ρ : Env Γ}
    (hρ : EnvFitsW w enc ρ) (he : exprFitsW w enc e ρ)
    (hl : ∀ x, e.eval ρ = .inl x → EnvFitsW w enc (.cons x ρ) →
      compFitsW w enc A l (.cons x ρ))
    (hr : ∀ y, e.eval ρ = .inr y → EnvFitsW w enc (.cons y ρ) →
      compFitsW w enc A r (.cons y ρ)) :
    compFitsW w enc A (.caseSum e l r) ρ := by
  have hv := exprFitsW_val w enc e ρ hρ he
  refine ⟨he, ?_⟩
  cases h : e.eval ρ with
  | inl x =>
    have hvx : ValFitsW w enc t₁ x := by simpa [ValFitsW, h] using hv
    exact hl x h ⟨hvx, hρ⟩
  | inr y =>
    have hvy : ValFitsW w enc t₂ y := by simpa [ValFitsW, h] using hv
    exact hr y h ⟨hvy, hρ⟩

theorem compFitsW_sampleE {Γ : List (Ty S)} {s : I.smp.Samp} {e : Expr O Γ (I.smp.sDom s)}
    {ρ : Env Γ} (he : exprFitsW w enc e ρ)
    (hs : ∀ x ∈ support (I.smp.samp s (e.eval ρ)), ValFitsW w enc (I.smp.sTy s) x) :
    compFitsW w enc A (.sample s e : Comp O I Γ _) ρ := ⟨he, hs⟩

theorem compFitsW_queryE {Γ : List (Ty S)} {g : I.Tag} {e : Expr O Γ (I.dom g)}
    {ρ : Env Γ} (he : exprFitsW w enc e ρ)
    (hq : ∀ y, A g (e.eval ρ) y → ValFitsW w enc (I.cod g) y) :
    compFitsW w enc A (.query g e : Comp O I Γ _) ρ := ⟨he, hq⟩

/-- Invariant-carrying `compFitsW` introduction rule for `Comp.iter n e body`. -/
theorem compFitsW_iterInvE {Γ : List (Ty S)} {t : Ty S} {n : Nat} {e : Expr O Γ t}
    {body : Comp O I (t :: Γ) t} {ρ : Env Γ} (P : Nat → t.denote → Prop)
    (hρ : EnvFitsW w enc ρ) (hn : Fits w n) (he : exprFitsW w enc e ρ)
    (hP0 : P 0 (e.eval ρ))
    (hbody : ∀ j < n, ∀ a : t.denote, P j a → EnvFitsW w enc (.cons a ρ) →
      compFitsW w enc A body (.cons a ρ) ∧
        ∀ a' ∈ gsupp I A (wireEval body (.cons a ρ)), P (j + 1) a') :
    compFitsW w enc A (.iter n e body) ρ := by
  have hve := exprFitsW_val w enc e ρ hρ he
  have hInv : ∀ j ≤ n, ∀ a ∈ gsupp I A (iterM (fun a' => wireEval body (.cons a' ρ)) j (e.eval ρ)),
      ValFitsW w enc t a ∧ P j a := by
    intro j
    induction j with
    | zero =>
      intro _ a ha
      have haeq : a = e.eval ρ := mem_gsupp_pure ha
      subst haeq
      exact ⟨hve, hP0⟩
    | succ j ih =>
      intro hj a ha
      rw [iterM_succ_right] at ha
      obtain ⟨a₀, ha₀, hstep⟩ := mem_gsupp_bind ha
      have ⟨hva₀, hPa₀⟩ := ih (by omega) a₀ ha₀
      have ⟨hbf, hPs⟩ := hbody j (by omega) a₀ hPa₀ ⟨hva₀, hρ⟩
      exact ⟨compFitsW_val w enc A body (.cons a₀ ρ) ⟨hva₀, hρ⟩ hbf a hstep, hPs a hstep⟩
  refine ⟨hn, he, fun j hj a ha => ?_⟩
  have ⟨hva, hPa⟩ := hInv j (by omega) a ha
  exact ⟨hva, (hbody j hj a hPa ⟨hva, hρ⟩).1⟩

theorem compFitsW_findME {Γ : List (Ty S)} {t : Ty S} {K : Nat} {l : Expr O Γ (.list t)}
    {p : Comp O I (t :: Γ) .bool} {ρ : Env Γ}
    (hρ : EnvFitsW w enc ρ) (hK : Fits w K) (hl : exprFitsW w enc l ρ)
    (hp : ∀ x ∈ (l.eval ρ).take K, EnvFitsW w enc (.cons x ρ) →
      compFitsW w enc A p (.cons x ρ)) :
    compFitsW w enc A (.findM K l p) ρ := by
  have hvl := exprFitsW_val w enc l ρ hρ hl
  exact ⟨hK, hl, fun x hx => hp x hx ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩⟩

theorem compFitsW_anyME {Γ : List (Ty S)} {t : Ty S} {K : Nat} {l : Expr O Γ (.list t)}
    {p : Comp O I (t :: Γ) .bool} {ρ : Env Γ}
    (hρ : EnvFitsW w enc ρ) (hK : Fits w K) (hl : exprFitsW w enc l ρ)
    (hp : ∀ x ∈ (l.eval ρ).take K, EnvFitsW w enc (.cons x ρ) →
      compFitsW w enc A p (.cons x ρ)) :
    compFitsW w enc A (.anyM K l p) ρ := by
  have hvl := exprFitsW_val w enc l ρ hρ hl
  exact ⟨hK, hl, fun x hx => hp x hx ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩⟩

theorem compFitsW_mapME {Γ : List (Ty S)} {t u : Ty S} {K : Nat} {l : Expr O Γ (.list t)}
    {f : Comp O I (t :: Γ) u} {ρ : Env Γ}
    (hρ : EnvFitsW w enc ρ) (hK : Fits w K) (hl : exprFitsW w enc l ρ)
    (hf : ∀ x ∈ (l.eval ρ).take K, EnvFitsW w enc (.cons x ρ) →
      compFitsW w enc A f (.cons x ρ)) :
    compFitsW w enc A (.mapM K l f) ρ := by
  have hvl := exprFitsW_val w enc l ρ hρ hl
  exact ⟨hK, hl, fun x hx => hf x hx ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩⟩

theorem compFitsW_consumeFirstME {Γ : List (Ty S)} {t : Ty S} {K : Nat}
    {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t} {ρ : Env Γ}
    (hρ : EnvFitsW w enc ρ) (hK : Fits w K) (hl : exprFitsW w enc l ρ)
    (hpmk : ∀ x ∈ (l.eval ρ).take K, EnvFitsW w enc (.cons x ρ) →
      compFitsW w enc A p (.cons x ρ) ∧ exprFitsW w enc mk (.cons x ρ)) :
    compFitsW w enc A (.consumeFirstM K l p mk) ρ := by
  have hvl := exprFitsW_val w enc l ρ hρ hl
  exact ⟨hK, hl, fun x hx => hpmk x hx ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩⟩

/-- Invariant-carrying `compFitsW` introduction rule for `Comp.foldM K l z f`. -/
theorem compFitsW_foldMInvE {Γ : List (Ty S)} {t u : Ty S} {K : Nat}
    {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u} {ρ : Env Γ}
    (P : Nat → u.denote → Prop)
    (hρ : EnvFitsW w enc ρ) (hK : Fits w K) (hl : exprFitsW w enc l ρ) (hz : exprFitsW w enc z ρ)
    (hP0 : P 0 (z.eval ρ))
    (hf : ∀ j < K, ∀ x : t.denote, (l.eval ρ)[j]? = some x → ∀ acc : u.denote,
      P j acc → EnvFitsW w enc (.cons x (.cons acc ρ)) →
      compFitsW w enc A f (.cons x (.cons acc ρ)) ∧
        ∀ acc' ∈ gsupp I A (wireEval f (.cons x (.cons acc ρ))), P (j + 1) acc')
    (hPad : ∀ j < K, (l.eval ρ).length ≤ j → ∀ acc : u.denote, P j acc → P (j + 1) acc) :
    compFitsW w enc A (.foldM K l z f) ρ := by
  have hvl := exprFitsW_val w enc l ρ hρ hl
  have hvz := exprFitsW_val w enc z ρ hρ hz
  have hInv : ∀ j ≤ K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc' => wireEval f (.cons x (.cons acc' ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      ValFitsW w enc u acc ∧ P j acc := by
    intro j
    induction j with
    | zero =>
      intro _ acc hacc
      simp only [List.take_zero, foldML] at hacc
      have heq : acc = z.eval ρ := mem_gsupp_pure hacc
      subst heq
      exact ⟨hvz, hP0⟩
    | succ j ih =>
      intro hj acc hacc
      by_cases hlt : j < (l.eval ρ).length
      · have htake : (l.eval ρ).take (j + 1) = (l.eval ρ).take j ++ [(l.eval ρ)[j]] :=
          List.take_succ_eq_append_getElem hlt
        rw [htake, foldML_append_single] at hacc
        obtain ⟨acc₀, hacc₀, hstep⟩ := mem_gsupp_bind hacc
        have ⟨hvacc₀, hPacc₀⟩ := ih (by omega) acc₀ hacc₀
        have hxget : (l.eval ρ)[j]? = some (l.eval ρ)[j] := List.getElem?_eq_getElem hlt
        have hvx : ValFitsW w enc t (l.eval ρ)[j] := hvl.2 _ (List.getElem_mem hlt)
        have hEnv0 : EnvFitsW w enc (.cons (l.eval ρ)[j] (.cons acc₀ ρ)) :=
          And.intro hvx (And.intro hvacc₀ hρ)
        have ⟨hff, hPs⟩ := hf j (by omega) (l.eval ρ)[j] hxget acc₀ hPacc₀ hEnv0
        exact ⟨compFitsW_val w enc A f (.cons (l.eval ρ)[j] (.cons acc₀ ρ))
          hEnv0 hff acc hstep, hPs acc hstep⟩
      · have hge : (l.eval ρ).length ≤ j := by omega
        have htake : (l.eval ρ).take (j + 1) = (l.eval ρ).take j := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le hge]
        rw [htake] at hacc
        have ⟨hvacc, hPacc⟩ := ih (by omega) acc hacc
        exact ⟨hvacc, hPad j (by omega) hge acc hPacc⟩
  refine ⟨hK, hl, hz, fun j hj x hx acc hacc => ?_⟩
  have ⟨hvacc, hPacc⟩ := hInv j (by omega) acc hacc
  have hlt : j < (l.eval ρ).length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hx
    cases hx
  have hxeq : (l.eval ρ)[j] = x := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hx)
  have hvx : ValFitsW w enc t x := hxeq ▸ hvl.2 _ (List.getElem_mem hlt)
  exact ⟨hvacc, (hf j hj x hx acc hPacc ⟨hvx, hvacc, hρ⟩).1⟩

end GenericCompCombinators

end Computational.Proofs.WordRAM.Compile.CompFitsVal
