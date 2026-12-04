/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.BlobLenReach  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Leaf-invariant walk (`LeafAllWalk`)

Untrusted, proof-side only, generic over the signature `S`, the operators `O` and the interface
`I`. Fix a base-leaf predicate `P` (e.g. "a width-`n` blob has at most `n` bytes"). If every
operator a computation uses preserves `LeafAll P` (`OpLeaf P`), every sampler output and every
admitted target answer satisfies `LeafAll P`, then from an environment satisfying `LeafAll P`
pointwise (`EnvLeaf P`):

* `exprLeaf`: every expression value satisfies `LeafAll P`;
* `compLeaf`: every guarded-support output satisfies `LeafAll P`, and every oracle query argument
  satisfies `LeafAll P`; hence `compQFit A Q c ρ` for every `Q` implied by `LeafAll P` on the
  argument (`compQFit_of_leaf`).

There are no loop shapes: `LeafAll P` is a fixed invariant, preserved by every loop body.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.LeafAllWalk

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface iterM findML anyML mapML consumeFirstML
  foldML)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireCoins wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure
  gsupp_query_inr_subset gsupp_coins_subset gsupp_findML_mem gsupp_mapML_mem
  gsupp_consumeFirstML_mem gsupp_iterM_fits gsupp_foldML_fits)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)

variable {S : Sig}

/-! ## 1. Environments and operators -/

/-- Every entry of the environment satisfies `LeafAll P`. -/
@[expose] def EnvLeaf (P : (b : S.Base) → S.den b → Prop) :
    {Γ : List (Ty S)} → Env Γ → Prop
  | _, .nil => True
  | _, .cons (t := t) x ρ => LeafAll P t x ∧ EnvLeaf P ρ

theorem envLeaf_get (P : (b : S.Base) → S.den b → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ρ : Env Γ) (v : Var Γ t), EnvLeaf P ρ → LeafAll P t (ρ.get v)
  | _, _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ ρ, .succ v, h => envLeaf_get P ρ v h.2

/-- Operator `o` maps `LeafAll P` inputs to `LeafAll P` outputs. -/
@[expose] def OpLeaf {O : Ops S} (P : (b : S.Base) → S.den b → Prop) (o : O.Op) : Prop :=
  ∀ x, LeafAll P (O.dom o) x → LeafAll P (O.cod o) (O.eval o x)

private theorem mem_take' {α : Type} {K : Nat} {l : List α} {x : α} (h : x ∈ l.take K) : x ∈ l :=
  List.mem_of_mem_take h

/-! ## 2. Expressions -/

section ExprWalk

variable {O : Ops S} (P : (b : S.Base) → S.den b → Prop)

/-- **Expression values satisfy `LeafAll P`.** -/
theorem exprLeaf :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), ExprOps (OpLeaf P) e →
      EnvLeaf P ρ → LeafAll P t (e.eval ρ) := by
  intro Γ t e
  induction e with
  | var v => intro ρ _ hρ; exact envLeaf_get P ρ v hρ
  | unit | bool _ | nat _ | none => intro _ _ _; trivial
  | nil => intro _ _ _ y hy; simp [Expr.eval] at hy
  | add _ _ _ _ | sub _ _ _ _ | mulK _ _ _ | divK _ _ _ | modK _ _ _ | lt _ _ _ _ | eqN _ _ _ _
  | not _ _ | and _ _ _ _ | len _ _ => intro _ _ _; trivial
  | anyB _ _ _ _ _ => intro _ _ _; trivial
  | ite c a b _ iha ihb =>
    intro ρ hO hρ
    simp only [Expr.eval]
    split
    · exact iha ρ hO.2.1 hρ
    · exact ihb ρ hO.2.2 hρ
  | pair a b iha ihb => intro ρ hO hρ; exact ⟨iha ρ hO.1 hρ, ihb ρ hO.2 hρ⟩
  | fst a iha => intro ρ hO hρ; exact (iha ρ hO hρ).1
  | snd a iha => intro ρ hO hρ; exact (iha ρ hO hρ).2
  | inl a iha => intro ρ hO hρ; exact iha ρ hO hρ
  | inr a iha => intro ρ hO hρ; exact iha ρ hO hρ
  | some a iha => intro ρ hO hρ; exact iha ρ hO hρ
  | caseOpt e n s ihe ihn ihs =>
    intro ρ hO hρ
    have he := ihe ρ hO.1 hρ
    simp only [Expr.eval]
    rcases hx : e.eval ρ with _ | x
    · exact ihn ρ hO.2.1 hρ
    · rw [hx] at he; exact ihs (.cons x ρ) hO.2.2 ⟨he, hρ⟩
  | caseSum e l r ihe ihl ihr =>
    intro ρ hO hρ
    have he := ihe ρ hO.1 hρ
    simp only [Expr.eval]
    rcases hx : e.eval ρ with x | x
    · rw [hx] at he; exact ihl (.cons x ρ) hO.2.1 ⟨he, hρ⟩
    · rw [hx] at he; exact ihr (.cons x ρ) hO.2.2 ⟨he, hρ⟩
  | letE e b ihe ihb =>
    intro ρ hO hρ
    exact ihb (.cons _ ρ) hO.2 ⟨ihe ρ hO.1 hρ, hρ⟩
  | op o a iha => intro ρ hO hρ; exact hO.1 _ (iha ρ hO.2 hρ)
  | cons x l ihx ihl =>
    intro ρ hO hρ y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ihx ρ hO.1 hρ
    · exact ihl ρ hO.2 hρ y hy
  | take n l _ ihl => intro ρ hO hρ y hy; exact ihl ρ hO.2 hρ y (mem_take' hy)
  | appendL K a b iha ihb =>
    intro ρ hO hρ y hy
    rcases List.mem_append.1 (mem_take' hy) with hy | hy
    · exact iha ρ hO.1 hρ y hy
    · exact ihb ρ hO.2 hρ y hy
  | findB K l p ihl _ =>
    intro ρ hO hρ
    simp only [Expr.eval]
    rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
    · trivial
    · exact ihl ρ hO.1 hρ v (mem_take' (List.mem_of_find?_eq_some hf))
  | mapB K l f ihl ihf =>
    intro ρ hO hρ y hy
    simp only [Expr.eval, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ihf (.cons x ρ) hO.2 ⟨ihl ρ hO.1 hρ x (mem_take' hx), hρ⟩
  | foldrB K l z f ihl ihz ihf =>
    intro ρ hO hρ
    simp only [Expr.eval]
    have hl : ∀ x ∈ (l.eval ρ).take K, LeafAll P _ x := fun x hx => ihl ρ hO.1 hρ x (mem_take' hx)
    revert hl
    generalize (l.eval ρ).take K = xs
    intro hl
    induction xs with
    | nil => exact ihz ρ hO.2.1 hρ
    | cons x xs ih =>
      simp only [List.foldr_cons]
      exact ihf (.cons x (.cons _ ρ)) hO.2.2
        ⟨hl x List.mem_cons_self, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), hρ⟩
  | tconst a iha => intro ρ hO hρ _; exact iha ρ hO hρ
  | tget m i ihm _ => intro ρ hO hρ; exact ihm ρ hO.1 hρ _
  | tset m i a ihm _ iha =>
    intro ρ hO hρ j
    simp only [Expr.eval]
    split
    · exact iha ρ hO.2.2 hρ
    · exact ihm ρ hO.1 hρ j

end ExprWalk

/-! ## 3. Computations -/

section CompWalk

variable {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  (P : (b : S.Base) → S.den b → Prop)

/-- Sampler outputs satisfy `LeafAll P` on `LeafAll P` inputs. -/
@[expose] def SmpLeaf (I : Iface S T) : Prop :=
  ∀ (s : I.smp.Samp) (x : (I.smp.sDom s).denote), LeafAll P _ x →
    ∀ y ∈ support (I.smp.samp s x), LeafAll P _ y

/-- Every answer admitted by `A` satisfies `LeafAll P`. -/
@[expose] def AnsLeaf (A : AnsPred I) : Prop :=
  ∀ g x y, A g x y → LeafAll P (I.cod g) y

/-- **Computation walk.** Query arguments and guarded-support outputs satisfy `LeafAll P`. -/
theorem compLeaf (A : AnsPred I) (hS : SmpLeaf P I) (hA : AnsLeaf P A) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ), CompOps (OpLeaf P) c →
      EnvLeaf P ρ →
        compQFit A (fun g x => LeafAll P (I.dom g) x) c ρ ∧
          ∀ y ∈ gsupp I A (wireEval c ρ), LeafAll P t y := by
  intro Γ t c
  induction c with
  | ret e =>
    intro ρ hO hρ
    refine ⟨trivial, fun y hy => ?_⟩
    simp only [wireEval] at hy
    cases mem_gsupp_pure hy
    exact exprLeaf P e ρ hO hρ
  | bind c k ihc ihk =>
    intro ρ hO hρ
    obtain ⟨fc, sc⟩ := ihc ρ hO.1 hρ
    have hk := fun x (hx : x ∈ gsupp I A (wireEval c ρ)) => ihk (.cons x ρ) hO.2 ⟨sc x hx, hρ⟩
    refine ⟨⟨fc, fun x hx => (hk x hx).1⟩, fun y hy => ?_⟩
    simp only [wireEval] at hy
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    exact (hk x hx).2 y hy
  | ite b c d ihc ihd =>
    intro ρ hO hρ
    obtain ⟨fc, sc⟩ := ihc ρ hO.2.1 hρ
    obtain ⟨fd, sd⟩ := ihd ρ hO.2.2 hρ
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [compQFit]; split <;> assumption
    · simp only [wireEval] at hy
      split at hy
      · exact sc y hy
      · exact sd y hy
  | caseOpt e n s ihn ihs =>
    intro ρ hO hρ
    have se := exprLeaf P e ρ hO.1 hρ
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [compQFit]
      rcases hx : e.eval ρ with _ | x
      · exact (ihn ρ hO.2.1 hρ).1
      · rw [hx] at se; exact (ihs (.cons x ρ) hO.2.2 ⟨se, hρ⟩).1
    · simp only [wireEval] at hy
      rcases hx : e.eval ρ with _ | x
      · rw [hx] at hy; exact (ihn ρ hO.2.1 hρ).2 y hy
      · rw [hx] at se hy; exact (ihs (.cons x ρ) hO.2.2 ⟨se, hρ⟩).2 y hy
  | caseSum e l r ihl ihr =>
    intro ρ hO hρ
    have se := exprLeaf P e ρ hO.1 hρ
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [compQFit]
      rcases hx : e.eval ρ with x | x
      · rw [hx] at se; exact (ihl (.cons x ρ) hO.2.1 ⟨se, hρ⟩).1
      · rw [hx] at se; exact (ihr (.cons x ρ) hO.2.2 ⟨se, hρ⟩).1
    · simp only [wireEval] at hy
      rcases hx : e.eval ρ with x | x
      · rw [hx] at se hy; exact (ihl (.cons x ρ) hO.2.1 ⟨se, hρ⟩).2 y hy
      · rw [hx] at se hy; exact (ihr (.cons x ρ) hO.2.2 ⟨se, hρ⟩).2 y hy
  | sample s e =>
    intro ρ hO hρ
    refine ⟨trivial, fun y hy => ?_⟩
    simp only [wireEval] at hy
    exact hS s _ (exprLeaf P e ρ hO hρ) y (gsupp_coins_subset A _ hy)
  | query g e =>
    intro ρ hO hρ
    refine ⟨exprLeaf P e ρ hO hρ, fun y hy => ?_⟩
    simp only [wireEval] at hy
    exact hA g _ y (gsupp_query_inr_subset A g _ hy)
  | iter n e body ihb =>
    intro ρ hO hρ
    have se := exprLeaf P e ρ hO.1 hρ
    have hinv : ∀ j, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
        LeafAll P _ a := by
      intro j a ha
      have := gsupp_iterM_fits (A := A) (fun _ a => LeafAll P _ a) 0
        (fun a => wireEval body (.cons a ρ))
        (fun _ a h y hy => (ihb (.cons a ρ) hO.2 ⟨h, hρ⟩).2 y hy) j 0 (e.eval ρ) se a ha
      simpa using this
    refine ⟨fun j _ a ha => (ihb (.cons a ρ) hO.2 ⟨hinv j a ha, hρ⟩).1, fun y hy => ?_⟩
    simp only [wireEval] at hy
    exact hinv n y hy
  | findM K l p ihp =>
    intro ρ hO hρ
    have sl := exprLeaf P l ρ hO.1 hρ
    refine ⟨fun x hx => (ihp (.cons x ρ) hO.2 ⟨sl x (mem_take' hx), hρ⟩).1, fun y hy => ?_⟩
    simp only [wireEval] at hy
    rcases y with _ | v
    · trivial
    · exact sl v (mem_take' (gsupp_findML_mem A _ _ v hy))
  | anyM K l p ihp =>
    intro ρ hO hρ
    have sl := exprLeaf P l ρ hO.1 hρ
    exact ⟨fun x hx => (ihp (.cons x ρ) hO.2 ⟨sl x (mem_take' hx), hρ⟩).1, fun _ _ => trivial⟩
  | mapM K l f ihf =>
    intro ρ hO hρ
    have sl := exprLeaf P l ρ hO.1 hρ
    have hf := fun x (hx : x ∈ (l.eval ρ).take K) => ihf (.cons x ρ) hO.2 ⟨sl x (mem_take' hx), hρ⟩
    refine ⟨fun x hx => (hf x hx).1, fun y hy => ?_⟩
    simp only [wireEval] at hy
    obtain ⟨_, hm⟩ := gsupp_mapML_mem A _ _ y hy
    intro z hz
    obtain ⟨x, hx, hz⟩ := hm z hz
    exact (hf x hx).2 z hz
  | consumeFirstM K l p mk ihp =>
    intro ρ hO hρ
    have sl := exprLeaf P l ρ hO.1 hρ
    refine ⟨fun x hx => (ihp (.cons x ρ) hO.2.1 ⟨sl x (mem_take' hx), hρ⟩).1, fun y hy => ?_⟩
    simp only [wireEval] at hy
    obtain ⟨_, hm⟩ := gsupp_consumeFirstML_mem A _ _ _ y hy
    refine ⟨trivial, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl | rfl⟩ := hm z hz
    · exact sl _ (mem_take' hx)
    · exact exprLeaf P mk (.cons x ρ) hO.2.2 ⟨sl x (mem_take' hx), hρ⟩
  | foldM K l z f ihf =>
    intro ρ hO hρ
    have sl := exprLeaf P l ρ hO.1 hρ
    have sz := exprLeaf P z ρ hO.2.1 hρ
    have hinv : ∀ (xs : List _), (∀ x ∈ xs, LeafAll P _ x) →
        ∀ y ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs),
          LeafAll P _ y := by
      intro xs hxs y hy
      have := gsupp_foldML_fits (A := A) (fun _ b => LeafAll P _ b) (fun x => LeafAll P _ x) 0
        (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (fun _ x b hx hb b' hb' => (ihf (.cons x (.cons b ρ)) hO.2.2 ⟨hx, hb, hρ⟩).2 b' hb')
        xs 0 (z.eval ρ) hxs sz y hy
      simpa using this
    refine ⟨fun j _ x hx acc hacc => ?_, fun y hy => ?_⟩
    · have hxl : x ∈ l.eval ρ := List.mem_of_getElem? hx
      exact (ihf (.cons x (.cons acc ρ)) hO.2.2
        ⟨sl x hxl, hinv _ (fun u hu => sl u (mem_take' hu)) acc hacc, hρ⟩).1
    · simp only [wireEval] at hy
      exact hinv _ (fun u hu => sl u (mem_take' hu)) y hy

/-- `compQFit` is monotone in the query predicate. -/
theorem compQFit_mono (A : AnsPred I) {Q Q' : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q g x → Q' g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q c ρ → compQFit A Q' c ρ := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => intro ρ h; exact hQ g _ h
  | bind c k ihc ihk => intro ρ h; exact ⟨ihc ρ h.1, fun x hx => ihk _ (h.2 x hx)⟩
  | ite b c d ihc ihd =>
    intro ρ h
    simp only [compQFit] at h ⊢
    split
    · next hb => rw [hb] at h; exact ihc ρ h
    · next hb => simp only [hb] at h; exact ihd ρ h
  | caseOpt e n s ihn ihs =>
    intro ρ h
    simp only [compQFit] at h ⊢
    rcases hx : e.eval ρ with _ | x
    · rw [hx] at h; exact ihn ρ h
    · rw [hx] at h; exact ihs _ h
  | caseSum e l r ihl ihr =>
    intro ρ h
    simp only [compQFit] at h ⊢
    rcases hx : e.eval ρ with x | x
    · rw [hx] at h; exact ihl _ h
    · rw [hx] at h; exact ihr _ h
  | iter n e body ihb => intro ρ h j hj a ha; exact ihb _ (h j hj a ha)
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp => intro ρ h x hx; exact ihp _ (h x hx)
  | consumeFirstM K l p mk ihp => intro ρ h x hx; exact ihp _ (h x hx)
  | foldM K l z f ihf => intro ρ h j hj x hx acc hacc; exact ihf _ (h j hj x hx acc hacc)

/-- **Query fits from the leaf invariant.** -/
theorem compQFit_of_leaf (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hQ : ∀ g x, LeafAll P (I.dom g) x → Q g x) (hS : SmpLeaf P I) (hA : AnsLeaf P A)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) (hO : CompOps (OpLeaf P) c)
    (hρ : EnvLeaf P ρ) : compQFit A Q c ρ :=
  compQFit_mono A hQ c ρ (compLeaf P A hS hA c ρ hO hρ).1

end CompWalk

end Computational.Proofs.WordRAM.Form1.LeafAllWalk
