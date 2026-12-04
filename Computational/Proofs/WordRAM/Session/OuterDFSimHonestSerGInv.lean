/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore  -- proof-setup: allow-public-import

/-!
# Type-directed invariant engine over `SuppE`/`SuppC` (`OuterDFSimHonestSerGInv`, #22 Fix B)

Untrusted, proofs only (`Computational/Proofs/`). Fix a distinguished value type `H` and a
predicate `P : H.denote → Prop`. `G H P t v` says that every `H`-typed sub-value of `v : t.denote`
(through products, sums, options, lists, and tables) satisfies `P`. A syntactic checker
`OKE`/`OKC` descends structurally through pure plumbing (`var`/`pair`/`fst`/`snd`/`letE`/branches)
and, at any other node, demands either that the node's type contains no `H` (`NoH`) or a
semantic escape (`SemOKE`/`SemOKC`: `G` holds on every `SuppE`/`SuppC` output from a `G`-env).

Main theorems: `suppE_G` (`OKE e → GEnv ρ → SuppE tbl e ρ v → G t v`) and `suppC_G`.
-/

public section

namespace Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGInv

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppE SuppC suppE_eq_eval_of_qFree
  suppE_eval_of_qFree)

set_option autoImplicit false

section GInv

variable {S : Sig} (H : Ty S) (P : H.denote → Prop)

/-- `P` holds at `v` whenever `t` is the distinguished type `H`. -/
@[expose] def HAt (t : Ty S) (v : t.denote) : Prop := ∀ h : t = H, P (cast (congrArg Ty.denote h) v)

/-- Every `H`-typed sub-value of `v` satisfies `P`. -/
@[expose] def G : (t : Ty S) → t.denote → Prop
  | .base b, v => HAt H P (.base b) v
  | .unit, v => HAt H P .unit v
  | .bool, v => HAt H P .bool v
  | .nat, v => HAt H P .nat v
  | .opt t, v => HAt H P (.opt t) v ∧ ∀ x, v = some x → G t x
  | .prod a b, v => HAt H P (.prod a b) v ∧ G a v.1 ∧ G b v.2
  | .sum a b, v => HAt H P (.sum a b) v ∧
      (match v with
        | .inl x => G a x
        | .inr y => G b y)
  | .list t, v => HAt H P (.list t) v ∧ ∀ x ∈ v, G t x
  | .tbl t, v => HAt H P (.tbl t) v ∧ ∀ n, G t (v n)

/-- `t` contains no occurrence of `H`. -/
@[expose] def NoH : Ty S → Prop
  | .base b => Ty.base b ≠ H
  | .unit => Ty.unit ≠ H
  | .bool => Ty.bool ≠ H
  | .nat => Ty.nat ≠ H
  | .opt t => Ty.opt t ≠ H ∧ NoH t
  | .prod a b => Ty.prod a b ≠ H ∧ NoH a ∧ NoH b
  | .sum a b => Ty.sum a b ≠ H ∧ NoH a ∧ NoH b
  | .list t => Ty.list t ≠ H ∧ NoH t
  | .tbl t => Ty.tbl t ≠ H ∧ NoH t

/-- `G` on every entry of an environment. -/
@[expose] def GEnv : {Γ : List (Ty S)} → Env Γ → Prop
  | _, .nil => True
  | _, .cons (t := t) x ρ => G H P t x ∧ GEnv ρ

variable {H P}

theorem hAt_of_ne {t : Ty S} (v : t.denote) (h : t ≠ H) : HAt H P t v :=
  fun h' => absurd h' h

theorem G_of_noH : ∀ {t : Ty S} (v : t.denote), NoH H t → G H P t v
  | .base _, v, h => hAt_of_ne v h
  | .unit, v, h => hAt_of_ne v h
  | .bool, v, h => hAt_of_ne v h
  | .nat, v, h => hAt_of_ne v h
  | .opt _, v, h => ⟨hAt_of_ne v h.1, fun x _ => G_of_noH x h.2⟩
  | .prod _ _, v, h => ⟨hAt_of_ne v h.1, G_of_noH v.1 h.2.1, G_of_noH v.2 h.2.2⟩
  | .sum _ _, v, h => ⟨hAt_of_ne v h.1, by
      cases v with
      | inl x => exact G_of_noH x h.2.1
      | inr y => exact G_of_noH y h.2.2⟩
  | .list _, v, h => ⟨hAt_of_ne v h.1, fun x _ => G_of_noH x h.2⟩
  | .tbl _, v, h => ⟨hAt_of_ne v h.1, fun n => G_of_noH (v n) h.2⟩

theorem GEnv_get : ∀ {Γ : List (Ty S)} {t : Ty S} (ρ : Env Γ) (x : Var Γ t), GEnv H P ρ → G H P t (ρ.get x)
  | _, _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ ρ, .succ x, h => GEnv_get ρ x h.2

theorem G_list_cons {t : Ty S} {x : t.denote} {l : List t.denote} (hne : Ty.list t ≠ H)
    (hx : G H P t x) (hl : G H P (.list t) l) : G H P (.list t) (x :: l) :=
  ⟨hAt_of_ne _ hne, fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact hl.2 y hy⟩

theorem G_list_take {t : Ty S} {l : List t.denote} (n : ℕ) (hne : Ty.list t ≠ H)
    (hl : G H P (.list t) l) : G H P (.list t) (l.take n) :=
  ⟨hAt_of_ne _ hne, fun y hy => hl.2 y (List.mem_of_mem_take hy)⟩

theorem G_list_append {t : Ty S} {a b : List t.denote} (hne : Ty.list t ≠ H)
    (ha : G H P (.list t) a) (hb : G H P (.list t) b) : G H P (.list t) (a ++ b) :=
  ⟨hAt_of_ne _ hne, fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact ha.2 y hy
    · exact hb.2 y hy⟩

variable {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}

section Checker

variable (H₀ : Ty S₀) (P₀ : H₀.denote → Prop) (tbl : OpQTbl O T')

/-- Semantic escape: `G` holds on every `SuppE` output from a `G`-environment. -/
@[expose] def SemOKE {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) : Prop :=
  ∀ (ρ : Env Γ) (v : t.denote), GEnv H₀ P₀ ρ → SuppE tbl e ρ v → G H₀ P₀ t v

/-- Syntactic checker; every node also admits the semantic escape `SemOKE`. -/
@[expose] def OKE : {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Prop
  | _, _, .var x => SemOKE H₀ P₀ tbl (.var x) ∨ True
  | _, .prod t u, .pair a b =>
      SemOKE H₀ P₀ tbl (.pair a b) ∨ (Ty.prod t u ≠ H₀ ∧ OKE a ∧ OKE b)
  | _, _, .fst a => SemOKE H₀ P₀ tbl (.fst a) ∨ OKE a
  | _, _, .snd a => SemOKE H₀ P₀ tbl (.snd a) ∨ OKE a
  | _, .sum t u, .inl a => SemOKE H₀ P₀ tbl (.inl (u := u) a) ∨ (Ty.sum t u ≠ H₀ ∧ OKE a)
  | _, .sum t u, .inr a => SemOKE H₀ P₀ tbl (.inr (t := t) a) ∨ (Ty.sum t u ≠ H₀ ∧ OKE a)
  | Γ, .opt t, .none => SemOKE H₀ P₀ tbl (.none (Γ := Γ) (t := t)) ∨ Ty.opt t ≠ H₀
  | _, .opt t, .some a => SemOKE H₀ P₀ tbl (.some a) ∨ (Ty.opt t ≠ H₀ ∧ OKE a)
  | _, _, .letE a b => SemOKE H₀ P₀ tbl (.letE a b) ∨ (OKE a ∧ OKE b)
  | _, _, .ite c a b => SemOKE H₀ P₀ tbl (.ite c a b) ∨ (OKE a ∧ OKE b)
  | _, _, .caseOpt e n s => SemOKE H₀ P₀ tbl (.caseOpt e n s) ∨ (OKE e ∧ OKE n ∧ OKE s)
  | _, _, .caseSum e l r => SemOKE H₀ P₀ tbl (.caseSum e l r) ∨ (OKE e ∧ OKE l ∧ OKE r)
  | _, .list t, .appendL K a b =>
      SemOKE H₀ P₀ tbl (.appendL K a b) ∨ (Ty.list t ≠ H₀ ∧ OKE a ∧ OKE b)
  | _, t, e => SemOKE H₀ P₀ tbl e ∨ NoH H₀ t

end Checker

theorem suppE_G (tbl : OpQTbl O T') {H₀ : Ty S₀} {P₀ : H₀.denote → Prop} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) (v : t.denote),
      OKE H₀ P₀ tbl e → GEnv H₀ P₀ ρ → SuppE tbl e ρ v → G H₀ P₀ t v := by
  intro Γ t e
  induction e with
  | var x =>
      intro ρ v hok hρ hv
      rcases hok with hsem | _
      · exact hsem ρ v hρ hv
      rw [show v = ρ.get x from hv]
      exact GEnv_get ρ x hρ
  | pair a b iha ihb =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨va, vb, hva, hvb, rfl⟩ := hv
      exact ⟨hAt_of_ne _ hok.1, iha ρ va hok.2.1 hρ hva, ihb ρ vb hok.2.2 hρ hvb⟩
  | fst a iha =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact (iha ρ va hok hρ hva).2.1
  | snd a iha =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact (iha ρ va hok hρ hva).2.2
  | inl a iha =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact ⟨hAt_of_ne _ hok.1, iha ρ va hok.2 hρ hva⟩
  | inr a iha =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact ⟨hAt_of_ne _ hok.1, iha ρ va hok.2 hρ hva⟩
  | none =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      have hv' : v = Option.none := hv
      subst hv'
      exact ⟨hAt_of_ne _ hok, fun _ hx => nomatch hx⟩
  | some a iha =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨va, hva, rfl⟩ := hv
      exact ⟨hAt_of_ne _ hok.1, fun x hx => by
        cases hx
        exact iha ρ va hok.2 hρ hva⟩
  | letE a b iha ihb =>
      intro ρ v hok hρ hv
      rcases hok with hsem | ⟨hoa, hob⟩
      · exact hsem ρ v hρ hv
      obtain ⟨va, hva, hvb⟩ := hv
      exact ihb (.cons va ρ) v hob ⟨iha ρ va hoa hρ hva, hρ⟩ hvb
  | ite c a b _ iha ihb =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨vc, _, hbr⟩ := hv
      cases vc
      · exact ihb ρ v hok.2 hρ hbr
      · exact iha ρ v hok.1 hρ hbr
  | caseOpt e n s ihe ihn ihs =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨ve, hve, hbr⟩ := hv
      have hge := ihe ρ ve hok.1 hρ hve
      cases ve with
      | none => exact ihn ρ v hok.2.1 hρ hbr
      | some x => exact ihs (.cons x ρ) v hok.2.2 ⟨hge.2 x rfl, hρ⟩ hbr
  | caseSum e l r ihe ihl ihr =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨ve, hve, hbr⟩ := hv
      have hge := ihe ρ ve hok.1 hρ hve
      cases ve with
      | inl x => exact ihl (.cons x ρ) v hok.2.1 ⟨hge.2, hρ⟩ hbr
      | inr y => exact ihr (.cons y ρ) v hok.2.2 ⟨hge.2, hρ⟩ hbr
  | appendL K a b iha ihb =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨va, vb, hva, hvb, rfl⟩ := hv
      exact G_list_take K hok.1 (G_list_append hok.1 (iha ρ va hok.2.1 hρ hva) (ihb ρ vb hok.2.2 hρ hvb))
  | op o a _ =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hn
      · exact hsem ρ v hρ hv
      · exact G_of_noH v hn
  | unit | bool _ | nat _ | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | not _ | and _ _ | nil | cons _ _ | len _ | take _ _ | findB _ _ _ | anyB _ _ _
  | mapB _ _ _ | foldrB _ _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hn
      · exact hsem ρ v hρ hv
      · exact G_of_noH v hn

/-- Every expression admits the semantic escape. -/
theorem oke_of_sem (tbl : OpQTbl O T') {H₀ : Ty S₀} {P₀ : H₀.denote → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : SemOKE H₀ P₀ tbl e) : OKE H₀ P₀ tbl e := by
  cases e <;> exact Or.inl h

/-- `H`-free expressions are trivially checked. -/
theorem oke_of_noH (tbl : OpQTbl O T') {H₀ : Ty S₀} {P₀ : H₀.denote → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : NoH H₀ t) : OKE H₀ P₀ tbl e :=
  oke_of_sem tbl e fun _ v _ _ => G_of_noH v h

/-- Pure-evaluation consequence: a checked tabled-op-free expression evaluates into `G`. -/
theorem eval_G_of_qFree (tbl : OpQTbl O T') {H₀ : Ty S₀} {P₀ : H₀.denote → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ)
    (hok : OKE H₀ P₀ tbl e) (hq : qFree tbl e = true) (hρ : GEnv H₀ P₀ ρ) : G H₀ P₀ t (e.eval ρ) :=
  suppE_G tbl e ρ _ hok hρ (suppE_eval_of_qFree tbl e ρ hq)

/-- Build a semantic escape from a pure-evaluation proof for a tabled-op-free expression. -/
theorem semOKE_of_qFree (tbl : OpQTbl O T') {H₀ : Ty S₀} {P₀ : H₀.denote → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (hq : qFree tbl e = true)
    (h : ∀ ρ : Env Γ, GEnv H₀ P₀ ρ → G H₀ P₀ t (e.eval ρ)) : SemOKE H₀ P₀ tbl e := by
  intro ρ v hρ hv
  rw [suppE_eq_eval_of_qFree tbl e ρ hq hv]
  exact h ρ hρ

/-! ### Computations -/

section CompChecker

variable {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
variable (H₀ : Ty S₀) (P₀ : H₀.denote → Prop) (tbl : OpQTbl O T')

/-- Semantic escape for computations. -/
@[expose] def SemOKC {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) : Prop :=
  ∀ (ρ : Env Γ) (v : t.denote), GEnv H₀ P₀ ρ → SuppC tbl c ρ v → G H₀ P₀ t v

/-- Syntactic checker for computations; every node also admits `SemOKC`. -/
@[expose] def OKC : {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Prop
  | _, _, .ret e => SemOKC H₀ P₀ tbl (.ret (I := I) e) ∨ OKE H₀ P₀ tbl e
  | _, _, .bind c k => SemOKC H₀ P₀ tbl (.bind c k) ∨ (OKC c ∧ OKC k)
  | _, _, .ite b c d => SemOKC H₀ P₀ tbl (.ite b c d) ∨ (OKC c ∧ OKC d)
  | _, _, .caseOpt e n s =>
      SemOKC H₀ P₀ tbl (.caseOpt e n s) ∨ (OKE H₀ P₀ tbl e ∧ OKC n ∧ OKC s)
  | _, _, .caseSum e l r =>
      SemOKC H₀ P₀ tbl (.caseSum e l r) ∨ (OKE H₀ P₀ tbl e ∧ OKC l ∧ OKC r)
  | _, t, c => SemOKC H₀ P₀ tbl c ∨ NoH H₀ t

end CompChecker

theorem suppC_G {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} (tbl : OpQTbl O T')
    {H₀ : Ty S₀} {P₀ : H₀.denote → Prop} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) (v : t.denote),
      OKC H₀ P₀ tbl c → GEnv H₀ P₀ ρ → SuppC tbl c ρ v → G H₀ P₀ t v := by
  intro Γ t c
  induction c with
  | ret e =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      exact suppE_G tbl e ρ v hok hρ hv
  | bind c k ihc ihk =>
      intro ρ v hok hρ hv
      rcases hok with hsem | ⟨hoc, hok⟩
      · exact hsem ρ v hρ hv
      obtain ⟨vc, hvc, hvk⟩ := hv
      exact ihk (.cons vc ρ) v hok ⟨ihc ρ vc hoc hρ hvc, hρ⟩ hvk
  | ite b c d ihc ihd =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨vb, _, hbr⟩ := hv
      cases vb
      · exact ihd ρ v hok.2 hρ hbr
      · exact ihc ρ v hok.1 hρ hbr
  | caseOpt e n s ihn ihs =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨ve, hve, hbr⟩ := hv
      have hge := suppE_G tbl e ρ ve hok.1 hρ hve
      cases ve with
      | none => exact ihn ρ v hok.2.1 hρ hbr
      | some x => exact ihs (.cons x ρ) v hok.2.2 ⟨hge.2 x rfl, hρ⟩ hbr
  | caseSum e l r ihl ihr =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hok
      · exact hsem ρ v hρ hv
      obtain ⟨ve, hve, hbr⟩ := hv
      have hge := suppE_G tbl e ρ ve hok.1 hρ hve
      cases ve with
      | inl x => exact ihl (.cons x ρ) v hok.2.1 ⟨hge.2, hρ⟩ hbr
      | inr y => exact ihr (.cons y ρ) v hok.2.2 ⟨hge.2, hρ⟩ hbr
  | sample _ _ | query _ _ | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
      intro ρ v hok hρ hv
      rcases hok with hsem | hn
      · exact hsem ρ v hρ hv
      · exact G_of_noH v hn

/-- Every computation admits the semantic escape. -/
theorem okc_of_sem {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} (tbl : OpQTbl O T')
    {H₀ : Ty S₀} {P₀ : H₀.denote → Prop} {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t)
    (h : SemOKC H₀ P₀ tbl c) : OKC H₀ P₀ tbl c := by
  cases c <;> exact Or.inl h

/-- `H`-free computations are trivially checked. -/
theorem okc_of_noH {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} (tbl : OpQTbl O T')
    {H₀ : Ty S₀} {P₀ : H₀.denote → Prop} {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t)
    (h : NoH H₀ t) : OKC H₀ P₀ tbl c :=
  okc_of_sem tbl c fun _ v _ _ => G_of_noH v h

end GInv

end Computational.Proofs.WordRAM.Session.OuterDFSimHonestSerGInv

