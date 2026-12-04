/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.IoChargeF -- proof-setup: allow-public-import

/-!
# Run-Local Fixed-Width Preservation (`RunFixFits`)

**Checked by Lean.** Fixed-width counterpart of the run-local size lemmas of
`GRedBoundedOfBounds`: under a fixity `F` without a `.nat` bit bound (`F.natBits = none`), every
run value of a reduction is `Ty.FixFits F` whenever its input, the encoded game queries
(`AllGameQueriesFixFits`) and the target answers (`Iface.AnswerOk`) are, provided every operator the
reduction uses (`allOps p`) maps `FixFits` inputs to `FixFits` outputs (`OpsFixHonestOn O F p`) and
the samplers emit `FixFits` values (`SampFixHonest`). The headline results are
`ReductionDsl.CostedReduction.runFixFits_of` and `ReductionDsl.TwoStageCostedReduction.runFixFits_of`.
-/
open ReductionDsl (AllGameQueriesFixFits Comp CostedReduction Env Expr GameCodec Iface Mid Ops Samplers Sig TwoStageCostedReduction Ty Var consumeFirstML_mem findML_mem foldML_fits_when handlerImpl iterM_fits_when mapML_mem_when mem_supportWhen_bind_iff mem_supportWhen_map_iff mem_supportWhen_pure_iff mem_supportWhen_query_iff runFuel supportWhen supportWhen_subset_support)

public section

namespace Computational.Proofs.ReductionDsl.RunFixFits

set_option autoImplicit false

open OracleComp OracleSpec

section Defs

variable {S : Sig}

/-- Every entry of an environment satisfies `Ty.FixFits F`. -/
@[expose] def _root_.ReductionDsl.Env.FixFits (F : ReductionDsl.Ty.Fix S) : {Γ : List (Ty S)} → Env Γ → Prop
  | _, .nil => True
  | _, .cons (t := t) x ρ => t.FixFits F x ∧ ReductionDsl.Env.FixFits F ρ

/-- Operators with `p o = true` map `Ty.FixFits F` inputs to `Ty.FixFits F` outputs. -/
@[expose] def OpsFixHonestOn (O : Ops S) (F : ReductionDsl.Ty.Fix S) (p : O.Op → Bool) : Prop :=
  ∀ o, p o = true → ∀ x, (O.dom o).FixFits F x → (O.cod o).FixFits F (O.eval o x)

/-- Samplers map `Ty.FixFits F` inputs to `Ty.FixFits F` outputs. -/
@[expose] def SampFixHonest (X : Samplers S) (F : ReductionDsl.Ty.Fix S) : Prop :=
  ∀ s x, (X.sDom s).FixFits F x → ∀ y ∈ support (X.samp s x), (X.sTy s).FixFits F y

theorem _root_.ReductionDsl.Env.fixFits_get {F : ReductionDsl.Ty.Fix S} : ∀ {Γ : List (Ty S)} {t : Ty S} (ρ : Env Γ) (v : Var Γ t),
    ReductionDsl.Env.FixFits F ρ → t.FixFits F (ρ.get v)
  | _, _, .cons _ _, .zero, hρ => hρ.1
  | _, _, .cons _ ρ, .succ v, hρ => ReductionDsl.Env.fixFits_get ρ v hρ.2

theorem _root_.ReductionDsl.Env.FixFits.nil' {F : ReductionDsl.Ty.Fix S} : ReductionDsl.Env.FixFits F (ReductionDsl.Env.nil : Env ([] : List (Ty S))) :=
  trivial

theorem _root_.ReductionDsl.Env.FixFits.cons' {F : ReductionDsl.Ty.Fix S} {Γ : List (Ty S)} {t : Ty S} {x : t.denote}
    {ρ : Env Γ} (hx : t.FixFits F x) (hρ : ReductionDsl.Env.FixFits F ρ) : ReductionDsl.Env.FixFits F (ReductionDsl.Env.cons x ρ) :=
  And.intro hx hρ

theorem _root_.ReductionDsl.Ty.fixFits_nat {F : ReductionDsl.Ty.Fix S} (hN : F.natBits = Option.none) (n : ℕ) :
    ReductionDsl.Ty.FixFits F (.nat : Ty S) n := by
  intro k hk; rw [hN] at hk; cases hk

end Defs

section ArgOps

variable {S : Sig} {O : Ops S}

/-- A Boolean predicate on operator nodes that may inspect the operator's argument expression
(e.g. to admit `pbVarint` only when applied to a fixed-width length). -/
abbrev OpArgPred (O : Ops S) : Type :=
  ∀ {Γ : List (Ty S)} (o : O.Op), Expr O Γ (O.dom o) → Bool

@[expose] def _root_.ReductionDsl.Expr.allOpsE (pe : OpArgPred O) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ => true
  | _, _, .unit => true
  | _, _, .bool _ => true
  | _, _, .nat _ => true
  | _, _, .add a b => a.allOpsE pe && b.allOpsE pe
  | _, _, .sub a b => a.allOpsE pe && b.allOpsE pe
  | _, _, .mulK _ a => a.allOpsE pe
  | _, _, .divK _ a => a.allOpsE pe
  | _, _, .modK _ a => a.allOpsE pe
  | _, _, .lt a b => a.allOpsE pe && b.allOpsE pe
  | _, _, .eqN a b => a.allOpsE pe && b.allOpsE pe
  | _, _, .not a => a.allOpsE pe
  | _, _, .and a b => a.allOpsE pe && b.allOpsE pe
  | _, _, .ite c a b => c.allOpsE pe && (a.allOpsE pe && b.allOpsE pe)
  | _, _, .pair a b => a.allOpsE pe && b.allOpsE pe
  | _, _, .fst a => a.allOpsE pe
  | _, _, .snd a => a.allOpsE pe
  | _, _, .inl a => a.allOpsE pe
  | _, _, .inr a => a.allOpsE pe
  | _, _, .none => true
  | _, _, .some a => a.allOpsE pe
  | _, _, .caseOpt e n s => e.allOpsE pe && (n.allOpsE pe && s.allOpsE pe)
  | _, _, .caseSum e l r => e.allOpsE pe && (l.allOpsE pe && r.allOpsE pe)
  | _, _, .letE e b => e.allOpsE pe && b.allOpsE pe
  | _, _, .op o a => pe o a && a.allOpsE pe
  | _, _, .nil => true
  | _, _, .cons x l => x.allOpsE pe && l.allOpsE pe
  | _, _, .len l => l.allOpsE pe
  | _, _, .take n l => n.allOpsE pe && l.allOpsE pe
  | _, _, .appendL _ a b => a.allOpsE pe && b.allOpsE pe
  | _, _, .findB _ l q => l.allOpsE pe && q.allOpsE pe
  | _, _, .anyB _ l q => l.allOpsE pe && q.allOpsE pe
  | _, _, .mapB _ l f => l.allOpsE pe && f.allOpsE pe
  | _, _, .foldrB _ l z f => l.allOpsE pe && (z.allOpsE pe && f.allOpsE pe)
  | _, _, .tconst a => a.allOpsE pe
  | _, _, .tget m i => m.allOpsE pe && i.allOpsE pe
  | _, _, .tset m i a => m.allOpsE pe && (i.allOpsE pe && a.allOpsE pe)

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Every operator node of `c` (including those inside its expressions) satisfies `pe`. -/
@[expose] def _root_.ReductionDsl.Comp.allOpsE (pe : OpArgPred O) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e => e.allOpsE pe
  | _, _, .bind c k => c.allOpsE pe && k.allOpsE pe
  | _, _, .ite b c d => b.allOpsE pe && (c.allOpsE pe && d.allOpsE pe)
  | _, _, .caseOpt e n s => e.allOpsE pe && (n.allOpsE pe && s.allOpsE pe)
  | _, _, .caseSum e l r => e.allOpsE pe && (l.allOpsE pe && r.allOpsE pe)
  | _, _, .sample _ e => e.allOpsE pe
  | _, _, .query _ e => e.allOpsE pe
  | _, _, .iter _ e body => e.allOpsE pe && body.allOpsE pe
  | _, _, .findM _ l q => l.allOpsE pe && q.allOpsE pe
  | _, _, .anyM _ l q => l.allOpsE pe && q.allOpsE pe
  | _, _, .mapM _ l f => l.allOpsE pe && f.allOpsE pe
  | _, _, .consumeFirstM _ l q mk => l.allOpsE pe && (q.allOpsE pe && mk.allOpsE pe)
  | _, _, .foldM _ l z f => l.allOpsE pe && (z.allOpsE pe && f.allOpsE pe)

variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out ch rIn2 : Ty S}

/-- Every operator node of a one-stage reduction satisfies `pe`. -/
@[expose] def _root_.ReductionDsl.CostedReduction.allOpsE (R : CostedReduction O I G C rIn aIn aOut out)
    (pe : OpArgPred O) : Bool :=
  R.init.allOpsE pe && (R.handle.allOpsE pe && R.finish.allOpsE pe)

/-- Every operator node of a two-stage reduction satisfies `pe`. -/
@[expose] def _root_.ReductionDsl.TwoStageCostedReduction.allOpsE
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (pe : OpArgPred O) : Bool :=
  R.init.allOpsE pe && (R.handlePre.allOpsE pe && (R.handlePost.allOpsE pe &&
    (R.chDone.allOpsE pe && (R.resume.allOpsE pe && R.finish.allOpsE pe))))

theorem _root_.ReductionDsl.Expr.allOps_of_allOpsE {pe : OpArgPred O} {p : O.Op → Bool}
    (hpq : ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)), pe o a = true → p o = true)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : e.allOpsE pe = true → e.allOps p = true := by
  induction e with
  | op o a ih =>
    simp only [ReductionDsl.Expr.allOpsE, _root_.ReductionDsl.Expr.allOps, Bool.and_eq_true]
    exact fun h => ⟨hpq o a h.1, ih h.2⟩
  | _ => simp_all [ReductionDsl.Expr.allOpsE, _root_.ReductionDsl.Expr.allOps]

theorem _root_.ReductionDsl.Comp.allOps_of_allOpsE {pe : OpArgPred O} {p : O.Op → Bool}
    (hpq : ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)), pe o a = true → p o = true)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) : c.allOpsE pe = true → c.allOps p = true := by
  induction c <;> simp_all [ReductionDsl.Comp.allOpsE, _root_.ReductionDsl.Comp.allOps, ReductionDsl.Expr.allOps_of_allOpsE hpq]

theorem _root_.ReductionDsl.CostedReduction.allOps_of_allOpsE {pe : OpArgPred O} {p : O.Op → Bool}
    (hpq : ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)), pe o a = true → p o = true)
    (R : CostedReduction O I G C rIn aIn aOut out) : R.allOpsE pe = true → R.allOps p = true := by
  simp only [ReductionDsl.CostedReduction.allOpsE, _root_.ReductionDsl.CostedReduction.allOps, Bool.and_eq_true]
  exact fun h => ⟨ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.1, ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.1,
    ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.2⟩

theorem _root_.ReductionDsl.TwoStageCostedReduction.allOps_of_allOpsE {pe : OpArgPred O} {p : O.Op → Bool}
    (hpq : ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)), pe o a = true → p o = true)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) :
    R.allOpsE pe = true → R.allOps p = true := by
  simp only [ReductionDsl.TwoStageCostedReduction.allOpsE, _root_.ReductionDsl.TwoStageCostedReduction.allOps, Bool.and_eq_true]
  exact fun h => ⟨ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.1, ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.1,
    ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.2.1, ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.2.2.1,
    ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.2.2.2.1, ReductionDsl.Comp.allOps_of_allOpsE hpq _ h.2.2.2.2.2⟩

/-- The immediate operand of an operator node satisfies `Ty.FixFits F` (vacuous for other nodes). -/
@[expose] def _root_.ReductionDsl.Expr.ChildFits (F : ReductionDsl.Ty.Fix S) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Env Γ → Prop
  | _, _, .op o b, ρ => (O.dom o).FixFits F (b.eval ρ)
  | _, _, _, _ => True

/-- Operator nodes admitted by `pe` map `Ty.FixFits F` operands to `Ty.FixFits F` outputs, given
also that the operand's own immediate operand fits (`ReductionDsl.Expr.ChildFits`). -/
@[expose] def OpsFixHonestOnE (O : Ops S) (F : ReductionDsl.Ty.Fix S) (pe : OpArgPred O) : Prop :=
  ∀ {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)) (ρ : Env Γ), pe o a = true →
    (O.dom o).FixFits F (a.eval ρ) → a.ChildFits F ρ → (O.cod o).FixFits F (O.eval o (a.eval ρ))

/-- Operator-level fix-honesty is argument-level fix-honesty for the argument-blind predicate. -/
theorem OpsFixHonestOn.toE {F : ReductionDsl.Ty.Fix S} {p : O.Op → Bool} (hO : OpsFixHonestOn O F p) :
    OpsFixHonestOnE O F (fun o _ => p o) :=
  fun o _ _ hp hx _ => hO o hp _ hx

end ArgOps

section ExprComp

variable {S : Sig} {O : Ops S} {F : ReductionDsl.Ty.Fix S} {pe : OpArgPred O}

private theorem foldr_fixFits {α β : Type} (P : β → Prop) (Q : α → Prop) (f : α → β → β)
    (hf : ∀ x b, Q x → P b → P (f x b)) :
    ∀ (l : List α) (z : β), (∀ x ∈ l, Q x) → P z → P (l.foldr f z)
  | [], _, _, hz => hz
  | x :: l, z, hl, hz =>
    hf x _ (hl x (by simp)) (foldr_fixFits P Q f hf l z (fun y hy => hl y (by simp [hy])) hz)

/-- Expression evaluation preserves `Ty.FixFits F` when every operator node is fix-honest; the operand
of a top-level operator node fits as well (`ReductionDsl.Expr.ChildFits`). -/
theorem _root_.ReductionDsl.Expr.fixFits_eval_child (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    e.allOpsE pe = true → ∀ ρ : Env Γ, ReductionDsl.Env.FixFits F ρ →
      t.FixFits F (e.eval ρ) ∧ e.ChildFits F ρ := by
  induction e with
  | var v => intro _ ρ hρ; exact ⟨ReductionDsl.Env.fixFits_get ρ v hρ, trivial⟩
  | unit | bool | lt | eqN | not | and | anyB => intros; exact ⟨trivial, trivial⟩
  | nat | add | sub | mulK | divK | modK | len => intros; exact ⟨ReductionDsl.Ty.fixFits_nat hN _, trivial⟩
  | ite c a b _ iha ihb =>
    intro he ρ hρ
    refine ⟨?_, trivial⟩
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.eval]
    split
    · exact (iha he.2.1 ρ hρ).1
    · exact (ihb he.2.2 ρ hρ).1
  | pair a b iha ihb =>
    intro he ρ hρ
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    exact ⟨⟨(iha he.1 ρ hρ).1, (ihb he.2 ρ hρ).1⟩, trivial⟩
  | fst a iha => intro he ρ hρ; exact ⟨(iha he ρ hρ).1.1, trivial⟩
  | snd a iha => intro he ρ hρ; exact ⟨(iha he ρ hρ).1.2, trivial⟩
  | inl a iha => intro he ρ hρ; exact ⟨(iha he ρ hρ).1, trivial⟩
  | inr a iha => intro he ρ hρ; exact ⟨(iha he ρ hρ).1, trivial⟩
  | none => intros; exact ⟨trivial, trivial⟩
  | some a iha => intro he ρ hρ; exact ⟨(iha he ρ hρ).1, trivial⟩
  | caseOpt e n s ihe ihn ihs =>
    intro he ρ hρ
    refine ⟨?_, trivial⟩
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    have hx := (ihe he.1 ρ hρ).1
    simp only [ReductionDsl.Expr.eval]
    split
    · exact (ihn he.2.1 ρ hρ).1
    · next x hx' =>
      rw [hx'] at hx
      exact (ihs he.2.2 _ (ReductionDsl.Env.FixFits.cons' hx hρ)).1
  | caseSum e l r ihe ihl ihr =>
    intro he ρ hρ
    refine ⟨?_, trivial⟩
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    have hx := (ihe he.1 ρ hρ).1
    simp only [ReductionDsl.Expr.eval]
    split
    · next x hx' =>
      rw [hx'] at hx
      exact (ihl he.2.1 _ (ReductionDsl.Env.FixFits.cons' hx hρ)).1
    · next x hx' =>
      rw [hx'] at hx
      exact (ihr he.2.2 _ (ReductionDsl.Env.FixFits.cons' hx hρ)).1
  | letE e b ihe ihb =>
    intro he ρ hρ
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    exact ⟨(ihb he.2 _ (ReductionDsl.Env.FixFits.cons' (ihe he.1 ρ hρ).1 hρ)).1, trivial⟩
  | op o a iha =>
    intro he ρ hρ
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    obtain ⟨h1, h2⟩ := iha he.2 ρ hρ
    exact ⟨hO o a ρ he.1 h1 h2, h1⟩
  | nil => intros; exact ⟨by simp [ReductionDsl.Expr.eval, ReductionDsl.Ty.FixFits], trivial⟩
  | cons x l ihx ihl =>
    intro he ρ hρ
    refine ⟨?_, trivial⟩
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact (ihx he.1 ρ hρ).1
    · exact (ihl he.2 ρ hρ).1 y hy
  | take n l _ ihl =>
    intro he ρ hρ
    refine ⟨?_, trivial⟩
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    intro y hy
    exact (ihl he.2 ρ hρ).1 y (List.mem_of_mem_take hy)
  | appendL K a b iha ihb =>
    intro he ρ hρ
    refine ⟨?_, trivial⟩
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    intro y hy
    rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
    · exact (iha he.1 ρ hρ).1 y hy
    · exact (ihb he.2 ρ hρ).1 y hy
  | findB K l q ihl _ =>
    intro he ρ hρ
    refine ⟨?_, trivial⟩
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.eval]
    cases h : ((l.eval ρ).take K).find? (fun x => q.eval (.cons x ρ)) with
    | none => trivial
    | some v =>
      exact (ihl he.1 ρ hρ).1 v (List.mem_of_mem_take (List.mem_of_find?_eq_some h))
  | mapB K l f ihl ihf =>
    intro he ρ hρ
    refine ⟨?_, trivial⟩
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    intro y hy
    simp only [ReductionDsl.Expr.eval, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (ihf he.2 _ (ReductionDsl.Env.FixFits.cons' ((ihl he.1 ρ hρ).1 x (List.mem_of_mem_take hx)) hρ)).1
  | foldrB K l z f ihl ihz ihf =>
    intro he ρ hρ
    refine ⟨?_, trivial⟩
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.eval]
    refine foldr_fixFits (fun b => ReductionDsl.Ty.FixFits F _ b) (fun x => ReductionDsl.Ty.FixFits F _ x) _ ?_ _ _ ?_ ?_
    · exact fun x b hx hb => (ihf he.2.2 _ (ReductionDsl.Env.FixFits.cons' hx (ReductionDsl.Env.FixFits.cons' hb hρ))).1
    · exact fun x hx => (ihl he.1 ρ hρ).1 x (List.mem_of_mem_take hx)
    · exact (ihz he.2.1 ρ hρ).1
  | tconst a iha => intro he ρ hρ; exact ⟨fun _ => (iha he ρ hρ).1, trivial⟩
  | tget m i ihm _ =>
    intro he ρ hρ
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    exact ⟨(ihm he.1 ρ hρ).1 _, trivial⟩
  | tset m i a ihm _ iha =>
    intro he ρ hρ
    refine ⟨fun j => ?_, trivial⟩
    simp only [ReductionDsl.Expr.allOpsE, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.eval]
    split
    · exact (iha he.2.2 ρ hρ).1
    · exact (ihm he.1 ρ hρ).1 j

/-- Expression evaluation preserves `Ty.FixFits F` when every operator node is fix-honest. -/
theorem _root_.ReductionDsl.Expr.fixFits_eval (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : e.allOpsE pe = true) (ρ : Env Γ)
    (hρ : ReductionDsl.Env.FixFits F ρ) : t.FixFits F (e.eval ρ) :=
  (ReductionDsl.Expr.fixFits_eval_child hN hO e he ρ hρ).1

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Run-local `Ty.FixFits F` for `Comp.eval` under `supportWhen (I.AnswerOk F aB)`. -/
theorem _root_.ReductionDsl.Comp.fixFits_eval_when (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe)
    (hS : SampFixHonest I.smp F) (aB : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    c.allOpsE pe = true → ∀ ρ : Env Γ, ReductionDsl.Env.FixFits F ρ →
      ∀ y ∈ supportWhen (I.AnswerOk F aB) (c.eval ρ), t.FixFits F y := by
  induction c with
  | ret e =>
    intro he ρ hρ y hy
    simp only [ReductionDsl.Comp.eval, mem_supportWhen_pure_iff] at hy; subst hy
    exact ReductionDsl.Expr.fixFits_eval hN hO e he ρ hρ
  | bind c k ihc ihk =>
    intro he ρ hρ y hy
    simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    simp only [ReductionDsl.Comp.eval, mem_supportWhen_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact ihk he.2 _ (ReductionDsl.Env.FixFits.cons' (ihc he.1 ρ hρ x hx) hρ) y hy
  | ite b c d ihc ihd =>
    intro he ρ hρ y hy
    simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    simp only [ReductionDsl.Comp.eval] at hy
    split at hy
    · exact ihc he.2.1 ρ hρ y hy
    · exact ihd he.2.2 ρ hρ y hy
  | caseOpt e n s ihn ihs =>
    intro he ρ hρ y hy
    simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    have hx := ReductionDsl.Expr.fixFits_eval hN hO e he.1 ρ hρ
    simp only [ReductionDsl.Comp.eval] at hy
    split at hy
    · exact ihn he.2.1 ρ hρ y hy
    · next x hx' =>
      rw [hx'] at hx
      exact ihs he.2.2 _ (ReductionDsl.Env.FixFits.cons' hx hρ) y hy
  | caseSum e l r ihl ihr =>
    intro he ρ hρ y hy
    simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    have hx := ReductionDsl.Expr.fixFits_eval hN hO e he.1 ρ hρ
    simp only [ReductionDsl.Comp.eval] at hy
    split at hy
    · next x hx' =>
      rw [hx'] at hx
      exact ihl he.2.1 _ (ReductionDsl.Env.FixFits.cons' hx hρ) y hy
    · next x hx' =>
      rw [hx'] at hx
      exact ihr he.2.2 _ (ReductionDsl.Env.FixFits.cons' hx hρ) y hy
  | sample s e =>
    intro he ρ hρ y hy
    simp only [ReductionDsl.Comp.allOpsE] at he
    simp only [ReductionDsl.Comp.eval] at hy
    have hy' := I.support_liftP_subset _ (supportWhen_subset_support _ _ hy)
    exact hS s _ (ReductionDsl.Expr.fixFits_eval hN hO e he ρ hρ) y hy'
  | query g e =>
    intro _ ρ _ y hy
    simp only [ReductionDsl.Comp.eval, mem_supportWhen_map_iff, mem_supportWhen_query_iff] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    exact hu.2 g (e.eval ρ) rfl
  | iter n e body ihb =>
    intro he ρ hρ y hy
    simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    simp only [ReductionDsl.Comp.eval] at hy
    exact iterM_fits_when (I.AnswerOk F aB) (fun _ a => ReductionDsl.Ty.FixFits F _ a) 0
      (fun a => body.eval (.cons a ρ))
      (fun _ a ha y hy => ihb he.2 _ (ReductionDsl.Env.FixFits.cons' ha hρ) y hy) n 0 (e.eval ρ)
      (ReductionDsl.Expr.fixFits_eval hN hO e he.1 ρ hρ) y hy
  | findM K l q _ =>
    intro he ρ hρ y hy
    simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    have hl := ReductionDsl.Expr.fixFits_eval hN hO l he.1 ρ hρ
    simp only [ReductionDsl.Comp.eval] at hy
    rcases y with _ | v
    · trivial
    · exact hl v (List.mem_of_mem_take (findML_mem _ _ v (supportWhen_subset_support _ _ hy)))
  | anyM => intros; trivial
  | mapM K l f ihf =>
    intro he ρ hρ y hy
    simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    have hl := ReductionDsl.Expr.fixFits_eval hN hO l he.1 ρ hρ
    simp only [ReductionDsl.Comp.eval] at hy
    obtain ⟨-, hm⟩ := mapML_mem_when (I.AnswerOk F aB) _ _ y hy
    intro z hz
    obtain ⟨x, hx, hz⟩ := hm z hz
    exact ihf he.2 _ (ReductionDsl.Env.FixFits.cons' (hl x (List.mem_of_mem_take hx)) hρ) z hz
  | consumeFirstM K l q mk _ =>
    intro he ρ hρ y hy
    simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    have hl := ReductionDsl.Expr.fixFits_eval hN hO l he.1 ρ hρ
    simp only [ReductionDsl.Comp.eval] at hy
    obtain ⟨-, hm⟩ := consumeFirstML_mem _ _ _ y (supportWhen_subset_support _ _ hy)
    refine ⟨trivial, fun z hz => ?_⟩
    obtain ⟨x, hx, rfl | rfl⟩ := hm z hz
    · exact hl _ (List.mem_of_mem_take hx)
    · exact ReductionDsl.Expr.fixFits_eval hN hO mk he.2.2 _ ⟨hl x (List.mem_of_mem_take hx), hρ⟩
  | foldM K l z f ihf =>
    intro he ρ hρ y hy
    simp only [ReductionDsl.Comp.allOpsE, Bool.and_eq_true] at he
    have hl := ReductionDsl.Expr.fixFits_eval hN hO l he.1 ρ hρ
    have hz := ReductionDsl.Expr.fixFits_eval hN hO z he.2.1 ρ hρ
    simp only [ReductionDsl.Comp.eval] at hy
    exact foldML_fits_when (I.AnswerOk F aB) (fun _ b => ReductionDsl.Ty.FixFits F _ b)
      (fun x => ReductionDsl.Ty.FixFits F _ x) 0 (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun _ x b hx hb b' hb' => ihf he.2.2 _ (ReductionDsl.Env.FixFits.cons' hx (ReductionDsl.Env.FixFits.cons' hb hρ)) b' hb')
      ((l.eval ρ).take K) 0 (z.eval ρ) (fun x hx => hl x (List.mem_of_mem_take hx)) hz y hy

end ExprComp

section AllGameQueriesFixFitsLemmas

variable {S : Sig} {κ : Type} {G : OracleSpec κ}

theorem allGameQueriesFixFits_query_bind_inl {F : ReductionDsl.Ty.Fix S} {C : GameCodec S G} {α : Type}
    {n : unifSpec.Domain} {mx : unifSpec.Range n → OracleComp (unifSpec + G) α}
    (h : AllGameQueriesFixFits F C
      (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>= mx))
    (u : unifSpec.Range n) :
    AllGameQueriesFixFits F C (mx u) := by
  unfold AllGameQueriesFixFits at h ⊢
  rw [construct_query_bind] at h
  exact h u

theorem allGameQueriesFixFits_query_bind_inr {F : ReductionDsl.Ty.Fix S} {C : GameCodec S G} {α : Type}
    {t : κ} {mx : G t → OracleComp (unifSpec + G) α}
    (h : AllGameQueriesFixFits F C
      (liftM (OracleSpec.query (spec := unifSpec + G) (.inr t)) >>= mx)) :
    C.Q.FixFits F (C.qenc t) ∧ ∀ u, AllGameQueriesFixFits F C (mx u) := by
  simpa [AllGameQueriesFixFits, construct_query_bind] using h

end AllGameQueriesFixFitsLemmas

section Runs

variable {S : Sig} {O : Ops S} {F : ReductionDsl.Ty.Fix S} {pe : OpArgPred O}
  {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}

theorem _root_.ReductionDsl.CostedReduction.fixFits_simulateQ_when {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G C rIn aIn aOut out)
    (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe) (hS : SampFixHonest I.smp F) (aB : ℕ)
    (hH : R.handle.allOpsE pe = true) :
    ∀ {α : Type} {oa : OracleComp (unifSpec + G) α},
      AllGameQueriesFixFits F C oa →
      ∀ (s : R.σ.denote), R.σ.FixFits F s →
        ∀ r ∈ supportWhen (I.AnswerOk F aB) ((simulateQ R.impl oa).run s), R.σ.FixFits F r.2 := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ s hs r hr
    simp only [simulateQ_pure, StateT.run_pure, mem_supportWhen_pure_iff] at hr
    subst hr
    exact hs
  | query_bind q mx ih =>
    intro hfit s hs r hr
    rw [run_simulateQ_query_bind, mem_supportWhen_bind_iff] at hr
    obtain ⟨⟨v, s'⟩, hstep, hr⟩ := hr
    cases q with
    | inl n =>
      have hfit' := allGameQueriesFixFits_query_bind_inl hfit
      simp only [ReductionDsl.CostedReduction.impl, handlerImpl, StateT.run_lift, mem_supportWhen_bind_iff,
        mem_supportWhen_pure_iff] at hstep
      obtain ⟨u, -, hvs⟩ := hstep
      cases hvs
      exact ih v (hfit' v) s hs r hr
    | inr t =>
      obtain ⟨htFit, hmxFit⟩ := allGameQueriesFixFits_query_bind_inr hfit
      simp only [ReductionDsl.CostedReduction.impl, handlerImpl, StateT.run_mk, mem_supportWhen_bind_iff,
        mem_supportWhen_pure_iff] at hstep
      obtain ⟨⟨ans, s₁⟩, hstep, hvs⟩ := hstep
      cases hvs
      have hs₁ : R.σ.FixFits F s₁ :=
        (ReductionDsl.Comp.fixFits_eval_when hN hO hS aB R.handle hH _ (ReductionDsl.Env.FixFits.cons' hs (ReductionDsl.Env.FixFits.cons' htFit ReductionDsl.Env.FixFits.nil')) (ans, s₁) hstep).2
      exact ih (C.rdec t ans) (hmxFit _) s₁ hs₁ r hr

theorem runFuel_fixFits_when {σ : Ty S} (h : Comp O I [σ, C.Q] (.prod C.R σ))
    (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe) (hS : SampFixHonest I.smp F) (aB : ℕ)
    (hH : h.allOpsE pe = true) {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α)
    (hfit : AllGameQueriesFixFits F C oa) :
    ∀ (fuel : ℕ) (s : σ.denote), σ.FixFits F s →
      ∀ r ∈ supportWhen (I.AnswerOk F aB) (runFuel h dflt oa fuel s), σ.FixFits F r.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro fuel s hs r hr
    simp only [runFuel, construct_pure, mem_supportWhen_pure_iff] at hr
    subst hr
    exact hs
  | query_bind q mx ih =>
    intro fuel s hs r hr
    cases q with
    | inl n =>
      have hfit' := allGameQueriesFixFits_query_bind_inl hfit
      simp only [runFuel, construct_query_bind, mem_supportWhen_bind_iff] at hr
      obtain ⟨u, -, hr⟩ := hr
      exact ih u (hfit' u) fuel s hs r hr
    | inr t =>
      obtain ⟨htFit, hmxFit⟩ := allGameQueriesFixFits_query_bind_inr hfit
      cases fuel with
      | zero =>
        simp only [runFuel, construct_query_bind, mem_supportWhen_pure_iff] at hr
        subst hr
        exact hs
      | succ f =>
        simp only [runFuel, construct_query_bind, mem_supportWhen_bind_iff] at hr
        obtain ⟨⟨v, s'⟩, hstep, hr⟩ := hr
        have hs' : σ.FixFits F s' :=
          (ReductionDsl.Comp.fixFits_eval_when hN hO hS aB h hH _ (ReductionDsl.Env.FixFits.cons' hs (ReductionDsl.Env.FixFits.cons' htFit ReductionDsl.Env.FixFits.nil')) (v, s') hstep).2
        exact ih (C.rdec t v) (hmxFit _) f s' hs' r hr

/-- Run-local fixed-width predicate on a stage-1 `Mid` state, carrying `AllGameQueriesFixFits F C`
on paused continuations. -/
@[expose] def _root_.ReductionDsl.Mid.FixFitsWhen {α : Type} (F : ReductionDsl.Ty.Fix S) (C : GameCodec S G) (π σ ch : Ty S) :
    Mid G α π.denote σ.denote ch.denote → Prop
  | .done _ s => σ.FixFits F s
  | .paused _ c p s k =>
    ch.FixFits F c ∧ π.FixFits F p ∧ σ.FixFits F s ∧ ∀ u, AllGameQueriesFixFits F C (k u)

theorem _root_.ReductionDsl.TwoStageCostedReduction.fixFits_run1_when {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe) (hS : SampFixHonest I.smp F) (aB : ℕ)
    (hH : R.handlePre.allOpsE pe = true) {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α)
    (hfit : AllGameQueriesFixFits F C oa) :
    ∀ (fuel : ℕ) (s : R.σ.denote), R.σ.FixFits F s →
      ∀ m ∈ supportWhen (I.AnswerOk F aB) (R.run1 dflt oa fuel s),
        ReductionDsl.Mid.FixFitsWhen F C R.π R.σ ch m := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro fuel s hs m hm
    simp only [ReductionDsl.TwoStageCostedReduction.run1, construct_pure, mem_supportWhen_pure_iff] at hm
    subst hm
    exact hs
  | query_bind q mx ih =>
    intro fuel s hs m hm
    cases q with
    | inl n =>
      have hfit' := allGameQueriesFixFits_query_bind_inl hfit
      simp only [ReductionDsl.TwoStageCostedReduction.run1, construct_query_bind,
        mem_supportWhen_bind_iff] at hm
      obtain ⟨u, -, hm⟩ := hm
      exact ih u (hfit' u) fuel s hs m hm
    | inr t =>
      obtain ⟨htFit, hmxFit⟩ := allGameQueriesFixFits_query_bind_inr hfit
      cases fuel with
      | zero =>
        simp only [ReductionDsl.TwoStageCostedReduction.run1, construct_query_bind,
          mem_supportWhen_pure_iff] at hm
        subst hm
        exact hs
      | succ f =>
        simp only [ReductionDsl.TwoStageCostedReduction.run1, construct_query_bind,
          mem_supportWhen_bind_iff] at hm
        obtain ⟨res, hstep, hm⟩ := hm
        have hres := ReductionDsl.Comp.fixFits_eval_when hN hO hS aB R.handlePre hH _ (ReductionDsl.Env.FixFits.cons' hs (ReductionDsl.Env.FixFits.cons' htFit ReductionDsl.Env.FixFits.nil'))
          res hstep
        rcases res with ⟨v, s'⟩ | ⟨c, p', s'⟩
        · exact ih (C.rdec t v) (hmxFit _) f s' hres.2 m hm
        · simp only [mem_supportWhen_pure_iff] at hm
          subst hm
          exact ⟨hres.1, hres.2.1, hres.2.2, hmxFit⟩

/-- Fixed-width counterpart of `CostedReduction.RunFits` from fix-honest tables. -/
theorem _root_.ReductionDsl.CostedReduction.runFixFits_of {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G C rIn aIn aOut out)
    (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe) (hS : SampFixHonest I.smp F)
    (hR : R.allOpsE pe = true) (hA : ∀ v : aOut.denote, aOut.FixFits F v) (B : ℕ)
    {A : aIn.denote → OracleComp (unifSpec + G) aOut.denote}
    (hfix : ∀ a, AllGameQueriesFixFits F C (A a))
    {x : rIn.denote} (hx : rIn.FixFits F x) :
    R.RunFixFits F B A x := by
  simp only [ReductionDsl.CostedReduction.allOpsE, Bool.and_eq_true] at hR
  obtain ⟨hI, hH, hF⟩ := hR
  have hInit : ∀ r0 ∈ supportWhen (I.AnswerOk F B) (R.init.eval (.cons x .nil)),
      aIn.FixFits F r0.1 ∧ R.σ.FixFits F r0.2 := fun r0 hr0 =>
    ReductionDsl.Comp.fixFits_eval_when hN hO hS B R.init hI _ (ReductionDsl.Env.FixFits.cons' hx ReductionDsl.Env.FixFits.nil') r0 hr0
  refine ⟨fun y hy => ?_, fun r0 hr0 => ⟨(hInit r0 hr0).1, (hInit r0 hr0).2,
    fun r1 hr1 => ⟨hA r1.1, R.fixFits_simulateQ_when hN hO hS B hH (hfix r0.1) r0.2
      (hInit r0 hr0).2 r1 hr1⟩⟩⟩
  simp only [ReductionDsl.CostedReduction.eval, mem_supportWhen_bind_iff] at hy
  obtain ⟨⟨a, s₀⟩, hs₀, ⟨b, s₁⟩, hs₁, hy⟩ := hy
  have h₁ := R.fixFits_simulateQ_when hN hO hS B hH (hfix a) s₀ (hInit _ hs₀).2 _ hs₁
  exact ReductionDsl.Comp.fixFits_eval_when hN hO hS B R.finish hF _ (ReductionDsl.Env.FixFits.cons' h₁ (ReductionDsl.Env.FixFits.cons' (hA b) ReductionDsl.Env.FixFits.nil')) y hy

/-- Fixed-width counterpart of `TwoStageCostedReduction.RunFits` from fix-honest tables. -/
theorem _root_.ReductionDsl.TwoStageCostedReduction.runFixFits_of {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (hN : F.natBits = Option.none) (hO : OpsFixHonestOnE O F pe) (hS : SampFixHonest I.smp F)
    (hR : R.allOpsE pe = true) (hA : ∀ v : aOut.denote, aOut.FixFits F v) (B fuel : ℕ)
    (dflt : aOut.denote)
    {A : aIn.denote → OracleComp (unifSpec + G) aOut.denote}
    (hfix : ∀ a, AllGameQueriesFixFits F C (A a))
    {x : rIn.denote} (hx : rIn.FixFits F x) :
    R.RunFixFits F B fuel dflt A x := by
  simp only [ReductionDsl.TwoStageCostedReduction.allOpsE, Bool.and_eq_true] at hR
  obtain ⟨hI, hPre, hPost, hCh, hRes, hFin⟩ := hR
  have hInit : ∀ r0 ∈ supportWhen (I.AnswerOk F B) (R.init.eval (.cons x .nil)),
      aIn.FixFits F r0.1 ∧ R.σ.FixFits F r0.2 := fun r0 hr0 =>
    ReductionDsl.Comp.fixFits_eval_when hN hO hS B R.init hI _ (ReductionDsl.Env.FixFits.cons' hx ReductionDsl.Env.FixFits.nil') r0 hr0
  refine ⟨hInit, ?_⟩
  rintro ⟨c0, m⟩ hcm
  simp only [ReductionDsl.TwoStageCostedReduction.eval1, mem_supportWhen_bind_iff] at hcm
  obtain ⟨⟨a, s₀⟩, hs₀, m', hm', hcm⟩ := hcm
  have hMid := R.fixFits_run1_when hN hO hS B hPre dflt (A a) (hfix a) fuel s₀ (hInit _ hs₀).2
    m' hm'
  -- The stage-1 output and `Mid` state.
  have hOut : ch.FixFits F c0 ∧ m = m' := by
    cases m' with
    | done b s' =>
      simp only [mem_supportWhen_bind_iff, mem_supportWhen_pure_iff] at hcm
      obtain ⟨c, hc, hc0⟩ := hcm
      cases hc0
      exact ⟨ReductionDsl.Comp.fixFits_eval_when hN hO hS B R.chDone hCh _ (ReductionDsl.Env.FixFits.cons' hMid (ReductionDsl.Env.FixFits.cons' (hA b) ReductionDsl.Env.FixFits.nil')) _ hc, rfl⟩
    | paused t c p s' k =>
      simp only [mem_supportWhen_pure_iff] at hcm
      cases hcm
      exact ⟨hMid.1, rfl⟩
  obtain ⟨hc0, rfl⟩ := hOut
  refine ⟨hc0, ?_, fun y _ hyF => ⟨?_, fun z hz => ?_⟩⟩
  · cases m with
    | done b s => exact ⟨hA b, hMid⟩
    | paused _ c p s _ => exact ⟨hMid.1, hMid.2.1, hMid.2.2.1⟩
  · cases m with
    | done _ _ => trivial
    | paused t _ p s k =>
      intro r hr
      have hres := ReductionDsl.Comp.fixFits_eval_when hN hO hS B R.resume hRes _
        (ReductionDsl.Env.FixFits.cons' hMid.2.2.1 (ReductionDsl.Env.FixFits.cons' hMid.2.1 (ReductionDsl.Env.FixFits.cons' hyF ReductionDsl.Env.FixFits.nil'))) r hr
      exact ⟨hres.1, hres.2, fun r2 hr2 => ⟨hA r2.1,
        runFuel_fixFits_when R.handlePost hN hO hS B hPost dflt (k (C.rdec t r.1))
          (hMid.2.2.2 _) fuel r.2 hres.2 r2 hr2⟩⟩
  · cases m with
    | done b s =>
      simp only [ReductionDsl.TwoStageCostedReduction.eval2, pure_bind] at hz
      exact ReductionDsl.Comp.fixFits_eval_when hN hO hS B R.finish hFin _ (ReductionDsl.Env.FixFits.cons' hMid (ReductionDsl.Env.FixFits.cons' (hA b) (ReductionDsl.Env.FixFits.cons' hyF ReductionDsl.Env.FixFits.nil'))) z hz
    | paused t _ p s k =>
      simp only [ReductionDsl.TwoStageCostedReduction.eval2, mem_supportWhen_bind_iff] at hz
      obtain ⟨⟨v, s₁⟩, hres, ⟨b, s₂⟩, hrun, hz⟩ := hz
      have hs₁ := (ReductionDsl.Comp.fixFits_eval_when hN hO hS B R.resume hRes _
        (ReductionDsl.Env.FixFits.cons' hMid.2.2.1 (ReductionDsl.Env.FixFits.cons' hMid.2.1 (ReductionDsl.Env.FixFits.cons' hyF ReductionDsl.Env.FixFits.nil'))) (v, s₁) hres).2
      have hs₂ := runFuel_fixFits_when R.handlePost hN hO hS B hPost dflt (k (C.rdec t v))
        (hMid.2.2.2 _) fuel s₁ hs₁ (b, s₂) hrun
      exact ReductionDsl.Comp.fixFits_eval_when hN hO hS B R.finish hFin _ (ReductionDsl.Env.FixFits.cons' hs₂ (ReductionDsl.Env.FixFits.cons' (hA b) (ReductionDsl.Env.FixFits.cons' hyF ReductionDsl.Env.FixFits.nil'))) z hz

end Runs

end Computational.Proofs.ReductionDsl.RunFixFits
