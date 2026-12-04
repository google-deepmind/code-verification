/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.RedHonest  -- proof-setup: allow-public-import

/-!
# Exact extra time and its honest reachable-state bound (`CompXBExact`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompXBExact

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum exprWork_le_honestSites SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (OpTableOKHonest)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (phaseWidth_le runWidth)
open Computational.Proofs.ReductionDsl.CostAlg.RunCalls (exprCalls_ioCapped)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface OpsSizeHonest SampSizeHonest SigIoCapSound
  Ty.fits_mono Env.fits_cons Env.fits_mono Expr.fits_eval Comp.nq)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireEval gsupp AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (Comp.fits_gsupp)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

local notation "loopX" => Computational.Proofs.WordRAM.Compile.ExprCompile.loopX

/-! ## 1. Exact extra time -/

/-- **Exact extra time** of `cm` at `ρ`. It follows `CompXB` constructor by constructor; at
`bind` / `iter` / `foldM` it takes the supremum over the guarded support. -/
@[expose] noncomputable def exactX (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ → Nat
  | _, _, .ret e, ρ => exprExtra E e ρ
  | _, _, .bind c k, ρ => exactX A E EC c ρ +
      sSup ((fun x => exactX A E EC k (.cons x ρ)) '' gsupp I A (wireEval c ρ))
  | _, _, .ite b c d, ρ =>
      exprExtra E b ρ + (if b.eval ρ then exactX A E EC c ρ else exactX A E EC d ρ)
  | _, _, .caseOpt e n s, ρ => exprExtra E e ρ +
      Option.elim (e.eval ρ) (exactX A E EC n ρ) (fun v => exactX A E EC s (.cons v ρ))
  | _, _, .caseSum e l r, ρ => exprExtra E e ρ +
      Sum.elim (fun a => exactX A E EC l (.cons a ρ)) (fun b => exactX A E EC r (.cons b ρ))
        (e.eval ρ)
  | _, _, .sample s e, ρ => exprExtra E e ρ + EC.sampX s (e.eval ρ)
  | _, _, .query g e, ρ => exprExtra E e ρ + EC.queryX g (e.eval ρ)
  | _, _, .iter n e body, ρ => exprExtra E e ρ + n * sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
      (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
        v = exactX A E EC body (.cons a ρ)}
  | _, _, .findM K l p, ρ =>
      exprExtra E l ρ + loopX K (l.eval ρ) (fun x => exactX A E EC p (.cons x ρ))
  | _, _, .anyM K l p, ρ =>
      exprExtra E l ρ + loopX K (l.eval ρ) (fun x => exactX A E EC p (.cons x ρ))
  | _, _, .mapM K l f, ρ =>
      exprExtra E l ρ + loopX K (l.eval ρ) (fun x => exactX A E EC f (.cons x ρ))
  | _, _, .consumeFirstM K l p mk, ρ => exprExtra E l ρ +
      loopX K (l.eval ρ) (fun x => exactX A E EC p (.cons x ρ) + exprExtra E mk (.cons x ρ))
  | _, _, .foldM K l z f, ρ => exprExtra E l ρ + exprExtra E z ρ + K * sSup {v | ∃ k < K,
      ∃ x ∈ (l.eval ρ).take K, ∃ acc ∈ gsupp I A (_root_.ReductionDsl.foldML
        (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
        v = exactX A E EC f (.cons x (.cons acc ρ))}

private theorem bdd_iter {α : Type} (n : Nat) (U : Nat → Set α) (g : α → Nat)
    (hU : ∀ k, (U k).Finite) : BddAbove {v | ∃ k < n, ∃ a ∈ U k, v = g a} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio n).biUnion fun k _ => (hU k).image g) |>.mono ?_
  rintro v ⟨k, hk, a, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk ⟨a, ha, rfl⟩

private theorem bdd_fold {α β : Type} (K : Nat) (L : List α) (U : Nat → Set β) (g : α → β → Nat)
    (hU : ∀ k, (U k).Finite) :
    BddAbove {v | ∃ k < K, ∃ x ∈ L, ∃ acc ∈ U k, v = g x acc} := by
  refine Set.Finite.bddAbove ((Set.finite_Iio K).biUnion fun k _ =>
    (List.finite_toSet L).biUnion fun x _ => (hU k).image (g x)) |>.mono ?_
  rintro v ⟨k, hk, x, hx, acc, ha, rfl⟩
  exact Set.mem_biUnion (x := k) hk (Set.mem_biUnion (x := x) hx ⟨acc, ha, rfl⟩)

theorem compXB_exactX (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hfin : GsuppFiniteAll I A) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), CompXB A E EC cm (exactX A E EC cm)
  | _, _, .ret e => .ret e _ fun _ => le_rfl
  | _, _, .bind c k =>
      .bind c k _ _ _ (compXB_exactX A E EC hfin c) (compXB_exactX A E EC hfin k) fun ρ =>
        ⟨Nat.le_add_right _ _, fun x hx => by
          simp only [exactX]
          exact Nat.add_le_add_left (le_csSup (((hfin _).image
            (fun x => exactX A E EC k (.cons x ρ))).bddAbove) ⟨x, hx, rfl⟩) _⟩
  | _, _, .ite b c d => .ite b c d _ _ _ (compXB_exactX A E EC hfin c) (compXB_exactX A E EC hfin d) fun _ => le_rfl
  | _, _, .caseOpt e n s => .caseOpt e n s _ _ _ (compXB_exactX A E EC hfin n) (compXB_exactX A E EC hfin s) fun _ => le_rfl
  | _, _, .caseSum e l r => .caseSum e l r _ _ _ (compXB_exactX A E EC hfin l) (compXB_exactX A E EC hfin r) fun _ => le_rfl
  | _, _, .sample s e => .sample s e _ fun _ => le_rfl
  | _, _, .query g e => .query g e _ fun _ => le_rfl
  | _, _, .iter n e body =>
      .iter n e body _ _ _ (compXB_exactX A E EC hfin body)
        (fun _ k hk a ha => le_csSup (bdd_iter n _ _ fun _ => hfin _) ⟨k, hk, a, ha, rfl⟩) fun _ => le_rfl
  | _, _, .findM K l p => .findM K l p _ _ (compXB_exactX A E EC hfin p) fun _ => le_rfl
  | _, _, .anyM K l p => .anyM K l p _ _ (compXB_exactX A E EC hfin p) fun _ => le_rfl
  | _, _, .mapM K l f => .mapM K l f _ _ (compXB_exactX A E EC hfin f) fun _ => le_rfl
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l p mk _ _ (compXB_exactX A E EC hfin p) fun _ => le_rfl
  | _, _, .foldM K l z f =>
      .foldM K l z f _ _ _ (compXB_exactX A E EC hfin f)
        (fun _ k hk x hx acc ha => le_csSup (bdd_fold K _ _ _ fun _ => hfin _) ⟨k, hk, x, hx, acc, ha, rfl⟩) fun _ => le_rfl

/-! ## 2. Reach guards -/

/-- **Reach guard at every expression site.** `SitesOK A R cm ρ` asks `R e ρ'` at each expression
site `e` of `cm` that `exactX` charges, at every environment `ρ'` it charges it in. With
`R := fun _ _ => True` it is trivial (`sitesOK_true`). -/
@[expose] def SitesOK (A : AnsPred I) (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ → Prop
  | _, _, .ret e, ρ => R e ρ
  | _, _, .bind c k, ρ =>
      SitesOK A R c ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), SitesOK A R k (.cons x ρ)
  | _, _, .ite b c d, ρ =>
      R b ρ ∧ (b.eval ρ = true → SitesOK A R c ρ) ∧ (b.eval ρ = false → SitesOK A R d ρ)
  | _, _, .caseOpt e n s, ρ =>
      R e ρ ∧ Option.elim (e.eval ρ) (SitesOK A R n ρ) (fun v => SitesOK A R s (.cons v ρ))
  | _, _, .caseSum e l r, ρ => R e ρ ∧
      Sum.elim (fun a => SitesOK A R l (.cons a ρ)) (fun b => SitesOK A R r (.cons b ρ)) (e.eval ρ)
  | _, _, .sample _ e, ρ => R e ρ
  | _, _, .query _ e, ρ => R e ρ
  | _, _, .iter n e body, ρ => R e ρ ∧ ∀ k < n, ∀ a ∈ gsupp I A
      (_root_.ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
        SitesOK A R body (.cons a ρ)
  | _, _, .findM K l p, ρ => R l ρ ∧ ∀ x ∈ (l.eval ρ).take K, SitesOK A R p (.cons x ρ)
  | _, _, .anyM K l p, ρ => R l ρ ∧ ∀ x ∈ (l.eval ρ).take K, SitesOK A R p (.cons x ρ)
  | _, _, .mapM K l f, ρ => R l ρ ∧ ∀ x ∈ (l.eval ρ).take K, SitesOK A R f (.cons x ρ)
  | _, _, .consumeFirstM K l p mk, ρ => R l ρ ∧
      ∀ x ∈ (l.eval ρ).take K, SitesOK A R p (.cons x ρ) ∧ R mk (.cons x ρ)
  | _, _, .foldM K l z f, ρ => R l ρ ∧ R z ρ ∧ ∀ k < K, ∀ x ∈ (l.eval ρ).take K,
      ∀ acc ∈ gsupp I A (_root_.ReductionDsl.foldML
        (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
        SitesOK A R f (.cons x (.cons acc ρ))

theorem sitesOK_true (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t)
    (ρ : Env Γ) : SitesOK A (fun _ _ => True) cm ρ := by
  induction cm with
  | ret _ | sample _ _ | query _ _ => trivial
  | bind _ _ ihc ihk => exact ⟨ihc ρ, fun _ _ => ihk _⟩
  | ite _ _ _ ihc ihd => exact ⟨trivial, fun _ => ihc ρ, fun _ => ihd ρ⟩
  | caseOpt e _ _ ihn ihs => exact ⟨trivial, by cases e.eval ρ <;> [exact ihn ρ; exact ihs _]⟩
  | caseSum e _ _ ihl ihr => exact ⟨trivial, by cases e.eval ρ <;> [exact ihl _; exact ihr _]⟩
  | iter _ _ _ ih => exact ⟨trivial, fun _ _ _ _ => ih _⟩
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact ⟨trivial, fun _ _ => ih _⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨trivial, fun _ _ => ⟨ih _, trivial⟩⟩
  | foldM _ _ _ _ ih => exact ⟨trivial, trivial, fun _ _ _ _ _ _ => ih _⟩

/-! ## 3. Reachable-state bound against a static site sum -/

private theorem sum_take_le {α : Type} (K M : Nat) (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs.take K, f x ≤ M) : loopX K xs f ≤ K * M := by
  have hsum : ∀ (ys : List α), (∀ x ∈ ys, f x ≤ M) → (ys.map f).sum ≤ ys.length * M := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have h1 := hys y (by simp)
      have h2 := ih fun x hx => hys x (by simp [hx])
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
  exact (hsum _ h).trans (Nat.mul_le_mul_right M (List.length_take_le K xs))

private theorem le_mul_of_pos {K m : Nat} (hK : 1 ≤ K) : m ≤ K * m := by
  calc m = 1 * m := (Nat.one_mul m).symm
    _ ≤ K * m := Nat.mul_le_mul_right m hK

private theorem iter_arith {B B₀ c b q aB n k : Nat} (hk : k + 1 ≤ n)
    (hB : B + (c + n * (b + 1) + 1) + n * q * aB ≤ B₀) :
    B + (c + k * (b + 1) + 1) + k * q * aB + b + q * aB ≤ B₀ := by
  have h1 : (k + 1) * (b + 1) ≤ n * (b + 1) := Nat.mul_le_mul_right _ hk
  have h2 : (k + 1) * q * aB ≤ n * q * aB := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
  simp only [Nat.succ_mul, Nat.add_mul] at h1 h2
  omega

private theorem take_pos {α : Type} {K : Nat} {l : List α} {x : α} (hx : x ∈ l.take K) :
    1 ≤ K := by
  rcases K with _ | K
  · simp at hx
  · omega

private theorem fits_of_mem_take {t : Ty S} {B K : Nat} {l : List t.denote} {x : t.denote}
    (hl : (Ty.list t).Fits B l) (hx : x ∈ l.take K) : t.Fits B x := by
  simp only [_root_.ReductionDsl.Ty.Fits] at hl
  exact hl.2 x (List.mem_of_mem_take hx)

/-- **Reach-guarded reachable-state bound on `exactX`.** Under `OpsSizeHonest`, `SampSizeHonest`,
an answer guard whose accepted answers fit `aB`, and `Env.Fits B ρ` with
`B + cm.cost + cm.nq * aB ≤ B₀`, `exactX cm ρ ≤ compSum w cm`, given: `w.e e` bounds `exprExtra` at
every environment fitting `B'` with `B' + e.cost ≤ B₀` (and reach guard `R e ρ`), and `w.s` / `w.q`
bound the sampler / query extras on operands fitting `B₀` at reached sites. -/
theorem exactX_le_compSumRQ (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (aB : Nat)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits aB y) {B₀ : Nat} (w : SiteW O I)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hec : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ∀ (B : Nat) (ρ : Env Γ), Env.Fits B ρ → B + e.cost ≤ B₀ → R e ρ → exprExtra E e ρ ≤ w.e e)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      (I.smp.sDom s).Fits B₀ (e.eval ρ) → EC.sampX s (e.eval ρ) ≤ w.s s)
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ →
      (I.dom g).Fits B₀ (e.eval ρ) → EC.queryX g (e.eval ρ) ≤ w.q g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      ∀ (B : Nat) (ρ : Env Γ), Env.Fits B ρ → SitesOK A R cm ρ → B + cm.cost + cm.nq * aB ≤ B₀ →
        exactX A E EC cm ρ ≤ compSum w cm := by
  intro Γ t cm
  induction cm with
  | ret e =>
    intro B ρ hρ hR hB
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    exact hec e B ρ hρ (by simp only [Comp.cost] at hB; omega) hR
  | bind c k ihc ihk =>
    intro B ρ hρ hR hB
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    have hc' : B + c.cost + c.nq * aB ≤ B₀ := by
      simp only [Comp.nq, Comp.cost, Comp.queries, Nat.add_mul] at hB ⊢; omega
    refine Nat.add_le_add (ihc B ρ hρ hR.1 hc') (csSup_le' ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hfx := Comp.fits_gsupp hO hS A aB hA c B ρ hρ x hx
    refine ihk (B + c.cost + c.nq * aB) _
      (Env.fits_cons hfx (Env.fits_mono (by omega) ρ hρ)) (hR.2 x hx) ?_
    simp only [Comp.nq, Comp.cost, Comp.queries, Nat.add_mul] at hB ⊢; omega
  | ite b c d ihc ihd =>
    intro B ρ hρ hR hB
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    have hb := hec b B ρ hρ (by simp only [Comp.cost] at hB; omega) hR.1
    have hcq := Nat.mul_le_mul_right aB (le_max_left c.nq d.nq)
    have hdq := Nat.mul_le_mul_right aB (le_max_right c.nq d.nq)
    have hcc := le_max_left c.cost d.cost
    have hdc := le_max_right c.cost d.cost
    have hmax1 := le_max_left (compSum w c) (compSum w d)
    have hmax2 := le_max_right (compSum w c) (compSum w d)
    simp only [Comp.nq, Comp.cost, Comp.queries] at hB hcq hdq
    split
    · next hbt =>
      have := ihc B ρ hρ (hR.2.1 hbt) (by simp only [Comp.nq]; omega); omega
    · next hbf =>
      have := ihd B ρ hρ (hR.2.2 (by simpa using hbf)) (by simp only [Comp.nq]; omega)
      omega
  | caseOpt e n s ihn ihs =>
    intro B ρ hρ hR hB
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    have he := hec e B ρ hρ (by simp only [Comp.cost] at hB; omega) hR.1
    obtain ⟨-, hR⟩ := hR
    have hfe := Expr.fits_eval hO e B ρ hρ
    have hnq := Nat.mul_le_mul_right aB (le_max_left n.nq s.nq)
    have hsq := Nat.mul_le_mul_right aB (le_max_right n.nq s.nq)
    have hnc := le_max_left n.cost s.cost
    have hsc' := le_max_right n.cost s.cost
    have hmax1 := le_max_left (compSum w n) (compSum w s)
    have hmax2 := le_max_right (compSum w n) (compSum w s)
    simp only [Comp.nq, Comp.cost, Comp.queries] at hB hnq hsq
    revert hR hfe
    cases e.eval ρ with
    | none =>
      intro hR _
      have := ihn B ρ hρ hR (by simp only [Comp.nq]; omega)
      simp only [Option.elim]; omega
    | some v =>
      intro hR hfv
      have := ihs (B + e.cost) (.cons v ρ)
        (Env.fits_cons hfv (Env.fits_mono (by omega) ρ hρ)) hR (by simp only [Comp.nq]; omega)
      simp only [Option.elim]; omega
  | caseSum e l r ihl ihr =>
    intro B ρ hρ hR hB
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    have he := hec e B ρ hρ (by simp only [Comp.cost] at hB; omega) hR.1
    obtain ⟨-, hR⟩ := hR
    have hfe := Expr.fits_eval hO e B ρ hρ
    have hlq := Nat.mul_le_mul_right aB (le_max_left l.nq r.nq)
    have hrq := Nat.mul_le_mul_right aB (le_max_right l.nq r.nq)
    have hlc := le_max_left l.cost r.cost
    have hrc := le_max_right l.cost r.cost
    have hmax1 := le_max_left (compSum w l) (compSum w r)
    have hmax2 := le_max_right (compSum w l) (compSum w r)
    simp only [Comp.nq, Comp.cost, Comp.queries] at hB hlq hrq
    revert hR hfe
    cases e.eval ρ with
    | inl a =>
      intro hR hfa
      have := ihl (B + e.cost) (.cons a ρ)
        (Env.fits_cons hfa (Env.fits_mono (by omega) ρ hρ)) hR (by simp only [Comp.nq]; omega)
      simp only [Sum.elim]; omega
    | inr b =>
      intro hR hfb
      have := ihr (B + e.cost) (.cons b ρ)
        (Env.fits_cons hfb (Env.fits_mono (by omega) ρ hρ)) hR (by simp only [Comp.nq]; omega)
      simp only [Sum.elim]; omega
  | sample s e =>
    intro B ρ hρ hR hB
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    simp only [Comp.cost] at hB
    have he := hec e B ρ hρ (by omega) hR
    have hs := hsc s e ρ hR (Ty.fits_mono (by omega) _ _ (Expr.fits_eval hO e B ρ hρ))
    omega
  | query g e =>
    intro B ρ hρ hR hB
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    simp only [Comp.cost] at hB
    have he := hec e B ρ hρ (by omega) hR
    have hg := hqc g e ρ hR (Ty.fits_mono (by omega) _ _ (Expr.fits_eval hO e B ρ hρ))
    omega
  | iter n e body ih =>
    intro B ρ hρ hR hB
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    have he := hec e B ρ hρ (by simp only [Comp.cost] at hB; omega) hR.1
    obtain ⟨-, hR⟩ := hR
    refine Nat.add_le_add he (Nat.mul_le_mul_left n (csSup_le' ?_))
    rintro _ ⟨k, hk, a, ha, rfl⟩
    have hfa := Comp.fits_gsupp hO hS A aB hA (.iter k e body) B ρ hρ a ha
    refine ih _ _ (Env.fits_cons hfa (Env.fits_mono (by omega) ρ hρ)) (hR k hk a ha) ?_
    simp only [Comp.nq, Comp.cost, Comp.queries] at hB ⊢
    rw [Nat.mul_assoc] at hB ⊢
    have := iter_arith (q := body.queries (fun _ => 1) (fun _ => 1) * aB) (aB := 1) hk
      (by simpa only [Nat.mul_one, Nat.mul_assoc] using hB)
    simp only [Nat.mul_one] at this
    omega
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    intro B ρ hρ hR hB; simp only [SitesOK] at hR; simp only [exactX, compSum]
    refine Nat.add_le_add (hec l B ρ hρ (by simp only [Comp.cost] at hB; omega) hR.1)
      (sum_take_le K _ _ _ fun x hx => ?_)
    have hK := take_pos hx
    refine ih (B + l.cost) _ (Env.fits_cons (fits_of_mem_take (Expr.fits_eval hO l B ρ hρ) hx)
      (Env.fits_mono (by omega) ρ hρ)) (hR.2 x hx) ?_
    have h1 := le_mul_of_pos (m := p.cost + 1) hK; have h2 := le_mul_of_pos (m := p.nq * aB) hK
    simp only [Comp.nq, Comp.cost, Comp.queries, Nat.mul_assoc] at hB h2 ⊢; omega
  | consumeFirstM K l p mk ih =>
    intro B ρ hρ hR hB
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    have hl := hec l B ρ hρ (by simp only [Comp.cost] at hB; omega) hR.1
    refine Nat.add_le_add hl (sum_take_le K _ _ _ fun x hx => ?_)
    have hK := take_pos hx
    have hfx := fits_of_mem_take (Expr.fits_eval hO l B ρ hρ) hx
    have hρx : Env.Fits (B + l.cost) (.cons x ρ) :=
      Env.fits_cons hfx (Env.fits_mono (by omega) ρ hρ)
    have h1 := le_mul_of_pos (m := p.cost + mk.cost + 1) hK
    have h2 := le_mul_of_pos (m := p.nq * aB) hK
    simp only [Comp.nq, Comp.cost, Comp.queries, Nat.mul_assoc] at hB h2
    have hp := ih (B + l.cost) _ hρx (hR.2 x hx).1 (by simp only [Comp.nq]; omega)
    have hm := hec mk (B + l.cost) _ hρx (by omega) (hR.2 x hx).2
    omega
  | foldM K l z f ih =>
    intro B ρ hρ hR hB
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    have hl := hec l B ρ hρ (by simp only [Comp.cost] at hB; omega) hR.1
    have hz := hec z B ρ hρ (by simp only [Comp.cost] at hB; omega) hR.2.1
    refine Nat.add_le_add (Nat.add_le_add hl hz) (Nat.mul_le_mul_left K (csSup_le' ?_))
    rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
    have hfx := fits_of_mem_take (Expr.fits_eval hO l B ρ hρ) hx
    have hfa := Comp.fits_gsupp hO hS A aB hA (.foldM k l z f) B ρ hρ acc ha
    have hB' : B + (l.cost + z.cost + k * (f.cost + 1) + 1) + k * f.nq * aB + f.cost
        + f.nq * aB ≤ B₀ := by
      simp only [Comp.nq, Comp.cost, Comp.queries] at hB ⊢
      rw [Nat.mul_assoc] at hB ⊢
      have := iter_arith (c := l.cost + z.cost) (q := f.queries (fun _ => 1) (fun _ => 1) * aB)
        (aB := 1) hk (by simpa only [Nat.mul_one, Nat.mul_assoc] using hB)
      simp only [Nat.mul_one] at this
      omega
    simp only [Comp.nq, Comp.cost, Comp.queries] at hfa hB'
    refine ih (B + (l.cost + z.cost + k * (f.cost + 1) + 1) +
      k * f.queries (fun _ => 1) (fun _ => 1) * aB) _
      (Env.fits_cons (Ty.fits_mono (by omega) _ _ hfx)
        (Env.fits_cons hfa (Env.fits_mono (by omega) ρ hρ))) (hR.2.2 k hk x hx acc ha) ?_
    simp only [Comp.nq]; omega

/-- **Reachable-state bound on `exactX`** (no reach guard): `exactX_le_compSumRQ` at
`R := True`, with operand-only sampler / query caps. -/
theorem exactX_le_compSum (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (aB : Nat)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits aB y) {B₀ : Nat} (w : SiteW O I)
    (hec : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      ∀ (B : Nat) (ρ : Env Γ), Env.Fits B ρ → B + e.cost ≤ B₀ → exprExtra E e ρ ≤ w.e e)
    (hsc : ∀ s x, (I.smp.sDom s).Fits B₀ x → EC.sampX s x ≤ w.s s)
    (hqc : ∀ g x, (I.dom g).Fits B₀ x → EC.queryX g x ≤ w.q g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      ∀ (B : Nat) (ρ : Env Γ), Env.Fits B ρ → B + cm.cost + cm.nq * aB ≤ B₀ →
        exactX A E EC cm ρ ≤ compSum w cm :=
  fun cm B ρ hρ hB =>
    exactX_le_compSumRQ A E EC hO hS aB hA w (fun _ _ => True)
      (fun e B ρ hρ hB _ => hec e B ρ hρ hB) (fun s _ e ρ _ hf => hsc s (e.eval ρ) hf)
      (fun g _ e ρ _ hf => hqc g (e.eval ρ) hf) cm B ρ hρ (sitesOK_true A cm ρ) hB

/-! ## 4. Honest site weights -/

section Honest

private theorem foldrX_eq {α β : Type} (f : α → β → β) (g : α → β → Nat) :
    ∀ (l : List α) (z : β),
      Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX f g l z =
        Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX f g l z
  | [], _ => rfl
  | x :: xs, z => by
    simp only [Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX,
      Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX, foldrX_eq f g xs z]

/-- `exprExtra E` is CostAlg's `exprWork` at `opX := E.opX` (same recursion). -/
theorem exprExtra_eq_exprWork (E : ExtCode O) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ ρ : Env Γ, exprExtra E e ρ = exprWork E.opX e ρ := by
  induction e <;> intro ρ <;>
    simp only [exprExtra, exprWork, Computational.Proofs.WordRAM.Compile.ExprCompile.loopX,
      Computational.Proofs.ReductionDsl.CostAlg.Work.loopX, foldrX_eq, *]

theorem exprOps_true {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps (fun _ => True) e := by
  induction e <;> simp_all only [Computational.Proofs.ReductionDsl.CostAlg.Work.ExprOps, and_self]

/-- **Honest reachable-state bound on `exactX`.** With an honest op table
(`E.opX o x ≤ κop * O.honestCost o x`, `κop ≤ κ`) and sampler / query extras capped by the honest
sampler / query weights at width `W`, on every reachable state (`Env.Fits B ρ`,
`B + cm.cost + cm.nq * aB ≤ W`) the exact extra time is at most the honest static site sum. -/
theorem exactX_le_honest (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hSig : SigIoCapSound S) (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (aB : Nat)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits aB y) {κop κ : Nat}
    (hop : OpTableOKHonest E.opX κop) (hκ : κop ≤ κ) (W : Nat)
    (hsc : ∀ s x, (I.smp.sDom s).Fits W x → EC.sampX s x ≤ (SiteW.honest (O := O) (I := I) κ W).s s)
    (hqc : ∀ g x, (I.dom g).Fits W x → EC.queryX g x ≤ (SiteW.honest (O := O) (I := I) κ W).q g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      ∀ (B : Nat) (ρ : Env Γ), Env.Fits B ρ → B + cm.cost + cm.nq * aB ≤ W →
        exactX A E EC cm ρ ≤ compSum (SiteW.honest κ W) cm :=
  exactX_le_compSum A E EC hO hS aB hA (SiteW.honest κ W)
    (fun e B ρ hρ hB => by
      rw [exprExtra_eq_exprWork]
      exact exprWork_le_honestSites hop hκ W e (exprOps_true e) ρ
        (exprCalls_ioCapped hSig hO e hB ρ hρ))
    hsc hqc

/-- **Honest bound at the run width.** For an environment fitting `W0 ≤ runWidth c q aB` and a
computation with `cm.cost ≤ c`, `cm.nq ≤ c`, the exact extra time is at most the honest static site
sum at the doubled run width `W₂ = runWidth c q (2 * aB + 1)` (CostAlg's
`redSum_le_timeBudget_run` width). -/
theorem exactX_le_honest_run (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hSig : SigIoCapSound S) (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (aB : Nat)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits aB y) {κop κ : Nat}
    (hop : OpTableOKHonest E.opX κop) (hκ : κop ≤ κ) (c q : Nat)
    (hsc : ∀ s x, (I.smp.sDom s).Fits (runWidth c q (2 * aB + 1)) x →
      EC.sampX s x ≤ (SiteW.honest (O := O) (I := I) κ (runWidth c q (2 * aB + 1))).s s)
    (hqc : ∀ g x, (I.dom g).Fits (runWidth c q (2 * aB + 1)) x →
      EC.queryX g x ≤ (SiteW.honest (O := O) (I := I) κ (runWidth c q (2 * aB + 1))).q g)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (hc : cm.cost ≤ c) (hn : cm.nq ≤ c)
    {W0 : Nat} (hW0 : W0 ≤ runWidth c q aB) (ρ : Env Γ) (hρ : Env.Fits W0 ρ) :
    exactX A E EC cm ρ ≤ compSum (SiteW.honest κ (runWidth c q (2 * aB + 1))) cm :=
  exactX_le_honest A E EC hSig hO hS aB hA hop hκ _ hsc hqc cm W0 ρ hρ
    (phaseWidth_le hW0 hc hn)

/-- **Closed form.** `exactX ≤ κ * (cm.cost + cm.ioCharge W₂)` at `W₂ = runWidth c q (2 * aB + 1)`
(`exactX_le_honest_run` composed with `CostAlg.compSum_honest_le`). -/
theorem exactX_le_kappa_run (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hSig : SigIoCapSound S) (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (aB : Nat)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits aB y) {κop κ : Nat}
    (hop : OpTableOKHonest E.opX κop) (hκ : κop ≤ κ) (c q : Nat)
    (hsc : ∀ s x, (I.smp.sDom s).Fits (runWidth c q (2 * aB + 1)) x →
      EC.sampX s x ≤ (SiteW.honest (O := O) (I := I) κ (runWidth c q (2 * aB + 1))).s s)
    (hqc : ∀ g x, (I.dom g).Fits (runWidth c q (2 * aB + 1)) x →
      EC.queryX g x ≤ (SiteW.honest (O := O) (I := I) κ (runWidth c q (2 * aB + 1))).q g)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (hc : cm.cost ≤ c) (hn : cm.nq ≤ c)
    {W0 : Nat} (hW0 : W0 ≤ runWidth c q aB) (ρ : Env Γ) (hρ : Env.Fits W0 ρ) :
    exactX A E EC cm ρ ≤ κ * (cm.cost + cm.ioCharge (runWidth c q (2 * aB + 1))) :=
  (exactX_le_honest_run A E EC hSig hO hS aB hA hop hκ c q hsc hqc cm hc hn hW0 ρ hρ).trans
    (Computational.Proofs.ReductionDsl.CostAlg.CompSites.compSum_honest_le κ _ cm)

end Honest

end Computational.Proofs.WordRAM.Compile.CompXBExact
