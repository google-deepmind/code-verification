/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV  -- proof-setup: allow-public-import

/-!
# Exact extra time against per-sort-width honest sites (`CompXBExactV`)

Untrusted. A variant of `CompXBExact.exactX_le_compSumRQ` with no `Env.Fits` / ceiling bookkeeping:
every charged site is bounded through a generic reach guard `R` alone.

* `exactX_le_compSumR`: if `R e ρ` bounds `exprExtra E e ρ ≤ w.e e`, and sampler / query extras by
  `w.s` / `w.q` at guarded operands, then `SitesOK A R cm ρ → exactX A E EC cm ρ ≤ compSum w cm`.
* **`exactX_le_honest_sites`**: an honest op table (`OpTableOKHonestOn E.opX P κop`, `κop ≤ κ`), a
  guard implying `ExprOps P e ∧ ExprCalls (CallFitsV Wb Wn Wl) e ρ`, and sampler / query caps
  against `SiteW.honestV κ Wb Wn Wl` give `exactX ≤ compSum (SiteW.honestV κ Wb Wn Wl) cm`.
* `exactX_le_honest_sites_split`: the same composed with `compSum_honestV_le`, i.e.
  `exactX ≤ κ * (cm.cost + compSum (SiteW.ioSitesV Wb Wn Wl) cm)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompXBExactV

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval gsupp AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX SitesOK exprExtra_eq_exprWork)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (CallFitsV exprWork_le_honestSitesV
  compSum_honestV_le SiteW.ioSitesV SiteW.honestV)
open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (OpTableOKHonestOn)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

local notation "loopX" => Computational.Proofs.WordRAM.Compile.ExprCompile.loopX

private theorem loopX_le {α : Type} (K M : Nat) (xs : List α) (f : α → Nat)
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

/-- **Guard-only bound on `exactX`.** No `Env.Fits` or ceiling premise: every charged expression,
sampler and query site is bounded under the reach guard `R` alone. -/
theorem exactX_le_compSumR (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) (w : SiteW O I)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hec : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      exprExtra E e ρ ≤ w.e e)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      EC.sampX s (e.eval ρ) ≤ w.s s)
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ →
      EC.queryX g (e.eval ρ) ≤ w.q g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      SitesOK A R cm ρ → exactX A E EC cm ρ ≤ compSum w cm := by
  intro Γ t cm
  induction cm with
  | ret e =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    exact hec e ρ hR
  | bind c k ihc ihk =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    refine Nat.add_le_add (ihc ρ hR.1) (csSup_le' ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact ihk _ (hR.2 x hx)
  | ite b c d ihc ihd =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    have hb := hec b ρ hR.1
    have hmax1 := le_max_left (compSum w c) (compSum w d)
    have hmax2 := le_max_right (compSum w c) (compSum w d)
    split
    · next hbt => have := ihc ρ (hR.2.1 hbt); omega
    · next hbf => have := ihd ρ (hR.2.2 (by simpa using hbf)); omega
  | caseOpt e n s ihn ihs =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    have he := hec e ρ hR.1
    obtain ⟨-, hR⟩ := hR
    have hmax1 := le_max_left (compSum w n) (compSum w s)
    have hmax2 := le_max_right (compSum w n) (compSum w s)
    revert hR
    cases e.eval ρ with
    | none => intro hR; have := ihn ρ hR; simp only [Option.elim]; omega
    | some v => intro hR; have := ihs (.cons v ρ) hR; simp only [Option.elim]; omega
  | caseSum e l r ihl ihr =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    have he := hec e ρ hR.1
    obtain ⟨-, hR⟩ := hR
    have hmax1 := le_max_left (compSum w l) (compSum w r)
    have hmax2 := le_max_right (compSum w l) (compSum w r)
    revert hR
    cases e.eval ρ with
    | inl a => intro hR; have := ihl (.cons a ρ) hR; simp only [Sum.elim]; omega
    | inr b => intro hR; have := ihr (.cons b ρ) hR; simp only [Sum.elim]; omega
  | sample s e =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    exact Nat.add_le_add (hec e ρ hR) (hsc s e ρ hR)
  | query g e =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    exact Nat.add_le_add (hec e ρ hR) (hqc g e ρ hR)
  | iter n e body ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    refine Nat.add_le_add (hec e ρ hR.1) (Nat.mul_le_mul_left n (csSup_le' ?_))
    rintro _ ⟨k, hk, a, ha, rfl⟩
    exact ih _ (hR.2 k hk a ha)
  | findM K l p ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    exact Nat.add_le_add (hec l ρ hR.1) (loopX_le K _ _ _ fun x hx => ih _ (hR.2 x hx))
  | anyM K l p ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    exact Nat.add_le_add (hec l ρ hR.1) (loopX_le K _ _ _ fun x hx => ih _ (hR.2 x hx))
  | mapM K l f ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    exact Nat.add_le_add (hec l ρ hR.1) (loopX_le K _ _ _ fun x hx => ih _ (hR.2 x hx))
  | consumeFirstM K l p mk ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    exact Nat.add_le_add (hec l ρ hR.1) (loopX_le K _ _ _ fun x hx =>
      Nat.add_le_add (ih _ (hR.2 x hx).1) (hec mk _ (hR.2 x hx).2))
  | foldM K l z f ih =>
    intro ρ hR
    simp only [SitesOK] at hR
    simp only [exactX, compSum]
    refine Nat.add_le_add (Nat.add_le_add (hec l ρ hR.1) (hec z ρ hR.2.1))
      (Nat.mul_le_mul_left K (csSup_le' ?_))
    rintro _ ⟨k, hk, x, hx, acc, ha, rfl⟩
    exact ih _ (hR.2.2 k hk x hx acc ha)

/-- **Honest per-sort-width bound on `exactX`.** With an honest op table on `P` at slope
`κop ≤ κ`, a reach guard implying that every op of the charged expression is in `P` and every
charged call is `CallFitsV Wb Wn Wl`, and sampler / query extras capped by the `honestV` weights at
guarded operands, the exact extra time is at most the static per-sort-width honest site sum. -/
theorem exactX_le_honest_sites (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {P : O.Op → Prop} {κop κ : Nat} (hop : OpTableOKHonestOn E.opX P κop) (hκ : κop ≤ κ)
    (Wb Wn Wl : Nat)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hR : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      ExprOps P e ∧ ExprCalls (CallFitsV Wb Wn Wl) e ρ)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      EC.sampX s (e.eval ρ) ≤ (SiteW.honestV (O := O) (I := I) κ Wb Wn Wl).s s)
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ →
      EC.queryX g (e.eval ρ) ≤ (SiteW.honestV (O := O) (I := I) κ Wb Wn Wl).q g)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) (hS : SitesOK A R cm ρ) :
    exactX A E EC cm ρ ≤ compSum (SiteW.honestV κ Wb Wn Wl) cm :=
  exactX_le_compSumR A E EC _ R
    (fun e ρ h => by
      rw [exprExtra_eq_exprWork]
      exact exprWork_le_honestSitesV hop hκ Wb Wn Wl e (hR e ρ h).1 ρ (hR e ρ h).2)
    hsc hqc cm ρ hS

/-- **Split form.** `exactX ≤ κ * (cm.cost + compSum (ioSitesV Wb Wn Wl) cm)`: the static I/O
part only charges operator sites (at `capWV Wb Wn Wl`) and sampler / query type caps at `ioCapV`;
nat, list-length, `take` and table sites cost nothing beyond `cm.cost`. -/
theorem exactX_le_honest_sites_split (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {P : O.Op → Prop} {κop κ : Nat} (hop : OpTableOKHonestOn E.opX P κop) (hκ : κop ≤ κ)
    (Wb Wn Wl : Nat)
    (R : ∀ {Γ : List (Ty S)} {t : Ty S}, Expr O Γ t → Env Γ → Prop)
    (hR : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ), R e ρ →
      ExprOps P e ∧ ExprCalls (CallFitsV Wb Wn Wl) e ρ)
    (hsc : ∀ s {Γ : List (Ty S)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ), R e ρ →
      EC.sampX s (e.eval ρ) ≤ (SiteW.honestV (O := O) (I := I) κ Wb Wn Wl).s s)
    (hqc : ∀ g {Γ : List (Ty S)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ), R e ρ →
      EC.queryX g (e.eval ρ) ≤ (SiteW.honestV (O := O) (I := I) κ Wb Wn Wl).q g)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) (hS : SitesOK A R cm ρ) :
    exactX A E EC cm ρ ≤
      κ * (cm.cost + compSum (SiteW.ioSitesV (O := O) (I := I) Wb Wn Wl) cm) :=
  (exactX_le_honest_sites A E EC hop hκ Wb Wn Wl R hR hsc hqc cm ρ hS).trans
    (compSum_honestV_le κ Wb Wn Wl cm)

end Computational.Proofs.WordRAM.Compile.CompXBExactV
