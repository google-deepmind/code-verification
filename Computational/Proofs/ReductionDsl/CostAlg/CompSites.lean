/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostAlg.IoWork  -- proof-setup: allow-public-import

/-!
# G3 (Comp / reduction level): static per-site work against `totalCost + ioTotal`

Untrusted and core-generic: no compiler is referenced. A Word-RAM compiler with **static**
per-phase extra-time certificates (transducer fuels are per-phase constants) consumes, for each
phase program `c`, a static number `compSum w c`. That number sums per-site weights `w` over `c`,
following the recursion of `Comp.cost` / `Comp.ioCharge`: `max` on branches and `n`/`K` times on
loops.

* `compSum_ioSites`: at the static I/O-cap weights, `compSum` is exactly `c.ioCharge W`.
* `compSum_costSites_le`: at the step-cost weights, `compSum ≤ c.cost`.
* `compSum_mono`, `compSum_add_le`, `compSum_smul`: monotone, subadditive and homogeneous in `w`.
* `compSum_honest_le`: honest weights `κ • (costSites + ioSites W)` give
  `compSum ≤ κ * (c.cost + c.ioCharge W)`.
* `exprWork_le_honestSites`: links the expression sites to G3's `exprWork_le_honest_static`. On
  every environment whose charged calls are `IoCapped W` (the B2/G2 run-fit obligation), the
  dynamic expression work is at most the honest site weight.
* `redSum` / **`redSum_honest_le`**: the reduction-level sum (init + `q` handled queries + finish,
  with per-query forwarding and codec weights) is at most `κ * (totalCost q + ioTotal q W)`. Under
  the headline `totalCost q + ioTotal q W ≤ timeBudget c W` it is at most `κ * timeBudget c W`
  (`redSum_le_timeBudget`).
-/
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty timeBudget)

public section

namespace Computational.Proofs.ReductionDsl.CostAlg.CompSites

open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls exprWork_le_honest_static IoCapped)
open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (OpTableOKHonestOn)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork)

set_option autoImplicit false

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction timeBudget)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Static per-site weights: expression sites, sampler sites, query sites. -/
structure SiteW (O : Ops S) (I : Iface S T) where
  e : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  s : I.smp.Samp → ℕ
  q : I.Tag → ℕ

namespace SiteW

/-- Step-cost weights (`Expr.cost`, `sCost`, `qCost`). -/
@[expose] def costSites : SiteW O I := ⟨fun e => e.cost, I.smp.sCost, I.qCost⟩

/-- Static I/O-cap weights at width `W` (`Expr.ioCharge W` and the sampler/query type caps). -/
@[expose] def ioSites (W : ℕ) : SiteW O I :=
  ⟨fun e => e.ioCharge W, fun s => (I.smp.sDom s).ioCap W + (I.smp.sTy s).ioCap W,
    fun g => (I.dom g).ioCap W + (I.cod g).ioCap W⟩

theorem costSites_e {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (costSites : SiteW O I).e e = e.cost := rfl
theorem costSites_s (x : I.smp.Samp) : (costSites : SiteW O I).s x = I.smp.sCost x := rfl
theorem costSites_q (g : I.Tag) : (costSites : SiteW O I).q g = I.qCost g := rfl

@[expose] def add (w₁ w₂ : SiteW O I) : SiteW O I :=
  ⟨fun e => w₁.e e + w₂.e e, fun s => w₁.s s + w₂.s s, fun g => w₁.q g + w₂.q g⟩

@[expose] def smul (κ : ℕ) (w : SiteW O I) : SiteW O I := ⟨fun e => κ * w.e e, fun s => κ * w.s s, fun g => κ * w.q g⟩

/-- Honest site weights at slope `κ` and width `W`. -/
@[expose] def honest (κ W : ℕ) : SiteW O I := smul κ (add costSites (ioSites W))

section rflLemmas
variable (w₁ w₂ w : SiteW O I) (κ : ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
  (x : I.smp.Samp) (g : I.Tag)
theorem add_e : (add w₁ w₂).e e = w₁.e e + w₂.e e := rfl
theorem add_s : (add w₁ w₂).s x = w₁.s x + w₂.s x := rfl
theorem add_q : (add w₁ w₂).q g = w₁.q g + w₂.q g := rfl
theorem smul_e : (smul κ w).e e = κ * w.e e := rfl
theorem smul_s : (smul κ w).s x = κ * w.s x := rfl
theorem smul_q : (smul κ w).q g = κ * w.q g := rfl
end rflLemmas

end SiteW

/-- Every expression site of `c` satisfies `Pe`. -/
@[expose] def CompExprs (Pe : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret e => Pe e
  | _, _, .bind c k => CompExprs Pe c ∧ CompExprs Pe k
  | _, _, .ite b c d => Pe b ∧ CompExprs Pe c ∧ CompExprs Pe d
  | _, _, .caseOpt e n s => Pe e ∧ CompExprs Pe n ∧ CompExprs Pe s
  | _, _, .caseSum e l r => Pe e ∧ CompExprs Pe l ∧ CompExprs Pe r
  | _, _, .sample _ e => Pe e
  | _, _, .query _ e => Pe e
  | _, _, .iter _ e body => Pe e ∧ CompExprs Pe body
  | _, _, .findM _ l p => Pe l ∧ CompExprs Pe p
  | _, _, .anyM _ l p => Pe l ∧ CompExprs Pe p
  | _, _, .mapM _ l f => Pe l ∧ CompExprs Pe f
  | _, _, .consumeFirstM _ l p mk => Pe l ∧ CompExprs Pe p ∧ Pe mk
  | _, _, .foldM _ l z f => Pe l ∧ Pe z ∧ CompExprs Pe f

/-- Static per-site sum over `c` (shape of `Comp.cost` / `Comp.ioCharge`). -/
@[expose] def compSum (w : SiteW O I) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => w.e e
  | _, _, .bind c k => compSum w c + compSum w k
  | _, _, .ite b c d => w.e b + max (compSum w c) (compSum w d)
  | _, _, .caseOpt e n s => w.e e + max (compSum w n) (compSum w s)
  | _, _, .caseSum e l r => w.e e + max (compSum w l) (compSum w r)
  | _, _, .sample s e => w.e e + w.s s
  | _, _, .query g e => w.e e + w.q g
  | _, _, .iter n e body => w.e e + n * compSum w body
  | _, _, .findM K l p => w.e l + K * compSum w p
  | _, _, .anyM K l p => w.e l + K * compSum w p
  | _, _, .mapM K l f => w.e l + K * compSum w f
  | _, _, .consumeFirstM K l p mk => w.e l + K * (compSum w p + w.e mk)
  | _, _, .foldM K l z f => w.e l + w.e z + K * compSum w f

/-- At the static I/O-cap weights, `compSum` is exactly the trusted `Comp.ioCharge W`. -/
theorem compSum_ioSites (W : ℕ) : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
    compSum (SiteW.ioSites W) c = c.ioCharge W
  | _, _, .ret _ => rfl
  | _, _, .bind c k => by
      simp only [compSum, ReductionDsl.Comp.ioCharge, compSum_ioSites W c, compSum_ioSites W k]
  | _, _, .ite _ c d => by
      simp only [compSum, ReductionDsl.Comp.ioCharge, compSum_ioSites W c, compSum_ioSites W d]; rfl
  | _, _, .caseOpt _ n s => by
      simp only [compSum, ReductionDsl.Comp.ioCharge, compSum_ioSites W n, compSum_ioSites W s]; rfl
  | _, _, .caseSum _ l r => by
      simp only [compSum, ReductionDsl.Comp.ioCharge, compSum_ioSites W l, compSum_ioSites W r]; rfl
  | _, _, .sample _ _ => by simp only [compSum, ReductionDsl.Comp.ioCharge, SiteW.ioSites]; omega
  | _, _, .query _ _ => by simp only [compSum, ReductionDsl.Comp.ioCharge, SiteW.ioSites]; omega
  | _, _, .iter _ _ body => by
      simp only [compSum, ReductionDsl.Comp.ioCharge, compSum_ioSites W body]; rfl
  | _, _, .findM _ _ p => by simp only [compSum, ReductionDsl.Comp.ioCharge, compSum_ioSites W p]; rfl
  | _, _, .anyM _ _ p => by simp only [compSum, ReductionDsl.Comp.ioCharge, compSum_ioSites W p]; rfl
  | _, _, .mapM _ _ f => by simp only [compSum, ReductionDsl.Comp.ioCharge, compSum_ioSites W f]; rfl
  | _, _, .consumeFirstM _ _ p _ => by
      simp only [compSum, ReductionDsl.Comp.ioCharge, compSum_ioSites W p]; rfl
  | _, _, .foldM _ _ _ f => by simp only [compSum, ReductionDsl.Comp.ioCharge, compSum_ioSites W f]; rfl

/-- At the step-cost weights, `compSum` is at most the trusted `Comp.cost`. -/
theorem compSum_costSites_le : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
    compSum SiteW.costSites c ≤ c.cost
  | _, _, .ret _ => by simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e]; omega
  | _, _, .bind c k => by
      have := compSum_costSites_le c; have := compSum_costSites_le k
      simp only [compSum, ReductionDsl.Comp.cost]; omega
  | _, _, .ite _ c d => by
      have := compSum_costSites_le c; have := compSum_costSites_le d
      simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e]; omega
  | _, _, .caseOpt _ n s => by
      have := compSum_costSites_le n; have := compSum_costSites_le s
      simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e]; omega
  | _, _, .caseSum _ l r => by
      have := compSum_costSites_le l; have := compSum_costSites_le r
      simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e]; omega
  | _, _, .sample _ _ => by simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e, SiteW.costSites_s]; omega
  | _, _, .query _ _ => by simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e, SiteW.costSites_q]; omega
  | _, _, .iter n _ body => by
      have h : n * compSum SiteW.costSites body ≤ n * (body.cost + 1) :=
        Nat.mul_le_mul_left n (le_trans (compSum_costSites_le body) (Nat.le_add_right _ 1))
      simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e]; omega
  | _, _, .findM K _ p | _, _, .anyM K _ p | _, _, .mapM K _ p => by
      have h : K * compSum SiteW.costSites p ≤ K * (p.cost + 1) :=
        Nat.mul_le_mul_left K (le_trans (compSum_costSites_le p) (Nat.le_add_right _ 1))
      simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e]; omega
  | _, _, .consumeFirstM K _ p mk => by
      have hp := compSum_costSites_le p
      have h : K * (compSum SiteW.costSites p + mk.cost) ≤ K * (p.cost + mk.cost + 1) :=
        Nat.mul_le_mul_left K (by omega)
      simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e]; omega
  | _, _, .foldM K _ _ f => by
      have h : K * compSum SiteW.costSites f ≤ K * (f.cost + 1) :=
        Nat.mul_le_mul_left K (le_trans (compSum_costSites_le f) (Nat.le_add_right _ 1))
      simp only [compSum, ReductionDsl.Comp.cost, SiteW.costSites_e]; omega

/-- Monotonicity in the weights (expression weights compared only on `c`'s sites). -/
theorem compSum_mono {w w' : SiteW O I} (hs : ∀ s, w.s s ≤ w'.s s) (hq : ∀ g, w.q g ≤ w'.q g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      CompExprs (fun e => w.e e ≤ w'.e e) c → compSum w c ≤ compSum w' c
  | _, _, .ret _, h => h
  | _, _, .bind c k, h => by
      have := compSum_mono hs hq c h.1; have := compSum_mono hs hq k h.2
      simp only [compSum]; omega
  | _, _, .ite _ c d, h => by
      have := compSum_mono hs hq c h.2.1; have := compSum_mono hs hq d h.2.2; have := h.1
      simp only [compSum]; omega
  | _, _, .caseOpt _ n s, h => by
      have := compSum_mono hs hq n h.2.1; have := compSum_mono hs hq s h.2.2; have := h.1
      simp only [compSum]; omega
  | _, _, .caseSum _ l r, h => by
      have := compSum_mono hs hq l h.2.1; have := compSum_mono hs hq r h.2.2; have := h.1
      simp only [compSum]; omega
  | _, _, .sample s e, h => by
      have := hs s; have h' : w.e e ≤ w'.e e := h
      simp only [compSum]; omega
  | _, _, .query g e, h => by
      have := hq g; have h' : w.e e ≤ w'.e e := h
      simp only [compSum]; omega
  | _, _, .iter n _ body, h => by
      have := Nat.mul_le_mul_left n (compSum_mono hs hq body h.2); have := h.1
      simp only [compSum]; omega
  | _, _, .findM K _ p, h | _, _, .anyM K _ p, h | _, _, .mapM K _ p, h => by
      have := Nat.mul_le_mul_left K (compSum_mono hs hq p h.2); have := h.1
      simp only [compSum]; omega
  | _, _, .consumeFirstM K _ p _, h => by
      have := Nat.mul_le_mul_left K (Nat.add_le_add (compSum_mono hs hq p h.2.1) h.2.2)
      have := h.1
      simp only [compSum]; omega
  | _, _, .foldM K _ _ f, h => by
      have := Nat.mul_le_mul_left K (compSum_mono hs hq f h.2.2); have := h.1; have := h.2.1
      simp only [compSum]; omega

private theorem mul_max_eq (k a b : ℕ) : k * max a b = max (k * a) (k * b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left k h)]
  · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left k h)]

theorem compSum_add_le (w₁ w₂ : SiteW O I) : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
    compSum (SiteW.add w₁ w₂) c ≤ compSum w₁ c + compSum w₂ c
  | _, _, .ret _ => le_rfl
  | _, _, .bind c k => by
      have := compSum_add_le w₁ w₂ c; have := compSum_add_le w₁ w₂ k
      simp only [compSum]; omega
  | _, _, .ite _ c d => by
      have := compSum_add_le w₁ w₂ c; have := compSum_add_le w₁ w₂ d
      simp only [compSum, SiteW.add_e]; omega
  | _, _, .caseOpt _ n s => by
      have := compSum_add_le w₁ w₂ n; have := compSum_add_le w₁ w₂ s
      simp only [compSum, SiteW.add_e]; omega
  | _, _, .caseSum _ l r => by
      have := compSum_add_le w₁ w₂ l; have := compSum_add_le w₁ w₂ r
      simp only [compSum, SiteW.add_e]; omega
  | _, _, .sample _ _ => by simp only [compSum, SiteW.add_e, SiteW.add_s]; omega
  | _, _, .query _ _ => by simp only [compSum, SiteW.add_e, SiteW.add_q]; omega
  | _, _, .iter n _ body => by
      have h := Nat.mul_le_mul_left n (compSum_add_le w₁ w₂ body)
      rw [Nat.mul_add] at h
      simp only [compSum, SiteW.add_e]; omega
  | _, _, .findM K _ p | _, _, .anyM K _ p | _, _, .mapM K _ p => by
      have h := Nat.mul_le_mul_left K (compSum_add_le w₁ w₂ p)
      rw [Nat.mul_add] at h
      simp only [compSum, SiteW.add_e]; omega
  | _, _, .consumeFirstM K _ p mk => by
      have h := Nat.mul_le_mul_left K
        (Nat.add_le_add_right (compSum_add_le w₁ w₂ p) ((SiteW.add w₁ w₂).e mk))
      simp only [SiteW.add_e, Nat.mul_add] at h
      simp only [compSum, SiteW.add_e, Nat.mul_add]; omega
  | _, _, .foldM K _ _ f => by
      have h := Nat.mul_le_mul_left K (compSum_add_le w₁ w₂ f)
      rw [Nat.mul_add] at h
      simp only [compSum, SiteW.add_e]; omega

theorem compSum_smul (κ : ℕ) (w : SiteW O I) : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
    compSum (SiteW.smul κ w) c = κ * compSum w c
  | _, _, .ret _ => rfl
  | _, _, .bind c k => by
      simp only [compSum, compSum_smul κ w c, compSum_smul κ w k, Nat.mul_add]
  | _, _, .ite _ c d => by
      simp only [compSum, SiteW.smul_e, compSum_smul κ w c, compSum_smul κ w d, Nat.mul_add,
        mul_max_eq]
  | _, _, .caseOpt _ n s => by
      simp only [compSum, SiteW.smul_e, compSum_smul κ w n, compSum_smul κ w s, Nat.mul_add,
        mul_max_eq]
  | _, _, .caseSum _ l r => by
      simp only [compSum, SiteW.smul_e, compSum_smul κ w l, compSum_smul κ w r, Nat.mul_add,
        mul_max_eq]
  | _, _, .sample _ _ => by simp only [compSum, SiteW.smul_e, SiteW.smul_s, Nat.mul_add]
  | _, _, .query _ _ => by simp only [compSum, SiteW.smul_e, SiteW.smul_q, Nat.mul_add]
  | _, _, .iter n _ body => by
      simp only [compSum, SiteW.smul_e, compSum_smul κ w body, Nat.mul_add, Nat.mul_left_comm n κ]
  | _, _, .findM K _ p | _, _, .anyM K _ p | _, _, .mapM K _ p => by
      simp only [compSum, SiteW.smul_e, compSum_smul κ w p, Nat.mul_add, Nat.mul_left_comm K κ]
  | _, _, .consumeFirstM K _ p _ => by
      simp only [compSum, SiteW.smul_e, compSum_smul κ w p, Nat.mul_add, Nat.mul_left_comm K κ]
  | _, _, .foldM K _ _ f => by
      simp only [compSum, SiteW.smul_e, compSum_smul κ w f, Nat.mul_add, Nat.mul_left_comm K κ]

/-- **Honest site sum**: `compSum (honest κ W) c ≤ κ * (c.cost + c.ioCharge W)`. -/
theorem compSum_honest_le (κ W : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSum (SiteW.honest κ W) c ≤ κ * (c.cost + c.ioCharge W) := by
  unfold SiteW.honest
  rw [compSum_smul]
  apply Nat.mul_le_mul_left
  have h1 := compSum_add_le SiteW.costSites (SiteW.ioSites W) c
  have h2 := compSum_costSites_le c
  have h3 := compSum_ioSites W c
  omega

/-- The expression sites at honest weights dominate the dynamic `exprWork` of an honest op table
(slope `κop ≤ κ`) on every environment whose charged calls are `IoCapped W`. -/
theorem exprWork_le_honestSites {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κop κ : ℕ} (h : OpTableOKHonestOn opX P κop) (hκ : κop ≤ κ) (W : ℕ) {Γ : List (Ty S)}
    {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e) (ρ : Env Γ) (hc : ExprCalls (IoCapped W) e ρ) :
    exprWork opX e ρ ≤ (SiteW.honest (I := I) κ W).e e := by
  have h1 := exprWork_le_honest_static h W e he ρ hc
  have h2 : κop * e.cost + κop * e.ioCharge W ≤ κ * (e.cost + e.ioCharge W) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_right _ hκ
  simp only [SiteW.honest, SiteW.smul, SiteW.add, SiteW.costSites, SiteW.ioSites]
  omega

variable {κ' : Type} {G : OracleSpec κ'} {C : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Reduction-level static sum: `init`, `q` handled queries (each `max` of a forwarded coin `uW`
and the handler plus codec `cW`), and `finish`. -/
@[expose] def redSum (w : SiteW O I) (uW cW : ℕ) (R : CostedReduction O I G C rIn aIn aOut out) (q : ℕ) : ℕ :=
  compSum w R.init + q * max uW (compSum w R.handle + cW) + compSum w R.finish

/-- **Reduction-level honest bound.** With per-query forwarding weight `uW ≤ κ * I.uCost` and
codec weight `cW ≤ κ * (C.codecCost + C.Q.ioCap W + C.R.ioCap W)`, the honest site sum is at most
`κ * (totalCost q + ioTotal q W)`. -/
theorem redSum_honest_le (κ W : ℕ) {uW cW : ℕ} (hu : uW ≤ κ * I.uCost)
    (hcW : cW ≤ κ * (C.codecCost + C.Q.ioCap W + C.R.ioCap W))
    (R : CostedReduction O I G C rIn aIn aOut out) (q : ℕ) :
    redSum (SiteW.honest κ W) uW cW R q ≤ κ * (R.totalCost q + R.ioTotal q W) := by
  have hi := compSum_honest_le κ W R.init
  have hh := compSum_honest_le κ W R.handle
  have hf := compSum_honest_le κ W R.finish
  have hmax : max uW (compSum (SiteW.honest κ W) R.handle + cW) ≤
      κ * max I.uCost (R.handle.cost + C.codecCost) +
        κ * (R.handle.ioCharge W + C.Q.ioCap W + C.R.ioCap W) := by
    have hA : κ * I.uCost ≤ κ * max I.uCost (R.handle.cost + C.codecCost) :=
      Nat.mul_le_mul_left κ (le_max_left _ _)
    have hB : κ * (R.handle.cost + C.codecCost) ≤ κ * max I.uCost (R.handle.cost + C.codecCost) :=
      Nat.mul_le_mul_left κ (le_max_right _ _)
    simp only [Nat.mul_add] at hh hcW hB ⊢
    exact max_le (by omega) (by omega)
  have hq := Nat.mul_le_mul_left q hmax
  unfold redSum ReductionDsl.CostedReduction.totalCost ReductionDsl.CostedReduction.ioTotal
  simp only [Nat.mul_add] at hi hf hq ⊢
  have e1 : q * (κ * max I.uCost (R.handle.cost + C.codecCost)) =
      κ * (q * max I.uCost (R.handle.cost + C.codecCost)) := Nat.mul_left_comm _ _ _
  have e2 : q * (κ * R.handle.ioCharge W) = κ * (q * R.handle.ioCharge W) := Nat.mul_left_comm _ _ _
  have e3 : q * (κ * C.Q.ioCap W) = κ * (q * C.Q.ioCap W) := Nat.mul_left_comm _ _ _
  have e4 : q * (κ * C.R.ioCap W) = κ * (q * C.R.ioCap W) := Nat.mul_left_comm _ _ _
  omega

/-- Under the honest headline `totalCost q + ioTotal q W ≤ timeBudget c W`, the reduction's static
honest site sum is at most `κ * timeBudget c W`. -/
theorem redSum_le_timeBudget (κ W c : ℕ) {uW cW : ℕ} (hu : uW ≤ κ * I.uCost)
    (hcW : cW ≤ κ * (C.codecCost + C.Q.ioCap W + C.R.ioCap W))
    (R : CostedReduction O I G C rIn aIn aOut out) (q : ℕ)
    (hB : R.totalCost q + R.ioTotal q W ≤ timeBudget c W) :
    redSum (SiteW.honest κ W) uW cW R q ≤ κ * timeBudget c W :=
  (redSum_honest_le κ W hu hcW R q).trans (Nat.mul_le_mul_left κ hB)

end Computational.Proofs.ReductionDsl.CostAlg.CompSites
