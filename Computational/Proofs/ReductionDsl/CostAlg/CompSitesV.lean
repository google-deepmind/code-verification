/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostAlg.CompSites  -- proof-setup: allow-public-import

/-!
# Per-sort-width honest site weights (`CompSitesV`, pin7 part (a))

Untrusted, core-generic, proofs-only. `CompSites` charges every expression site at the trusted
static charge `Expr.ioCharge W`, one width `W` for base sizes, `.nat` bit-lengths and list lengths.
The dynamic per-op work `exprWork opX e ρ`, however, only charges **operator calls**. `.nat`
arithmetic, `.len` / `.take`, `.tget` / `.tset` sites cost nothing beyond the constant
`e.cost` part. This file therefore introduces:

* `Ty.ioCapV Wb Wn Wl`: `Ty.ioCap` with base caps at `Wb`, `.nat` at `Wn`, list lengths at `Wl`.
* `capWV`, `CallFitsV`: the per-op cap at the three widths, and the per-call fit predicate
  (`O.ioW o x ≤ capWV Wb Wn Wl o`).
* `opCharge cw e`: the static sum of a per-op weight `cw` over the operator sites of `e` (`max` on
  branches, `K` times on loops, **zero** at `.nat` / list / table sites). It is monotone,
  subadditive and homogeneous in `cw` (`opCharge_mono`, `opCharge_add_le`, `opCharge_smul`), so a
  per-op weight split into classes (blob / nat / list components of `capWV`) can be bounded class by
  class.
* `exprWork_le_opCharge`: on calls with `f o x ≤ cw o`, `exprWork f e ρ ≤ opCharge cw e`.
* `SiteW.ioSitesV`, `SiteW.honestV κ Wb Wn Wl`, `compSum_honestV_le`.
* **`exprWork_le_honestSitesV`**: an honest op table (`κop ≤ κ`) gives
  `exprWork opX e ρ ≤ (honestV κ Wb Wn Wl).e e` on every environment whose charged calls are
  `CallFitsV Wb Wn Wl`.
-/
open Computational.Proofs.ReductionDsl.CostAlg.CompSites.SiteW (add costSites smul)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty)

public section

namespace Computational.Proofs.ReductionDsl.CostAlg.CompSitesV

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum compSum_add_le
  compSum_costSites_le compSum_smul SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll_imp foldrX_mono
  loopX_mono)
open Computational.Proofs.ReductionDsl.CostAlg.OpTableHonest (exprIO exprWork_le_honest
  OpTableOKHonestOn)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork foldrX_le_mul loopX
  loopX_le_mul)

set_option autoImplicit false

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open OracleSpec

variable {S : Sig} {O : Ops S}

/-! ## 1. Per-sort-width caps -/

/-- `Ty.ioCap` with base caps at `Wb`, `.nat` caps at `Wn` and list lengths at `Wl`. -/
@[expose] def Ty.ioCapV (Wb Wn Wl : ℕ) : Ty S → ℕ
  | .base b => S.ioCap b Wb
  | .unit => 1
  | .bool => 1
  | .nat => Wn / 256 + 1
  | .opt t => Ty.ioCapV Wb Wn Wl t + 1
  | .prod t u => Ty.ioCapV Wb Wn Wl t + Ty.ioCapV Wb Wn Wl u + 1
  | .sum t u => max (Ty.ioCapV Wb Wn Wl t) (Ty.ioCapV Wb Wn Wl u) + 1
  | .list t => Wl * Ty.ioCapV Wb Wn Wl t + 1
  | .tbl _ => 0

/-- At equal widths `ioCapV` is the trusted `Ty.ioCap`. -/
theorem Ty.ioCapV_same (W : ℕ) : ∀ t : Ty S, Ty.ioCapV W W W t = t.ioCap W
  | .base _ => rfl
  | .unit => rfl
  | .bool => rfl
  | .nat => rfl
  | .opt t => by simp only [Ty.ioCapV, ReductionDsl.Ty.ioCap, Ty.ioCapV_same W t]
  | .prod t u => by simp only [Ty.ioCapV, ReductionDsl.Ty.ioCap, Ty.ioCapV_same W t, Ty.ioCapV_same W u]
  | .sum t u => by simp only [Ty.ioCapV, ReductionDsl.Ty.ioCap, Ty.ioCapV_same W t, Ty.ioCapV_same W u]
  | .list t => by simp only [Ty.ioCapV, ReductionDsl.Ty.ioCap, Ty.ioCapV_same W t]
  | .tbl _ => rfl

/-- Per-op static cap at the three widths. -/
@[expose] def capWV (Wb Wn Wl : ℕ) (o : O.Op) : ℕ :=
  Ty.ioCapV Wb Wn Wl (O.dom o) + Ty.ioCapV Wb Wn Wl (O.cod o)

/-- The call `O.eval o x` moves at most its per-sort-width cap of I/O words. -/
@[expose] def CallFitsV (Wb Wn Wl : ℕ) (o : O.Op) (x : (O.dom o).denote) : Prop :=
  O.ioW o x ≤ capWV Wb Wn Wl o

/-! ## 2. Operator-site sums -/

/-- Static sum of a per-op weight `cw` over the operator sites of `e`: `max` on branches, `K` times
on bounded loops, zero at every non-operator leaf (`.nat` arithmetic, list and table sites). -/
@[expose] def opCharge (cw : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => opCharge cw a + cw o
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => opCharge cw a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => opCharge cw a + opCharge cw b
  | _, _, .tset m i a => opCharge cw m + opCharge cw i + opCharge cw a
  | _, _, .ite c a b => opCharge cw c + max (opCharge cw a) (opCharge cw b)
  | _, _, .caseOpt e n s => opCharge cw e + max (opCharge cw n) (opCharge cw s)
  | _, _, .caseSum e l r => opCharge cw e + max (opCharge cw l) (opCharge cw r)
  | _, _, .findB K l q | _, _, .anyB K l q | _, _, .mapB K l q =>
      opCharge cw l + K * opCharge cw q
  | _, _, .foldrB K l z f => opCharge cw l + opCharge cw z + K * opCharge cw f

/-- **Dynamic work against the operator-site sum.** On charged calls with `f o x ≤ cw o`, the
dynamic `exprWork f` is at most `opCharge cw`. -/
theorem exprWork_le_opCharge {f : (o : O.Op) → (O.dom o).denote → ℕ} {cw : O.Op → ℕ} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ρ : Env Γ),
      ExprCalls (fun o x => f o x ≤ cw o) e ρ → exprWork f e ρ ≤ opCharge cw e
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => Nat.zero_le _
  | _, _, .op _ a, ρ, hc => by
      have iha := exprWork_le_opCharge a ρ hc.1
      have h2 := hc.2
      simp only [exprWork, opCharge]; omega
  | _, _, .mulK _ a, ρ, hc | _, _, .divK _ a, ρ, hc | _, _, .modK _ a, ρ, hc
  | _, _, .not a, ρ, hc | _, _, .fst a, ρ, hc | _, _, .snd a, ρ, hc | _, _, .inl a, ρ, hc
  | _, _, .inr a, ρ, hc | _, _, .some a, ρ, hc | _, _, .len a, ρ, hc
  | _, _, .tconst a, ρ, hc => by
      have iha := exprWork_le_opCharge a ρ hc
      simp only [exprWork, opCharge]; omega
  | _, _, .add a b, ρ, hc | _, _, .sub a b, ρ, hc | _, _, .lt a b, ρ, hc
  | _, _, .eqN a b, ρ, hc | _, _, .and a b, ρ, hc | _, _, .pair a b, ρ, hc
  | _, _, .cons a b, ρ, hc | _, _, .take a b, ρ, hc | _, _, .appendL _ a b, ρ, hc
  | _, _, .tget a b, ρ, hc => by
      have iha := exprWork_le_opCharge a ρ hc.1
      have ihb := exprWork_le_opCharge b ρ hc.2
      simp only [exprWork, opCharge]; omega
  | _, _, .letE a b, ρ, hc => by
      have iha := exprWork_le_opCharge a ρ hc.1
      have ihb := exprWork_le_opCharge b _ hc.2
      simp only [exprWork, opCharge]; omega
  | _, _, .tset m i a, ρ, hc => by
      have ihm := exprWork_le_opCharge m ρ hc.1
      have ihi := exprWork_le_opCharge i ρ hc.2.1
      have iha := exprWork_le_opCharge a ρ hc.2.2
      simp only [exprWork, opCharge]; omega
  | _, _, .ite c a b, ρ, hc => by
      have ihc := exprWork_le_opCharge c ρ hc.1
      have iha := exprWork_le_opCharge a ρ hc.2.1
      have ihb := exprWork_le_opCharge b ρ hc.2.2
      simp only [exprWork, opCharge]; omega
  | _, _, .caseOpt e n s, ρ, hc => by
      have ihe := exprWork_le_opCharge e ρ hc.1
      have h2 := hc.2
      simp only [exprWork, opCharge]
      revert h2
      cases e.eval ρ with
      | none =>
          intro h2
          have ihn := exprWork_le_opCharge n ρ h2
          simp only [Option.elim]; omega
      | some v =>
          intro h2
          have ihs := exprWork_le_opCharge s (.cons v ρ) h2
          simp only [Option.elim]; omega
  | _, _, .caseSum e l r, ρ, hc => by
      have ihe := exprWork_le_opCharge e ρ hc.1
      have h2 := hc.2
      simp only [exprWork, opCharge]
      revert h2
      cases e.eval ρ with
      | inl v =>
          intro h2
          have ihl := exprWork_le_opCharge l (.cons v ρ) h2
          simp only [Sum.elim_inl]; omega
      | inr v =>
          intro h2
          have ihr := exprWork_le_opCharge r (.cons v ρ) h2
          simp only [Sum.elim_inr]; omega
  | _, _, .findB K l q, ρ, hc | _, _, .anyB K l q, ρ, hc | _, _, .mapB K l q, ρ, hc => by
      have ihl := exprWork_le_opCharge l ρ hc.1
      have hloop : loopX K (l.eval ρ) (fun x => exprWork f q (.cons x ρ)) ≤ K * opCharge cw q :=
        (loopX_mono K (l.eval ρ) (g := fun _ => opCharge cw q)
          (fun x hx => exprWork_le_opCharge q _ (hc.2 x hx))).trans
          (loopX_le_mul K _ (l.eval ρ) (fun _ => le_rfl))
      simp only [exprWork, opCharge]; omega
  | _, _, .foldrB K l z fb, ρ, hc => by
      have ihl := exprWork_le_opCharge l ρ hc.1
      have ihz := exprWork_le_opCharge z ρ hc.2.1
      have hfx := (foldrX_mono (fun x acc => fb.eval (.cons x (.cons acc ρ)))
        (h := fun _ _ => opCharge cw fb) ((l.eval ρ).take K) (z.eval ρ)
        (foldrAll_imp _ (fun x acc h => exprWork_le_opCharge fb _ h) _ _ hc.2.2)).trans
        (foldrX_le_mul (fun x acc => fb.eval (.cons x (.cons acc ρ))) K (opCharge cw fb)
          (l.eval ρ) (z.eval ρ) (fun _ _ => le_rfl))
      simp only [exprWork, opCharge]; omega

/-- `opCharge` is monotone in the per-op weight. -/
theorem opCharge_mono {cw cw' : O.Op → ℕ} (h : ∀ o, cw o ≤ cw' o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), opCharge cw e ≤ opCharge cw' e := by
  intro Γ t e
  induction e with
  | op o a iha => have := h o; simp only [opCharge]; omega
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
      have := Nat.mul_le_mul_left K ihq; simp only [opCharge]; omega
  | foldrB K l z f ihl ihz ihf =>
      have := Nat.mul_le_mul_left K ihf; simp only [opCharge]; omega
  | _ => simp only [opCharge] at *; omega

/-- `opCharge` is subadditive in the per-op weight. -/
theorem opCharge_add_le (cw₁ cw₂ : O.Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      opCharge (fun o => cw₁ o + cw₂ o) e ≤ opCharge cw₁ e + opCharge cw₂ e := by
  intro Γ t e
  induction e with
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
      have := Nat.mul_le_mul_left K ihq; simp only [opCharge, Nat.mul_add] at *; omega
  | foldrB K l z f ihl ihz ihf =>
      have := Nat.mul_le_mul_left K ihf; simp only [opCharge, Nat.mul_add] at *; omega
  | _ => simp only [opCharge] at *; omega

/-- `opCharge` is homogeneous in the per-op weight. -/
theorem opCharge_smul (κ : ℕ) (cw : O.Op → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      opCharge (fun o => κ * cw o) e = κ * opCharge cw e := by
  intro Γ t e
  induction e with
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
      simp only [opCharge, ihl, ihq, Nat.mul_add, Nat.mul_left_comm K κ]
  | foldrB K l z f ihl ihz ihf =>
      simp only [opCharge, ihl, ihz, ihf, Nat.mul_add, Nat.mul_left_comm K κ]
  | ite c a b ihc iha ihb => simp only [opCharge, ihc, iha, ihb, Nat.mul_add, Nat.mul_max_mul_left]
  | caseOpt e n s ihe ihn ihs =>
      simp only [opCharge, ihe, ihn, ihs, Nat.mul_add, Nat.mul_max_mul_left]
  | caseSum e l r ihe ihl ihr =>
      simp only [opCharge, ihe, ihl, ihr, Nat.mul_add, Nat.mul_max_mul_left]
  | _ => simp_all only [opCharge, Nat.mul_add, Nat.mul_zero]

/-- At equal widths the per-op caps are dominated by the trusted `Expr.ioCharge`. -/
theorem opCharge_capWV_le_ioCharge (W : ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      opCharge (capWV (O := O) W W W) e ≤ e.ioCharge W := by
  intro Γ t e
  induction e with
  | op o a iha =>
      have h : capWV (O := O) W W W o = (O.dom o).ioCap W + (O.cod o).ioCap W := by
        simp only [capWV, Ty.ioCapV_same]
      simp only [opCharge, ReductionDsl.Expr.ioCharge]; omega
  | findB K l q ihl ihq | anyB K l q ihl ihq | mapB K l q ihl ihq =>
      have := Nat.mul_le_mul_left K ihq; simp only [opCharge, ReductionDsl.Expr.ioCharge]; omega
  | foldrB K l z f ihl ihz ihf =>
      have := Nat.mul_le_mul_left K ihf; simp only [opCharge, ReductionDsl.Expr.ioCharge]; omega
  | _ => simp only [opCharge, ReductionDsl.Expr.ioCharge] at *; omega

/-- Dynamic I/O against the per-sort-width operator-site sum. -/
theorem exprIO_le_opCharge (Wb Wn Wl : ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (ρ : Env Γ) (hc : ExprCalls (CallFitsV Wb Wn Wl) e ρ) :
    exprIO e ρ ≤ opCharge (capWV Wb Wn Wl) e :=
  exprWork_le_opCharge e ρ hc

/-! ## 3. Honest per-sort-width site weights -/

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

namespace SiteW

/-- Static I/O weights at the three widths: operator sites only for expressions; the type caps at
`ioCapV` for samplers and queries. -/
@[expose] def ioSitesV (Wb Wn Wl : ℕ) : SiteW O I :=
  ⟨fun e => opCharge (capWV Wb Wn Wl) e,
    fun s => Ty.ioCapV Wb Wn Wl (I.smp.sDom s) + Ty.ioCapV Wb Wn Wl (I.smp.sTy s),
    fun g => Ty.ioCapV Wb Wn Wl (I.dom g) + Ty.ioCapV Wb Wn Wl (I.cod g)⟩

/-- Honest per-sort-width site weights at slope `κ`. -/
@[expose] def honestV (κ Wb Wn Wl : ℕ) : SiteW O I := smul κ (add costSites (ioSitesV Wb Wn Wl))

theorem honestV_e (κ Wb Wn Wl : ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (honestV (I := I) κ Wb Wn Wl).e e = κ * (e.cost + opCharge (capWV Wb Wn Wl) e) := rfl
theorem honestV_s (κ Wb Wn Wl : ℕ) (s : I.smp.Samp) :
    (honestV (O := O) κ Wb Wn Wl).s s =
      κ * (I.smp.sCost s + (Ty.ioCapV Wb Wn Wl (I.smp.sDom s) + Ty.ioCapV Wb Wn Wl (I.smp.sTy s))) :=
  rfl
theorem honestV_q (κ Wb Wn Wl : ℕ) (g : I.Tag) :
    (honestV (O := O) κ Wb Wn Wl).q g =
      κ * (I.qCost g + (Ty.ioCapV Wb Wn Wl (I.dom g) + Ty.ioCapV Wb Wn Wl (I.cod g))) := rfl

end SiteW

/-- **Honest per-sort-width site sum** split into its step-cost and I/O parts. -/
theorem compSum_honestV_le (κ Wb Wn Wl : ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSum (SiteW.honestV κ Wb Wn Wl) c ≤
      κ * (c.cost + compSum (SiteW.ioSitesV (O := O) (I := I) Wb Wn Wl) c) := by
  unfold SiteW.honestV
  rw [compSum_smul]
  apply Nat.mul_le_mul_left
  have h1 := compSum_add_le SiteW.costSites (SiteW.ioSitesV Wb Wn Wl) c
  have h2 := compSum_costSites_le c
  omega

/-- **Generalized `exprWork_le_honestSites`.** An honest op table at slope `κop ≤ κ` bounds the
dynamic expression work by the per-sort-width honest weight on every environment whose charged calls
are `CallFitsV Wb Wn Wl`. -/
theorem exprWork_le_honestSitesV {opX : (o : O.Op) → (O.dom o).denote → ℕ} {P : O.Op → Prop}
    {κop κ : ℕ} (h : OpTableOKHonestOn opX P κop) (hκ : κop ≤ κ) (Wb Wn Wl : ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : ExprOps P e) (ρ : Env Γ)
    (hc : ExprCalls (CallFitsV Wb Wn Wl) e ρ) :
    exprWork opX e ρ ≤ (SiteW.honestV (I := I) κ Wb Wn Wl).e e := by
  have h1 := exprWork_le_honest h e he ρ
  have h2 := Nat.mul_le_mul_left κop (exprIO_le_opCharge Wb Wn Wl e ρ hc)
  have h3 : κop * e.cost + κop * opCharge (capWV Wb Wn Wl) e ≤
      κ * (e.cost + opCharge (capWV Wb Wn Wl) e) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_right _ hκ
  rw [SiteW.honestV_e]
  omega

end Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
