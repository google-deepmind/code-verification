/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.IoCharge
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core

/-!
# ReductionDsl fixed-width I/O-charge bounds

Fixed-width counterpart of `IoCharge` for the headline charge `ioTotalF F` (`Ty.ioCapF`,
`Expr.ioChargeF`, `Comp.ioChargeF`) at a time-budget degree `d` (`timeBudgetDeg`).

Shared operator tables (e.g. `pqAtomicOps`) contain operators whose I/O caps have higher degree
than a headline allows (party-state codecs). The operator obligation is therefore stated only for
operators a reduction actually uses: `ReductionDsl.Expr.allOps p` / `ReductionDsl.Comp.allOps p` /
`ReductionDsl.CostedReduction.allOps p` check that every operator node satisfies a Boolean predicate `p`
(checked per reduction by kernel evaluation), and `OpsIoCappedOnF O F W M p` caps only operators
with `p o = true`. The generic bound is then `ioTotalF F q W ≤ 6 * M * totalCost q`
(`ReductionDsl.CostedReduction.ioTotalF_le`), closed by `time_le_timeBudgetDeg` when
`6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ d`.
-/
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig TwoStageCostedReduction Ty bits timeBudgetDeg)

public section

namespace Computational.Proofs.ReductionDsl.IoChargeF

variable {S : Sig} {O : Ops S}

/-! ## Operator-usage predicates -/

/-- Every operator node of `e` satisfies `p`. -/
@[expose] def _root_.ReductionDsl.Expr.allOps (p : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ => true
  | _, _, .unit => true
  | _, _, .bool _ => true
  | _, _, .nat _ => true
  | _, _, .add a b => a.allOps p && b.allOps p
  | _, _, .sub a b => a.allOps p && b.allOps p
  | _, _, .mulK _ a => a.allOps p
  | _, _, .divK _ a => a.allOps p
  | _, _, .modK _ a => a.allOps p
  | _, _, .lt a b => a.allOps p && b.allOps p
  | _, _, .eqN a b => a.allOps p && b.allOps p
  | _, _, .not a => a.allOps p
  | _, _, .and a b => a.allOps p && b.allOps p
  | _, _, .ite c a b => c.allOps p && (a.allOps p && b.allOps p)
  | _, _, .pair a b => a.allOps p && b.allOps p
  | _, _, .fst a => a.allOps p
  | _, _, .snd a => a.allOps p
  | _, _, .inl a => a.allOps p
  | _, _, .inr a => a.allOps p
  | _, _, .none => true
  | _, _, .some a => a.allOps p
  | _, _, .caseOpt e n s => e.allOps p && (n.allOps p && s.allOps p)
  | _, _, .caseSum e l r => e.allOps p && (l.allOps p && r.allOps p)
  | _, _, .letE e b => e.allOps p && b.allOps p
  | _, _, .op o a => p o && a.allOps p
  | _, _, .nil => true
  | _, _, .cons x l => x.allOps p && l.allOps p
  | _, _, .len l => l.allOps p
  | _, _, .take n l => n.allOps p && l.allOps p
  | _, _, .appendL _ a b => a.allOps p && b.allOps p
  | _, _, .findB _ l q => l.allOps p && q.allOps p
  | _, _, .anyB _ l q => l.allOps p && q.allOps p
  | _, _, .mapB _ l f => l.allOps p && f.allOps p
  | _, _, .foldrB _ l z f => l.allOps p && (z.allOps p && f.allOps p)
  | _, _, .tconst a => a.allOps p
  | _, _, .tget m i => m.allOps p && i.allOps p
  | _, _, .tset m i a => m.allOps p && (i.allOps p && a.allOps p)

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Every operator node of `c` (including those inside its expressions) satisfies `p`. -/
@[expose] def _root_.ReductionDsl.Comp.allOps (p : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e => e.allOps p
  | _, _, .bind c k => c.allOps p && k.allOps p
  | _, _, .ite b c d => b.allOps p && (c.allOps p && d.allOps p)
  | _, _, .caseOpt e n s => e.allOps p && (n.allOps p && s.allOps p)
  | _, _, .caseSum e l r => e.allOps p && (l.allOps p && r.allOps p)
  | _, _, .sample _ e => e.allOps p
  | _, _, .query _ e => e.allOps p
  | _, _, .iter _ e body => e.allOps p && body.allOps p
  | _, _, .findM _ l q => l.allOps p && q.allOps p
  | _, _, .anyM _ l q => l.allOps p && q.allOps p
  | _, _, .mapM _ l f => l.allOps p && f.allOps p
  | _, _, .consumeFirstM _ l q mk => l.allOps p && (q.allOps p && mk.allOps p)
  | _, _, .foldM _ l z f => l.allOps p && (z.allOps p && f.allOps p)

variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out ch rIn2 : Ty S}

/-- Every operator node of a one-stage reduction satisfies `p`. -/
@[expose] def _root_.ReductionDsl.CostedReduction.allOps (R : CostedReduction O I G C rIn aIn aOut out)
    (p : O.Op → Bool) : Bool :=
  R.init.allOps p && (R.handle.allOps p && R.finish.allOps p)

/-- Every operator node of a two-stage reduction satisfies `p`. -/
@[expose] def _root_.ReductionDsl.TwoStageCostedReduction.allOps
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (p : O.Op → Bool) : Bool :=
  R.init.allOps p && (R.handlePre.allOps p && (R.handlePost.allOps p &&
    (R.chDone.allOps p && (R.resume.allOps p && R.finish.allOps p))))

theorem _root_.ReductionDsl.Expr.allOps_mono {p q : O.Op → Bool} (hpq : ∀ o, p o = true → q o = true)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : e.allOps p = true → e.allOps q = true := by
  induction e <;> simp_all [ReductionDsl.Expr.allOps]

theorem _root_.ReductionDsl.Comp.allOps_mono {p q : O.Op → Bool} (hpq : ∀ o, p o = true → q o = true)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) : c.allOps p = true → c.allOps q = true := by
  induction c <;> simp_all [ReductionDsl.Comp.allOps, ReductionDsl.Expr.allOps_mono hpq]

/-! ## Table-level caps on used operators -/

/-- Every operator with `p o = true` has input and output fixed-width I/O caps at width `W`
totalling at most `M` times its step cost. -/
@[expose] def OpsIoCappedOnF (O : Ops S) (F : ReductionDsl.Ty.Fix S) (W M : ℕ) (p : O.Op → Bool) : Prop :=
  ∀ o, p o = true → (O.dom o).ioCapF F W + (O.cod o).ioCapF F W ≤ M * O.cost o

/-- Every query tag's and sampler's input and output fixed-width I/O caps at width `W` total at
most `M * (c + 2)`, where `c` is its step cost. -/
@[expose] def IfaceIoCappedF (I : Iface S T) (F : ReductionDsl.Ty.Fix S) (W M : ℕ) : Prop :=
  (∀ g, (I.dom g).ioCapF F W + (I.cod g).ioCapF F W ≤ M * (I.qCost g + 2)) ∧
    (∀ s, (I.smp.sDom s).ioCapF F W + (I.smp.sTy s).ioCapF F W ≤ M * (I.smp.sCost s + 2))

/-- Table-level hypotheses for the generic fixed-width I/O-charge bound. -/
structure IoCapHypsF (O : Ops S) (I : Iface S T) (C : GameCodec S G) (F : ReductionDsl.Ty.Fix S) (W M : ℕ)
    (p : O.Op → Bool) : Prop where
  ops : OpsIoCappedOnF O F W M p
  iface : IfaceIoCappedF I F W M
  codecQ : C.Q.ioCapF F W ≤ M
  codecR : C.R.ioCapF F W ≤ M
  width : W + 1 ≤ M

theorem _root_.ReductionDsl.Ty.ioCapF_nat_le (F : ReductionDsl.Ty.Fix S) (W : ℕ) : ReductionDsl.Ty.ioCapF F W (.nat : Ty S) ≤ W + 1 := by
  simp only [ReductionDsl.Ty.ioCapF]
  split <;> omega

/-! ## Generic expression and program bounds -/

private theorem max_aux {a b x y M : ℕ} (ha : a + 2 * M ≤ 4 * M * x)
    (hb : b + 2 * M ≤ 4 * M * y) : max a b + 2 * M ≤ 4 * M * max x y := by
  have hx : 4 * M * x ≤ 4 * M * max x y := Nat.mul_le_mul_left _ (le_max_left _ _)
  have hy : 4 * M * y ≤ 4 * M * max x y := Nat.mul_le_mul_left _ (le_max_right _ _)
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem loop_aux {l p lc pc K M : ℕ} (hl : l + 2 * M ≤ 4 * M * lc)
    (hp : p + 2 * M ≤ 4 * M * pc) : l + K * p + 2 * M ≤ 4 * M * (lc + K * (pc + 1) + 1) := by
  have h1 : K * (p + 2 * M) ≤ K * (4 * M * pc) := Nat.mul_le_mul_left _ hp
  have h2 : 4 * M * (lc + K * (pc + 1) + 1) =
      4 * M * lc + K * (4 * M * pc) + 4 * M * K + 4 * M := by
    ring
  have h3 : K * (p + 2 * M) = K * p + 2 * M * K := by ring
  omega

/-- Generic expression bound on used operators: `e.ioChargeF F W + 2 * M ≤ 4 * M * e.cost`. -/
theorem _root_.ReductionDsl.Expr.ioChargeF_le {F : ReductionDsl.Ty.Fix S} {W M : ℕ} {p : O.Op → Bool}
    (hOps : OpsIoCappedOnF O F W M p) (hW : W + 1 ≤ M) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (he : e.allOps p = true) :
    e.ioChargeF F W + 2 * M ≤ 4 * M * e.cost := by
  have hN : ReductionDsl.Ty.ioCapF F W (.nat : Ty S) ≤ M := (ReductionDsl.Ty.ioCapF_nat_le F W).trans hW
  induction e with
  | ite c a b ihc iha ihb =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := ihc he.1
    have := max_aux (iha he.2.1) (ihb he.2.2)
    have : 4 * M * (c.cost + max a.cost b.cost + 1) =
      4 * M * c.cost + 4 * M * max a.cost b.cost + 4 * M := by ring
    omega
  | caseOpt e n s ihe ihn ihs =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := ihe he.1
    have := max_aux (ihn he.2.1) (ihs he.2.2)
    have : 4 * M * (e.cost + max n.cost s.cost + 1) =
      4 * M * e.cost + 4 * M * max n.cost s.cost + 4 * M := by ring
    omega
  | caseSum e l r ihe ihl ihr =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := ihe he.1
    have := max_aux (ihl he.2.1) (ihr he.2.2)
    have : 4 * M * (e.cost + max l.cost r.cost + 1) =
      4 * M * e.cost + 4 * M * max l.cost r.cost + 4 * M := by ring
    omega
  | op o a iha =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := iha he.2
    have h1 := hOps o he.1
    have h2 : M * O.cost o ≤ 4 * M * O.cost o := Nat.mul_le_mul_right _ (by omega)
    have : 4 * M * (a.cost + O.cost o) = 4 * M * a.cost + 4 * M * O.cost o := by ring
    omega
  | findB K l q ihl ihq =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simpa only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost] using loop_aux (K := K) (ihl he.1) (ihq he.2)
  | anyB K l q ihl ihq =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simpa only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost] using loop_aux (K := K) (ihl he.1) (ihq he.2)
  | mapB K l f ihl ihf =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simpa only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost] using loop_aux (K := K) (ihl he.1) (ihf he.2)
  | foldrB K l z f ihl ihz ihf =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := loop_aux (K := K) (ihl he.1) (ihf he.2.2)
    have := ihz he.2.1
    have : 4 * M * (l.cost + z.cost + K * (f.cost + 1) + 1) =
      4 * M * (l.cost + K * (f.cost + 1) + 1) + 4 * M * z.cost := by ring
    omega
  | mulK k a iha =>
    simp only [ReductionDsl.Expr.allOps] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := iha he
    have : 4 * M * 1 ≤ 4 * M * bits k := Nat.mul_le_mul_left _ (by simp only [bits]; omega)
    have : 4 * M * (a.cost + bits k) = 4 * M * a.cost + 4 * M * bits k := by ring
    omega
  | divK k a iha =>
    simp only [ReductionDsl.Expr.allOps] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := iha he
    have : 4 * M * 1 ≤ 4 * M * bits k := Nat.mul_le_mul_left _ (by simp only [bits]; omega)
    have : 4 * M * (a.cost + bits k) = 4 * M * a.cost + 4 * M * bits k := by ring
    omega
  | modK k a iha =>
    simp only [ReductionDsl.Expr.allOps] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have := iha he
    have : 4 * M * 1 ≤ 4 * M * bits k := Nat.mul_le_mul_left _ (by simp only [bits]; omega)
    have : 4 * M * (a.cost + bits k) = 4 * M * a.cost + 4 * M * bits k := by ring
    omega
  | nat n =>
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost]
    have : 4 * M * 1 ≤ 4 * M * bits n := Nat.mul_le_mul_left _ (by simp only [bits]; omega)
    omega
  | _ =>
    simp only [ReductionDsl.Expr.allOps, Bool.and_eq_true] at he
    simp only [ReductionDsl.Expr.ioChargeF, ReductionDsl.Expr.cost] at *
    first
    | (ring_nf at *; omega)
    | (have := ‹_ → _› he; ring_nf at *; omega)
    | (have := ‹_ → _› he.1; have := ‹_ → _› he.2; ring_nf at *; omega)
    | (rename_i iha ihb ihc; have := iha he.1; have := ihb he.2.1; have := ihc he.2.2;
       ring_nf at *; omega)

private theorem max_aux' {a b x y M : ℕ} (ha : a ≤ 4 * M * x) (hb : b ≤ 4 * M * y) :
    max a b ≤ 4 * M * max x y :=
  max_le (ha.trans (Nat.mul_le_mul_left _ (le_max_left _ _)))
    (hb.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

private theorem cloop_aux {l p lc pc K M : ℕ} (hl : l ≤ 4 * M * lc) (hp : p ≤ 4 * M * pc) :
    l + K * p ≤ 4 * M * (lc + K * (pc + 1) + 1) := by
  have h1 : K * p ≤ K * (4 * M * pc) := Nat.mul_le_mul_left _ hp
  have h2 : 4 * M * (lc + K * (pc + 1) + 1) =
      4 * M * lc + K * (4 * M * pc) + 4 * M * K + 4 * M := by ring
  omega

/-- Generic program bound on used operators: `c.ioChargeF F W ≤ 4 * M * c.cost`. -/
theorem _root_.ReductionDsl.Comp.ioChargeF_le {F : ReductionDsl.Ty.Fix S} {W M : ℕ} {p : O.Op → Bool}
    (hOps : OpsIoCappedOnF O F W M p) (hI : IfaceIoCappedF I F W M) (hW : W + 1 ≤ M)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hc : c.allOps p = true) :
    c.ioChargeF F W ≤ 4 * M * c.cost := by
  have hE := fun {Γ t} (e : Expr O Γ t) (he : e.allOps p = true) =>
    ReductionDsl.Expr.ioChargeF_le hOps hW e he
  induction c with
  | ret e =>
    simp only [ReductionDsl.Comp.allOps] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE e hc
    have : 4 * M * (e.cost + 1) = 4 * M * e.cost + 4 * M := by ring
    omega
  | bind c k ihc ihk =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := ihc hc.1
    have := ihk hc.2
    have : 4 * M * (c.cost + k.cost + 1) = 4 * M * c.cost + 4 * M * k.cost + 4 * M := by ring
    omega
  | ite b c d ihc ihd =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE b hc.1
    have := max_aux' (ihc hc.2.1) (ihd hc.2.2)
    have : 4 * M * (b.cost + max c.cost d.cost + 1) =
      4 * M * b.cost + 4 * M * max c.cost d.cost + 4 * M := by ring
    omega
  | caseOpt e n s ihn ihs =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE e hc.1
    have := max_aux' (ihn hc.2.1) (ihs hc.2.2)
    have : 4 * M * (e.cost + max n.cost s.cost + 1) =
      4 * M * e.cost + 4 * M * max n.cost s.cost + 4 * M := by ring
    omega
  | caseSum e l r ihl ihr =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE e hc.1
    have := max_aux' (ihl hc.2.1) (ihr hc.2.2)
    have : 4 * M * (e.cost + max l.cost r.cost + 1) =
      4 * M * e.cost + 4 * M * max l.cost r.cost + 4 * M := by ring
    omega
  | sample s e =>
    simp only [ReductionDsl.Comp.allOps] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE e hc
    have := hI.2 s
    have : 4 * M * (e.cost + I.smp.sCost s) = 4 * M * e.cost + 4 * M * I.smp.sCost s := by ring
    have : M * (I.smp.sCost s + 2) = M * I.smp.sCost s + 2 * M := by ring
    have : M * I.smp.sCost s ≤ 4 * M * I.smp.sCost s := Nat.mul_le_mul_right _ (by omega)
    omega
  | query g e =>
    simp only [ReductionDsl.Comp.allOps] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE e hc
    have := hI.1 g
    have : 4 * M * (e.cost + I.qCost g) = 4 * M * e.cost + 4 * M * I.qCost g := by ring
    have : M * (I.qCost g + 2) = M * I.qCost g + 2 * M := by ring
    have : M * I.qCost g ≤ 4 * M * I.qCost g := Nat.mul_le_mul_right _ (by omega)
    omega
  | iter n e body ih =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE e hc.1
    exact cloop_aux (K := n) (by omega) (ih hc.2)
  | findM K l q ih =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE l hc.1
    exact cloop_aux (K := K) (by omega) (ih hc.2)
  | anyM K l q ih =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE l hc.1
    exact cloop_aux (K := K) (by omega) (ih hc.2)
  | mapM K l f ih =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE l hc.1
    exact cloop_aux (K := K) (by omega) (ih hc.2)
  | consumeFirstM K l q mk ih =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE l hc.1
    have := hE mk hc.2.2
    have := ih hc.2.1
    have h : q.ioChargeF F W + mk.ioChargeF F W ≤ 4 * M * (q.cost + mk.cost) := by
      have : 4 * M * (q.cost + mk.cost) = 4 * M * q.cost + 4 * M * mk.cost := by ring
      omega
    exact cloop_aux (K := K) (by omega) h
  | foldM K l z f ih =>
    simp only [ReductionDsl.Comp.allOps, Bool.and_eq_true] at hc
    simp only [ReductionDsl.Comp.ioChargeF, ReductionDsl.Comp.cost]
    have := hE l hc.1
    have := hE z hc.2.1
    have := cloop_aux (K := K) (l := l.ioChargeF F W + z.ioChargeF F W) (lc := l.cost + z.cost)
      (by have : 4 * M * (l.cost + z.cost) = 4 * M * l.cost + 4 * M * z.cost := by ring
          omega) (ih hc.2.2)
    omega

/-! ## Reduction-level bounds -/

/-- Generic single-stage bound: `ioTotalF F q W ≤ 6 * M * totalCost q`. -/
theorem _root_.ReductionDsl.CostedReduction.ioTotalF_le {F : ReductionDsl.Ty.Fix S} {W M : ℕ} {p : O.Op → Bool}
    (h : IoCapHypsF O I C F W M p) (R : CostedReduction O I G C rIn aIn aOut out)
    (hR : R.allOps p = true) (q : ℕ) :
    R.ioTotalF F q W ≤ 6 * M * R.totalCost q := by
  simp only [ReductionDsl.CostedReduction.allOps, Bool.and_eq_true] at hR
  simp only [ReductionDsl.CostedReduction.ioTotalF, ReductionDsl.CostedReduction.totalCost]
  have hc := fun {Γ t} (c : Comp O I Γ t) (hc : c.allOps p = true) =>
    ReductionDsl.Comp.ioChargeF_le h.ops h.iface h.width c hc
  have hi := hc R.init hR.1
  have hh := hc R.handle hR.2.1
  have hf := hc R.finish hR.2.2
  have h1 : 1 ≤ R.handle.cost := ReductionDsl.Comp.one_le_cost R.handle
  set X := max I.uCost (R.handle.cost + C.codecCost)
  have hX : R.handle.cost ≤ X := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hMX : 6 * M * R.handle.cost ≤ 6 * M * X := Nat.mul_le_mul_left _ hX
  have hM1 : 2 * M * 1 ≤ 2 * M * R.handle.cost := Nat.mul_le_mul_left _ h1
  have hstep : R.handle.ioChargeF F W + C.Q.ioCapF F W + C.R.ioCapF F W ≤ 6 * M * X := by
    have := h.codecQ; have := h.codecR
    have : 6 * M * R.handle.cost = 4 * M * R.handle.cost + 2 * M * R.handle.cost := by ring
    omega
  have hq := Nat.mul_le_mul_left q hstep
  have : 6 * M * (R.init.cost + q * X + R.finish.cost) =
      6 * M * R.init.cost + q * (6 * M * X) + 6 * M * R.finish.cost := by ring
  have : 4 * M * R.init.cost ≤ 6 * M * R.init.cost := Nat.mul_le_mul_right _ (by omega)
  have : 4 * M * R.finish.cost ≤ 6 * M * R.finish.cost := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Generic two-stage bound: `ioTotalF F q W ≤ 6 * M * totalCost q`. -/
theorem _root_.ReductionDsl.TwoStageCostedReduction.ioTotalF_le {F : ReductionDsl.Ty.Fix S} {W M : ℕ} {p : O.Op → Bool}
    (h : IoCapHypsF O I C F W M p)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (hR : R.allOps p = true) (q : ℕ) :
    R.ioTotalF F q W ≤ 6 * M * R.totalCost q := by
  simp only [ReductionDsl.TwoStageCostedReduction.allOps, Bool.and_eq_true] at hR
  simp only [ReductionDsl.TwoStageCostedReduction.ioTotalF, ReductionDsl.TwoStageCostedReduction.totalCost]
  have hc := fun {Γ t} (c : Comp O I Γ t) (hc : c.allOps p = true) =>
    ReductionDsl.Comp.ioChargeF_le h.ops h.iface h.width c hc
  have hi := hc R.init hR.1
  have hf := hc R.finish hR.2.2.2.2.2
  have hH := max_aux' (hc R.handlePre hR.2.1) (hc R.handlePost hR.2.2.1)
  have hD := max_aux' (hc R.chDone hR.2.2.2.1) (hc R.resume hR.2.2.2.2.1)
  have h1 : 1 ≤ max R.handlePre.cost R.handlePost.cost :=
    (ReductionDsl.Comp.one_le_cost R.handlePre).trans (le_max_left _ _)
  set Hc := max R.handlePre.cost R.handlePost.cost
  set Dc := max R.chDone.cost R.resume.cost
  set X := max I.uCost (Hc + C.codecCost)
  have hX : Hc ≤ X := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hMX : 6 * M * Hc ≤ 6 * M * X := Nat.mul_le_mul_left _ hX
  have hM1 : 2 * M * 1 ≤ 2 * M * Hc := Nat.mul_le_mul_left _ h1
  have hstep : max (R.handlePre.ioChargeF F W) (R.handlePost.ioChargeF F W) + C.Q.ioCapF F W +
      C.R.ioCapF F W ≤ 6 * M * X := by
    have := h.codecQ; have := h.codecR
    have : 6 * M * Hc = 4 * M * Hc + 2 * M * Hc := by ring
    omega
  have hq := Nat.mul_le_mul_left q hstep
  have : 6 * M * (R.init.cost + q * X + Dc + R.finish.cost) =
      6 * M * R.init.cost + q * (6 * M * X) + 6 * M * Dc + 6 * M * R.finish.cost := by ring
  have : 4 * M * R.init.cost ≤ 6 * M * R.init.cost := Nat.mul_le_mul_right _ (by omega)
  have : 4 * M * R.finish.cost ≤ 6 * M * R.finish.cost := Nat.mul_le_mul_right _ (by omega)
  have : 4 * M * Dc ≤ 6 * M * Dc := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Closure at degree `d`: an op count within `c` and an I/O charge within `6 * M` times the op
count give the headline time bound whenever `6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ d`. -/
theorem time_le_timeBudgetDeg {cost io c W M d : ℕ} (hc : cost ≤ c) (hio : io ≤ 6 * M * cost)
    (hM : 6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ d) : cost + io ≤ timeBudgetDeg c d W := by
  unfold timeBudgetDeg
  calc cost + io ≤ (6 * M + 1) * cost := by nlinarith
    _ ≤ (2 ^ 12 * (W + 1) ^ d) * c := Nat.mul_le_mul hM hc
    _ = c * 2 ^ 12 * (W + 1) ^ d := by ring

/-- Single-stage degree-`d` headline time conjunct from the fixed-width table hypotheses. -/
theorem _root_.ReductionDsl.CostedReduction.time_le_timeBudgetDeg {F : ReductionDsl.Ty.Fix S} {W M c d : ℕ} {p : O.Op → Bool}
    (h : IoCapHypsF O I C F W M p) (hM : 6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ d)
    (R : CostedReduction O I G C rIn aIn aOut out) (hR : R.allOps p = true)
    {q : ℕ} (hc : R.totalCost q ≤ c) :
    R.totalCost q + R.ioTotalF F q W ≤ timeBudgetDeg c d W :=
  Computational.Proofs.ReductionDsl.IoChargeF.time_le_timeBudgetDeg hc (R.ioTotalF_le h hR q) hM

/-- Two-stage degree-`d` headline time conjunct from the fixed-width table hypotheses. -/
theorem _root_.ReductionDsl.TwoStageCostedReduction.time_le_timeBudgetDeg {F : ReductionDsl.Ty.Fix S} {W M c d : ℕ}
    {p : O.Op → Bool} (h : IoCapHypsF O I C F W M p) (hM : 6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ d)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (hR : R.allOps p = true)
    {q : ℕ} (hc : R.totalCost q ≤ c) :
    R.totalCost q + R.ioTotalF F q W ≤ timeBudgetDeg c d W :=
  Computational.Proofs.ReductionDsl.IoChargeF.time_le_timeBudgetDeg hc (R.ioTotalF_le h hR q) hM

/-! ## Degree-`d` honest-time hypothesis -/

/-- At every width `W` some cap `M` satisfies `IoCapHypsF O I C F W M p` and
`6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ d`. -/
@[expose] def IoHonestF (O : Ops S) (I : Iface S T) (C : GameCodec S G) (F : ReductionDsl.Ty.Fix S) (d : ℕ)
    (p : O.Op → Bool) : Prop :=
  ∀ W : ℕ, ∃ M : ℕ, IoCapHypsF O I C F W M p ∧ 6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ d

theorem _root_.ReductionDsl.CostedReduction.time_le_timeBudgetDeg_of_ioHonestF {F : ReductionDsl.Ty.Fix S} {d : ℕ}
    {p : O.Op → Bool} (hIo : IoHonestF O I C F d p)
    (R : CostedReduction O I G C rIn aIn aOut out) (hR : R.allOps p = true) {q c : ℕ}
    (hc : R.totalCost q ≤ c) (W : ℕ) :
    R.totalCost q + R.ioTotalF F q W ≤ timeBudgetDeg c d W := by
  obtain ⟨M, h, hM⟩ := hIo W
  exact R.time_le_timeBudgetDeg h hM hR hc

theorem _root_.ReductionDsl.TwoStageCostedReduction.time_le_timeBudgetDeg_of_ioHonestF {F : ReductionDsl.Ty.Fix S} {d : ℕ}
    {p : O.Op → Bool} (hIo : IoHonestF O I C F d p)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (hR : R.allOps p = true)
    {q c : ℕ} (hc : R.totalCost q ≤ c) (W : ℕ) :
    R.totalCost q + R.ioTotalF F q W ≤ timeBudgetDeg c d W := by
  obtain ⟨M, h, hM⟩ := hIo W
  exact R.time_le_timeBudgetDeg h hM hR hc

end Computational.Proofs.ReductionDsl.IoChargeF
