/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core

/-!
# ReductionDsl I/O-Charge Bounds

Generic bounds relating the static I/O-word charge (`Expr.ioCharge`, `Comp.ioCharge`,
`CostedReduction.ioTotal`, `TwoStageCostedReduction.ioTotal`) to the static op count
(`Expr.cost`, `Comp.cost`, `totalCost`). Every I/O-charged site has its types in a shared table
(`Ops`, `Iface`, `GameCodec`) or is a `.nat`/list-length site, so a single table-level cap `M` on
`Ty.ioCap W`, scaled by each site's step cost, gives `ioTotal ≤ 6 * M * totalCost`. The
headline conjunct `totalCost q + ioTotal q W ≤ timeBudget c W` then follows from
`totalCost q ≤ c` and `6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ 4` (`time_le_timeBudget`).
-/

public section

namespace ReductionDsl

variable {S : Sig}

/-- Every operator's input and output I/O caps at width `W` total at most `M` times its step cost
(cost-scaled, so width-parametric operator families can satisfy it uniformly). -/
@[expose] def OpsIoCapped (O : Ops S) (W M : ℕ) : Prop :=
  ∀ o, (O.dom o).ioCap W + (O.cod o).ioCap W ≤ M * O.cost o

/-- Every query tag's and sampler's input and output I/O caps at width `W` total at most
`M * (c + 2)`, where `c` is its step cost (`I.qCost g` or `I.smp.sCost s`). -/
@[expose] def IfaceIoCapped {ι : Type} {T : OracleSpec ι} (I : Iface S T) (W M : ℕ) : Prop :=
  (∀ g, (I.dom g).ioCap W + (I.cod g).ioCap W ≤ M * (I.qCost g + 2)) ∧
    (∀ s, (I.smp.sDom s).ioCap W + (I.smp.sTy s).ioCap W ≤ M * (I.smp.sCost s + 2))

/-- Table-level hypotheses for the generic I/O-charge bound at width `W` and cap `M`. -/
structure IoCapHyps (O : Ops S) {ι : Type} {T : OracleSpec ι} (I : Iface S T) {κ : Type}
    {G : OracleSpec κ} (C : GameCodec S G) (W M : ℕ) : Prop where
  ops : OpsIoCapped O W M
  iface : IfaceIoCapped I W M
  codecQ : C.Q.ioCap W ≤ M
  codecR : C.R.ioCap W ≤ M
  width : W + 1 ≤ M

variable {O : Ops S}

theorem Ty.ioCap_nat_le (W : ℕ) : Ty.ioCap (S := S) W .nat ≤ W + 1 := by
  simp only [Ty.ioCap]; omega

theorem Expr.one_le_cost {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : 1 ≤ e.cost := by
  induction e <;> simp only [Expr.cost, bits] at * <;> omega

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

/-- Generic expression bound: `e.ioCharge W + 2 * M ≤ 4 * M * e.cost`. -/
theorem Expr.ioCharge_le {W M : ℕ} (hOps : OpsIoCapped O W M)
    (hW : W + 1 ≤ M) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    e.ioCharge W + 2 * M ≤ 4 * M * e.cost := by
  have hN : Ty.ioCap (S := S) W .nat ≤ M := (Ty.ioCap_nat_le W).trans hW
  induction e with
  | ite c a b ihc iha ihb =>
    simp only [Expr.ioCharge, Expr.cost]
    have := max_aux iha ihb
    have : 4 * M * (c.cost + max a.cost b.cost + 1) =
      4 * M * c.cost + 4 * M * max a.cost b.cost + 4 * M := by ring
    omega
  | caseOpt e n s ihe ihn ihs =>
    simp only [Expr.ioCharge, Expr.cost]
    have := max_aux ihn ihs
    have : 4 * M * (e.cost + max n.cost s.cost + 1) =
      4 * M * e.cost + 4 * M * max n.cost s.cost + 4 * M := by ring
    omega
  | caseSum e l r ihe ihl ihr =>
    simp only [Expr.ioCharge, Expr.cost]
    have := max_aux ihl ihr
    have : 4 * M * (e.cost + max l.cost r.cost + 1) =
      4 * M * e.cost + 4 * M * max l.cost r.cost + 4 * M := by ring
    omega
  | op o a iha =>
    simp only [Expr.ioCharge, Expr.cost]
    have h1 := hOps o
    have h2 : M * O.cost o ≤ 4 * M * O.cost o := Nat.mul_le_mul_right _ (by omega)
    have : 4 * M * (a.cost + O.cost o) = 4 * M * a.cost + 4 * M * O.cost o := by ring
    omega
  | findB K l p ihl ihp => simpa only [Expr.ioCharge, Expr.cost] using loop_aux (K := K) ihl ihp
  | anyB K l p ihl ihp => simpa only [Expr.ioCharge, Expr.cost] using loop_aux (K := K) ihl ihp
  | mapB K l f ihl ihf => simpa only [Expr.ioCharge, Expr.cost] using loop_aux (K := K) ihl ihf
  | foldrB K l z f ihl ihz ihf =>
    simp only [Expr.ioCharge, Expr.cost]
    have := loop_aux (K := K) ihl ihf
    have : 4 * M * (l.cost + z.cost + K * (f.cost + 1) + 1) =
      4 * M * (l.cost + K * (f.cost + 1) + 1) + 4 * M * z.cost := by ring
    omega
  | mulK k a iha =>
    simp only [Expr.ioCharge, Expr.cost]
    have : 4 * M * 1 ≤ 4 * M * bits k := Nat.mul_le_mul_left _ (by simp only [bits]; omega)
    have : 4 * M * (a.cost + bits k) = 4 * M * a.cost + 4 * M * bits k := by ring
    omega
  | divK k a iha =>
    simp only [Expr.ioCharge, Expr.cost]
    have : 4 * M * 1 ≤ 4 * M * bits k := Nat.mul_le_mul_left _ (by simp only [bits]; omega)
    have : 4 * M * (a.cost + bits k) = 4 * M * a.cost + 4 * M * bits k := by ring
    omega
  | modK k a iha =>
    simp only [Expr.ioCharge, Expr.cost]
    have : 4 * M * 1 ≤ 4 * M * bits k := Nat.mul_le_mul_left _ (by simp only [bits]; omega)
    have : 4 * M * (a.cost + bits k) = 4 * M * a.cost + 4 * M * bits k := by ring
    omega
  | nat n =>
    simp only [Expr.ioCharge, Expr.cost]
    have : 4 * M * 1 ≤ 4 * M * bits n := Nat.mul_le_mul_left _ (by simp only [bits]; omega)
    omega
  | _ =>
    simp only [Expr.ioCharge, Expr.cost] at *
    ring_nf at *
    omega

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem Comp.one_le_cost : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), 1 ≤ c.cost := by
  intro Γ t c
  cases c <;> simp only [Comp.cost] <;>
    first
    | omega
    | (have := Expr.one_le_cost (O := O) ‹_›; omega)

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

/-- Generic program bound: `c.ioCharge W ≤ 4 * M * c.cost`. -/
theorem Comp.ioCharge_le {W M : ℕ} (hOps : OpsIoCapped O W M)
    (hI : IfaceIoCapped I W M) (hW : W + 1 ≤ M) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) : c.ioCharge W ≤ 4 * M * c.cost := by
  have hE := fun {Γ t} (e : Expr O Γ t) => Expr.ioCharge_le hOps hW e
  induction c with
  | ret e =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE e
    have : 4 * M * (e.cost + 1) = 4 * M * e.cost + 4 * M := by ring
    omega
  | bind c k ihc ihk =>
    simp only [Comp.ioCharge, Comp.cost]
    have : 4 * M * (c.cost + k.cost + 1) = 4 * M * c.cost + 4 * M * k.cost + 4 * M := by ring
    omega
  | ite b c d ihc ihd =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE b
    have := max_aux' ihc ihd
    have : 4 * M * (b.cost + max c.cost d.cost + 1) =
      4 * M * b.cost + 4 * M * max c.cost d.cost + 4 * M := by ring
    omega
  | caseOpt e n s ihn ihs =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE e
    have := max_aux' ihn ihs
    have : 4 * M * (e.cost + max n.cost s.cost + 1) =
      4 * M * e.cost + 4 * M * max n.cost s.cost + 4 * M := by ring
    omega
  | caseSum e l r ihl ihr =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE e
    have := max_aux' ihl ihr
    have : 4 * M * (e.cost + max l.cost r.cost + 1) =
      4 * M * e.cost + 4 * M * max l.cost r.cost + 4 * M := by ring
    omega
  | sample s e =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE e
    have := hI.2 s
    have : 4 * M * (e.cost + I.smp.sCost s) = 4 * M * e.cost + 4 * M * I.smp.sCost s := by ring
    have : M * (I.smp.sCost s + 2) = M * I.smp.sCost s + 2 * M := by ring
    have : M * I.smp.sCost s ≤ 4 * M * I.smp.sCost s := Nat.mul_le_mul_right _ (by omega)
    omega
  | query g e =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE e
    have := hI.1 g
    have : 4 * M * (e.cost + I.qCost g) = 4 * M * e.cost + 4 * M * I.qCost g := by ring
    have : M * (I.qCost g + 2) = M * I.qCost g + 2 * M := by ring
    have : M * I.qCost g ≤ 4 * M * I.qCost g := Nat.mul_le_mul_right _ (by omega)
    omega
  | iter n e body ih =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE e
    exact cloop_aux (K := n) (by omega) ih
  | findM K l p ih =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE l
    exact cloop_aux (K := K) (by omega) ih
  | anyM K l p ih =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE l
    exact cloop_aux (K := K) (by omega) ih
  | mapM K l f ih =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE l
    exact cloop_aux (K := K) (by omega) ih
  | consumeFirstM K l p mk ih =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE l
    have := hE mk
    have h : p.ioCharge W + mk.ioCharge W ≤ 4 * M * (p.cost + mk.cost) := by
      have : 4 * M * (p.cost + mk.cost) = 4 * M * p.cost + 4 * M * mk.cost := by ring
      omega
    exact cloop_aux (K := K) (by omega) h
  | foldM K l z f ih =>
    simp only [Comp.ioCharge, Comp.cost]
    have := hE l
    have := hE z
    have := cloop_aux (K := K) (l := l.ioCharge W + z.ioCharge W) (lc := l.cost + z.cost)
      (by have : 4 * M * (l.cost + z.cost) = 4 * M * l.cost + 4 * M * z.cost := by ring
          omega) ih
    omega

variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Generic single-stage bound: `ioTotal q W ≤ 6 * M * totalCost q`. -/
theorem CostedReduction.ioTotal_le {W M : ℕ} (h : IoCapHyps O I C W M)
    (R : CostedReduction O I G C rIn aIn aOut out) (q : ℕ) :
    R.ioTotal q W ≤ 6 * M * R.totalCost q := by
  simp only [CostedReduction.ioTotal, CostedReduction.totalCost]
  have hc := fun {Γ t} (c : Comp O I Γ t) => Comp.ioCharge_le h.ops h.iface h.width c
  have hi := hc R.init
  have hh := hc R.handle
  have hf := hc R.finish
  have h1 := Comp.one_le_cost R.handle
  set X := max I.uCost (R.handle.cost + C.codecCost)
  have hX : R.handle.cost ≤ X := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hMX : 6 * M * R.handle.cost ≤ 6 * M * X := Nat.mul_le_mul_left _ hX
  have hM1 : 2 * M * 1 ≤ 2 * M * R.handle.cost := Nat.mul_le_mul_left _ h1
  have hstep : R.handle.ioCharge W + C.Q.ioCap W + C.R.ioCap W ≤ 6 * M * X := by
    have := h.codecQ; have := h.codecR
    have : 6 * M * R.handle.cost = 4 * M * R.handle.cost + 2 * M * R.handle.cost := by ring
    omega
  have hq := Nat.mul_le_mul_left q hstep
  have : 6 * M * (R.init.cost + q * X + R.finish.cost) =
      6 * M * R.init.cost + q * (6 * M * X) + 6 * M * R.finish.cost := by ring
  have : 4 * M * R.init.cost ≤ 6 * M * R.init.cost := Nat.mul_le_mul_right _ (by omega)
  have : 4 * M * R.finish.cost ≤ 6 * M * R.finish.cost := Nat.mul_le_mul_right _ (by omega)
  omega

variable {ch rIn2 : Ty S}

/-- Generic two-stage bound: `ioTotal q W ≤ 6 * M * totalCost q`. -/
theorem TwoStageCostedReduction.ioTotal_le {W M : ℕ} (h : IoCapHyps O I C W M)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (q : ℕ) :
    R.ioTotal q W ≤ 6 * M * R.totalCost q := by
  simp only [TwoStageCostedReduction.ioTotal, TwoStageCostedReduction.totalCost]
  have hc := fun {Γ t} (c : Comp O I Γ t) => Comp.ioCharge_le h.ops h.iface h.width c
  have hi := hc R.init
  have hf := hc R.finish
  have hH := max_aux' (hc R.handlePre) (hc R.handlePost)
  have hD := max_aux' (hc R.chDone) (hc R.resume)
  have h1 : 1 ≤ max R.handlePre.cost R.handlePost.cost :=
    (Comp.one_le_cost R.handlePre).trans (le_max_left _ _)
  set Hc := max R.handlePre.cost R.handlePost.cost
  set Dc := max R.chDone.cost R.resume.cost
  set X := max I.uCost (Hc + C.codecCost)
  have hX : Hc ≤ X := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hMX : 6 * M * Hc ≤ 6 * M * X := Nat.mul_le_mul_left _ hX
  have hM1 : 2 * M * 1 ≤ 2 * M * Hc := Nat.mul_le_mul_left _ h1
  have hstep : max (R.handlePre.ioCharge W) (R.handlePost.ioCharge W) + C.Q.ioCap W +
      C.R.ioCap W ≤ 6 * M * X := by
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

/-- Closure: an op count within `c` and an I/O charge within `6 * M` times the op count give the
headline time bound whenever `6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ 4`. -/
theorem time_le_timeBudget {cost io c W M : ℕ} (hc : cost ≤ c) (hio : io ≤ 6 * M * cost)
    (hM : 6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ 4) : cost + io ≤ timeBudget c W := by
  unfold timeBudget
  calc cost + io ≤ (6 * M + 1) * cost := by nlinarith
    _ ≤ (2 ^ 12 * (W + 1) ^ 4) * c := Nat.mul_le_mul hM hc
    _ = c * 2 ^ 12 * (W + 1) ^ 4 := by ring

/-- Single-stage headline time conjunct from the table hypotheses. -/
theorem CostedReduction.time_le_timeBudget {W M c : ℕ} (h : IoCapHyps O I C W M)
    (hM : 6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ 4) (R : CostedReduction O I G C rIn aIn aOut out)
    {q : ℕ} (hc : R.totalCost q ≤ c) : R.totalCost q + R.ioTotal q W ≤ timeBudget c W :=
  ReductionDsl.time_le_timeBudget hc (R.ioTotal_le h q) hM

/-- Two-stage headline time conjunct from the table hypotheses. -/
theorem TwoStageCostedReduction.time_le_timeBudget {W M c : ℕ} (h : IoCapHyps O I C W M)
    (hM : 6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ 4)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) {q : ℕ}
    (hc : R.totalCost q ≤ c) : R.totalCost q + R.ioTotal q W ≤ timeBudget c W :=
  ReductionDsl.time_le_timeBudget hc (R.ioTotal_le h q) hM

end ReductionDsl
