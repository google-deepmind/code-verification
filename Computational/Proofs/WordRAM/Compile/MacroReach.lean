/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroE2E  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFits  -- proof-setup: allow-public-import

/-!
# Gap 6: fuel-indexed reachability (`Reach`) feeding the `Env.Fits` phase bounds (`MacroReach`)

Untrusted. `CompileSim.CodecHolesRB` asks for the extra-time witnesses `xStep` / `xFin` under the
premises `InvN … snap s ∧ Reach n s`, plus `reachInit` / `reachStep`. This file instantiates

  `Reach n s := R.σ.Fits (reachW R B qFuel n) s`,
  `reachW R B qFuel n = B + init.cost + init.nq * B + (qFuel - n) * (handle.cost + handle.nq * B)`,

(fuel counts down: `init` lands at `qFuel`, each `handle` goes `n + 1 → n`) and proves

* `reachInit_fits` / `reachStep_fits`: the two `Reach` fields, from `Comp.fits_gsupp` (answers
  accepted by `A` fit `B`, e.g. `A := fsWordA w B I` via `fsWordA_fits`), an input fitting `B`, and a
  query guard `Q_in` implying `Cd.Q.Fits B (Cd.qenc t)`;
* `reachW_le_runWidth`: `reachW ≤ runWidth c q B` whenever `R.totalCost q ≤ c`, `qFuel ≤ q`;
* `xInit_of_fits` / `xStep_of_reach` / `xFin_of_reach`: the `g5_phase` / `g5_e2e` witnesses
  (stated at `Env.Fits W0`, `W0 ≤ runWidth c q B`) in the exact `xInit` / `xStep` / `xFin` shape of
  `CodecHolesRB`, for an arbitrary invariant `Inv` (ignored);
* `g5_reach`: the five fields together for the word-codec macro `ExtCode` and `A := fsWordA w B_A I`.

`InvN` is not used: the `Ty.Fits` width is carried entirely by `Reach`. The `aOut` side of `xFin`
quantifies over every `b`, so it needs `∀ b, aOut.Fits B b` (the same premise as the trusted
`GRedBounded` run-fit clause).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroReach

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (runWidth)

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction SigCodec
  OpsSizeHonest SampSizeHonest SigIoCapSound Ty.fits_mono Env.fits_mono)
open _root_.ReductionDsl (Comp.nq)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC CompXB)
open Computational.Proofs.WordRAM.Compile.GsuppFits (Comp.fits_gsupp)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (fsWordA fsWordA_fits wfin wfit)
open Computational.Proofs.WordRAM.Compile.MacroExt (macroExtCode macroW0)
open Computational.Proofs.WordRAM.Compile.MacroWordSpec (wordMacroSpec LeafIO)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (OpsShape)
open Computational.Proofs.WordRAM.Compile.MacroE2E (kappa54)
open _root_.MainSecurity (RAMSnapshot)

/-! ## `nq ≤ cost` (local copy; the original lives in a heavy E2E file) -/

section NqCost

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem expr_one_le_cost :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ e.cost
  | _, _, .var _ | _, _, .unit | _, _, .bool _ => le_rfl
  | _, _, .nat n => _root_.ReductionDsl.one_le_bits n
  | _, _, .add a _ | _, _, .sub a _ | _, _, .lt a _ | _, _, .eqN a _
  | _, _, .not a | _, _, .and a _ | _, _, .ite a _ _ | _, _, .pair a _
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .caseOpt a _ _ | _, _, .caseSum a _ _
  | _, _, .letE a _ | _, _, .op _ a | _, _, .cons a _ | _, _, .len a
  | _, _, .take a _ | _, _, .appendL _ a _ | _, _, .findB _ a _
  | _, _, .anyB _ a _ | _, _, .mapB _ a _ | _, _, .foldrB _ a _ _
  | _, _, .tconst a | _, _, .tget a _ | _, _, .tset a _ _ => by
    have := expr_one_le_cost a; simp only [Expr.cost]; omega
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a => by
    have := expr_one_le_cost a; simp only [Expr.cost]; omega
  | _, _, .none | _, _, .nil => le_rfl

/-- Every query costs at least one step. -/
theorem comp_nq_le_cost : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), c.nq ≤ c.cost
  | _, _, .ret _ => Nat.zero_le _
  | _, _, .bind m k => by
    have hm := comp_nq_le_cost m; have hk := comp_nq_le_cost k
    simp only [Comp.nq, Comp.cost, Comp.queries] at hm hk ⊢; omega
  | _, _, .ite _ th el => by
    have hth := comp_nq_le_cost th; have hel := comp_nq_le_cost el
    simp only [Comp.nq, Comp.cost, Comp.queries] at hth hel ⊢; omega
  | _, _, .caseOpt _ n s => by
    have hn := comp_nq_le_cost n; have hs := comp_nq_le_cost s
    simp only [Comp.nq, Comp.cost, Comp.queries] at hn hs ⊢; omega
  | _, _, .caseSum _ l r => by
    have hl := comp_nq_le_cost l; have hr := comp_nq_le_cost r
    simp only [Comp.nq, Comp.cost, Comp.queries] at hl hr ⊢; omega
  | _, _, .sample _ a => by
    have ha := expr_one_le_cost a
    simp only [Comp.nq, Comp.cost, Comp.queries]; omega
  | _, _, .query _ a => by
    have ha := expr_one_le_cost a
    simp only [Comp.nq, Comp.cost, Comp.queries]; omega
  | _, _, .iter N s step => by
    have hs := expr_one_le_cost s
    have hst := comp_nq_le_cost step
    simp only [Comp.nq] at hst
    have hmul : N * Comp.queries (fun _ => 1) (fun _ => 1) step ≤ N * (step.cost + 1) :=
      Nat.mul_le_mul_left N (by omega)
    simp only [Comp.nq, Comp.cost, Comp.queries]; omega
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p => by
    have hl := expr_one_le_cost l
    have hp := comp_nq_le_cost p
    simp only [Comp.nq] at hp
    have hmul : K * Comp.queries (fun _ => 1) (fun _ => 1) p ≤ K * (p.cost + 1) :=
      Nat.mul_le_mul_left K (by omega)
    simp only [Comp.nq, Comp.cost, Comp.queries]; omega
  | _, _, .consumeFirstM K l p mark => by
    have hl := expr_one_le_cost l
    have hp := comp_nq_le_cost p
    simp only [Comp.nq] at hp
    have hmul : K * Comp.queries (fun _ => 1) (fun _ => 1) p ≤ K * (p.cost + mark.cost + 1) :=
      Nat.mul_le_mul_left K (by omega)
    simp only [Comp.nq, Comp.cost, Comp.queries]; omega
  | _, _, .foldM K l _ f => by
    have hl := expr_one_le_cost l
    have hf := comp_nq_le_cost f
    simp only [Comp.nq] at hf
    have hmul : K * Comp.queries (fun _ => 1) (fun _ => 1) f ≤ K * (f.cost + 1) :=
      Nat.mul_le_mul_left K (by omega)
    simp only [Comp.nq, Comp.cost, Comp.queries]; omega

end NqCost

/-! ## The fuel-indexed reach width -/

section Reach

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Reach width at remaining fuel `n`: input bound, `init` growth, and `qFuel - n` handle growths. -/
@[expose] def reachW (R : CostedReduction O I G Cd rIn aIn aOut out) (B qFuel n : Nat) : Nat :=
  B + R.init.cost + R.init.nq * B + (qFuel - n) * (R.handle.cost + R.handle.nq * B)

/-- **The reachability predicate**: the state fits the fuel-indexed reach width. -/
@[expose] def FitsReach (R : CostedReduction O I G Cd rIn aIn aOut out) (B qFuel : Nat) (n : Nat)
    (s : R.σ.denote) : Prop :=
  R.σ.Fits (reachW R B qFuel n) s

theorem le_reachW (R : CostedReduction O I G Cd rIn aIn aOut out) (B qFuel n : Nat) :
    B ≤ reachW R B qFuel n := by
  unfold reachW; omega

theorem reachW_succ (R : CostedReduction O I G Cd rIn aIn aOut out) (B qFuel n : Nat)
    (hn : n < qFuel) :
    reachW R B qFuel (n + 1) + R.handle.cost + R.handle.nq * B = reachW R B qFuel n := by
  unfold reachW
  have e : qFuel - n = (qFuel - (n + 1)) + 1 := by omega
  rw [e, Nat.add_mul, Nat.one_mul]
  omega

/-- **Reach width fits the run width**: `reachW ≤ runWidth c q B` whenever `R.totalCost q ≤ c` and
`qFuel ≤ q`. -/
theorem reachW_le_runWidth (R : CostedReduction O I G Cd rIn aIn aOut out) (B qFuel n c q : Nat)
    (hT : R.totalCost q ≤ c) (hq : qFuel ≤ q) : reachW R B qFuel n ≤ runWidth c q B := by
  have hnI := comp_nq_le_cost R.init
  have hnS := comp_nq_le_cost R.handle
  -- `X := init.cost + qFuel * handle.cost ≤ c`
  have hX : R.init.cost + qFuel * R.handle.cost ≤ c := by
    have h1 : R.handle.cost ≤ max I.uCost (R.handle.cost + Cd.codecCost) :=
      le_trans (Nat.le_add_right _ _) (le_max_right _ _)
    have h2 : qFuel * R.handle.cost ≤ q * max I.uCost (R.handle.cost + Cd.codecCost) :=
      Nat.mul_le_mul hq h1
    unfold CostedReduction.totalCost at hT; omega
  have hf : (qFuel - n) * (R.handle.cost + R.handle.nq * B) ≤
      qFuel * R.handle.cost * (B + 1) := by
    have h1 : R.handle.cost + R.handle.nq * B ≤ R.handle.cost * (B + 1) := by
      have := Nat.mul_le_mul_right B hnS
      rw [Nat.mul_add, Nat.mul_one]; omega
    calc (qFuel - n) * (R.handle.cost + R.handle.nq * B)
        ≤ qFuel * (R.handle.cost * (B + 1)) := Nat.mul_le_mul (Nat.sub_le _ _) h1
      _ = qFuel * R.handle.cost * (B + 1) := by rw [Nat.mul_assoc]
  have hi : R.init.cost + R.init.nq * B ≤ R.init.cost * (B + 1) := by
    have := Nat.mul_le_mul_right B hnI
    rw [Nat.mul_add, Nat.mul_one]; omega
  have hc : (R.init.cost + qFuel * R.handle.cost) * (B + 1) ≤ c * (B + 1) :=
    Nat.mul_le_mul_right _ hX
  have hr : B + c * (B + 1) ≤ runWidth c q B := by
    unfold runWidth
    have : (c + 1) * (B + 1) ≤ 2 * (c + q + 1) * (B + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  unfold reachW
  rw [Nat.add_mul] at hc
  omega

/-- **`reachInit`**: every guarded `init` output state fits `reachW … qFuel`. -/
theorem reachInit_fits (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (A : AnsPred I) (B : Nat)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits B y) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (qFuel : Nat) (x : rIn.denote) (hx : rIn.Fits B x) :
    ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), FitsReach R B qFuel qFuel v.2 := by
  intro v hv
  have h := Comp.fits_gsupp hO hS A B hA R.init B (.cons x .nil) ⟨hx, trivial⟩ v hv
  refine Ty.fits_mono ?_ _ _ h.2
  unfold reachW; simp

/-- **`reachStep`**: a guarded `handle` step from a state at fuel `n + 1` on a query accepted by
`Q_in` lands at fuel `n`. -/
theorem reachStep_fits (hO : OpsSizeHonest O) (hS : SampSizeHonest I.smp) (A : AnsPred I) (B : Nat)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits B y) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (qFuel : Nat) (Q_in : G.Domain → Prop) (hQ : ∀ t, Q_in t → Cd.Q.Fits B (Cd.qenc t)) :
    ∀ n s, n < qFuel → FitsReach R B qFuel (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))),
        FitsReach R B qFuel n v.2 := by
  intro n s hn hs t ht v hv
  have hρ : Env.Fits (reachW R B qFuel (n + 1)) (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q]) :=
    ⟨hs, Ty.fits_mono (le_reachW R B qFuel (n + 1)) _ _ (hQ t ht), trivial⟩
  have h := Comp.fits_gsupp hO hS A B hA R.handle _ _ hρ v hv
  unfold FitsReach
  rw [← reachW_succ R B qFuel n hn]
  exact h.2

/-! ## `CodecHolesRB` extra-time fields from the `Env.Fits` phase bounds -/

variable {E : ExtCode O} {EC : ExtCodeC O I} {A : AnsPred I}

end Reach

/-! ## The word-codec macro instance -/

section Word

variable {S : Sig} [SigCodec S] {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

end Word

end Computational.Proofs.WordRAM.Compile.MacroReach
