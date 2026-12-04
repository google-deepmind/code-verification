/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.CostAlg.RunCalls  -- proof-setup: allow-public-import

/-!
# G2 + G3 (reduction level): honest static site sums at the doubled run width

The headline predicates (`GRedBounded` / `GRed2Bounded`) give, for every `B`, the honest-time
conjunct `totalCost q + ioTotal q (runWidth c q B) ≤ timeBudget c (runWidth c q B)` and
`RunFits B (runWidth c q B)` on runs whose adversary values and target answers fit `B`.

`RunFits` bounds phase-boundary values by `W0 = runWidth c q B`. Inside a phase `p`, values fit
`W0 + p.cost + p.nq * B` (Size.lean, `Comp.fits_eval`), which is at most
`runWidth c q (2B+1) = 2 * runWidth c q B` whenever `p.cost, p.nq ≤ c` (`phaseWidth_le`; the phase
cost bounds against `totalCost` are `*_cost_le_totalCost`). There, G2 (`compExprs_ioCapped`) makes every
charged call `IoCapped`, and G3 (`redSum_honest_le`, `redSum2_honest_le`) bounds the honest site
sum. Instantiating the headline at `2B+1` gives

* `redSum_le_timeBudget_run` / `redSum2_le_timeBudget_run`:
  `redSum (honest κ (runWidth c q (2B+1))) … ≤ 16 * κ * timeBudget c (runWidth c q B)`.
-/
open ReductionDsl (CostedReduction GameCodec Iface Ops Sig TwoStageCostedReduction Ty timeBudget)

public section

namespace Computational.Proofs.ReductionDsl.CostAlg.RedHonest

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum compSum_honest_le redSum
  redSum_le_timeBudget SiteW)
open Computational.Proofs.ReductionDsl.CostAlg.RunCalls (runWidth_double timeBudget_two_mul_le)

set_option autoImplicit false

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction timeBudget)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- The headline run-local block width `2 * (costBudget + q + 1) * (B + 1)`. -/
@[expose] def runWidth (c q B : ℕ) : ℕ := 2 * (c + q + 1) * (B + 1)

theorem runWidth_two_mul_succ (c q B : ℕ) : runWidth c q (2 * B + 1) = 2 * runWidth c q B :=
  runWidth_double c q B

/-- Intra-phase width: boundary width plus phase cost and answer slack fits the doubled width. -/
theorem phaseWidth_le {W0 c q B k n : ℕ} (hW0 : W0 ≤ runWidth c q B) (hk : k ≤ c) (hn : n ≤ c) :
    W0 + k + n * B ≤ runWidth c q (2 * B + 1) := by
  rw [runWidth_two_mul_succ]
  have h1 : n * B ≤ c * B := Nat.mul_le_mul_right B hn
  have h2 : c * (B + 1) ≤ runWidth c q B := by
    unfold runWidth
    calc c * (B + 1) ≤ (2 * (c + q + 1)) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (c + q + 1) * (B + 1) := rfl
  have h3 : c * (B + 1) = c * B + c := by ring
  omega

private theorem mul_max_le (κ a b : ℕ) : κ * a ≤ κ * max a b ∧ κ * b ≤ κ * max a b :=
  ⟨Nat.mul_le_mul_left κ (le_max_left a b), Nat.mul_le_mul_left κ (le_max_right a b)⟩

variable {κ' : Type} {G : OracleSpec κ'} {C : GameCodec S G}

section Single

variable {rIn aIn aOut out : Ty S}

theorem init_cost_le_totalCost (R : CostedReduction O I G C rIn aIn aOut out) (q : ℕ) :
    R.init.cost ≤ R.totalCost q := by unfold ReductionDsl.CostedReduction.totalCost; omega

theorem finish_cost_le_totalCost (R : CostedReduction O I G C rIn aIn aOut out) (q : ℕ) :
    R.finish.cost ≤ R.totalCost q := by unfold ReductionDsl.CostedReduction.totalCost; omega

theorem handle_cost_le_totalCost (R : CostedReduction O I G C rIn aIn aOut out) {q : ℕ}
    (hq : 1 ≤ q) : R.handle.cost ≤ R.totalCost q := by
  have h1 : R.handle.cost ≤ max I.uCost (R.handle.cost + C.codecCost) :=
    le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have h2 : max I.uCost (R.handle.cost + C.codecCost) ≤
      q * max I.uCost (R.handle.cost + C.codecCost) := Nat.le_mul_of_pos_left _ hq
  unfold ReductionDsl.CostedReduction.totalCost; omega

/-- **Single-stage wrapper.** From the headline's honest-time conjunct (for every `B`), the
honest static site sum at the doubled run width is at most `16 * κ * timeBudget c (runWidth c q B)`. -/
theorem redSum_le_timeBudget_run (κ c q B : ℕ) {uW cW : ℕ} (hu : uW ≤ κ * I.uCost)
    (hcW : cW ≤ κ * (C.codecCost + C.Q.ioCap (runWidth c q (2 * B + 1)) +
      C.R.ioCap (runWidth c q (2 * B + 1))))
    (R : CostedReduction O I G C rIn aIn aOut out)
    (hTime : ∀ B : ℕ, R.totalCost q + R.ioTotal q (runWidth c q B) ≤ timeBudget c (runWidth c q B)) :
    redSum (SiteW.honest κ (runWidth c q (2 * B + 1))) uW cW R q ≤
      16 * κ * timeBudget c (runWidth c q B) := by
  have h := redSum_le_timeBudget κ (runWidth c q (2 * B + 1)) c hu hcW R q (hTime (2 * B + 1))
  rw [runWidth_two_mul_succ] at h ⊢
  have h2 := Nat.mul_le_mul_left κ (timeBudget_two_mul_le c (runWidth c q B))
  rw [Nat.mul_left_comm, ← Nat.mul_assoc] at h2
  exact h.trans h2

end Single

section TwoStage

variable {rIn aIn aOut ch rIn2 out : Ty S}

/-- Two-stage static site sum: `init`, `q` handled queries (`max` of forwarded coin `uW` and
`max handlePre handlePost` plus codec `cW`), `max chDone resume`, and `finish`. -/
@[expose] def redSum2 (w : SiteW O I) (uW cW : ℕ) (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (q : ℕ) : ℕ :=
  compSum w R.init + q * max uW (max (compSum w R.handlePre) (compSum w R.handlePost) + cW) +
    max (compSum w R.chDone) (compSum w R.resume) + compSum w R.finish

theorem redSum2_honest_le (κ W : ℕ) {uW cW : ℕ} (hu : uW ≤ κ * I.uCost)
    (hcW : cW ≤ κ * (C.codecCost + C.Q.ioCap W + C.R.ioCap W))
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (q : ℕ) :
    redSum2 (SiteW.honest κ W) uW cW R q ≤ κ * (R.totalCost q + R.ioTotal q W) := by
  have hi := compSum_honest_le κ W R.init
  have hpre := compSum_honest_le κ W R.handlePre
  have hpost := compSum_honest_le κ W R.handlePost
  have hch := compSum_honest_le κ W R.chDone
  have hres := compSum_honest_le κ W R.resume
  have hf := compSum_honest_le κ W R.finish
  unfold redSum2 ReductionDsl.TwoStageCostedReduction.totalCost ReductionDsl.TwoStageCostedReduction.ioTotal
  generalize hX : max I.uCost (max R.handlePre.cost R.handlePost.cost + C.codecCost) = X
  generalize hY : max (R.handlePre.ioCharge W) (R.handlePost.ioCharge W) + C.Q.ioCap W +
    C.R.ioCap W = Y
  have hper : max uW (max (compSum (SiteW.honest κ W) R.handlePre)
      (compSum (SiteW.honest κ W) R.handlePost) + cW) ≤ κ * X + κ * Y := by
    have hx1 : I.uCost ≤ X := hX ▸ le_max_left _ _
    have hx2 : R.handlePre.cost + C.codecCost ≤ X :=
      hX ▸ le_trans (Nat.add_le_add_right (le_max_left _ _) _) (le_max_right _ _)
    have hx3 : R.handlePost.cost + C.codecCost ≤ X :=
      hX ▸ le_trans (Nat.add_le_add_right (le_max_right _ _) _) (le_max_right _ _)
    have hy2 : R.handlePre.ioCharge W + C.Q.ioCap W + C.R.ioCap W ≤ Y := by
      rw [← hY]; have := le_max_left (R.handlePre.ioCharge W) (R.handlePost.ioCharge W); omega
    have hy3 : R.handlePost.ioCharge W + C.Q.ioCap W + C.R.ioCap W ≤ Y := by
      rw [← hY]; have := le_max_right (R.handlePre.ioCharge W) (R.handlePost.ioCharge W); omega
    have k1 := Nat.mul_le_mul_left κ hx1
    have k2 := Nat.mul_le_mul_left κ hx2
    have k3 := Nat.mul_le_mul_left κ hx3
    have k4 := Nat.mul_le_mul_left κ hy2
    have k5 := Nat.mul_le_mul_left κ hy3
    simp only [Nat.mul_add] at k2 k3 k4 k5 hpre hpost hcW
    refine max_le (by omega) ?_
    have : max (compSum (SiteW.honest κ W) R.handlePre) (compSum (SiteW.honest κ W) R.handlePost)
        ≤ κ * X + κ * Y - cW := max_le (by omega) (by omega)
    omega
  have hq := Nat.mul_le_mul_left q hper
  have eq1 : q * (κ * X + κ * Y) = κ * (q * X) + κ * (q * Y) := by ring
  have hmax : max (compSum (SiteW.honest κ W) R.chDone) (compSum (SiteW.honest κ W) R.resume) ≤
      κ * max R.chDone.cost R.resume.cost + κ * max (R.chDone.ioCharge W) (R.resume.ioCharge W) := by
    have a1 := mul_max_le κ R.chDone.cost R.resume.cost
    have a2 := mul_max_le κ (R.chDone.ioCharge W) (R.resume.ioCharge W)
    simp only [Nat.mul_add] at hch hres
    exact max_le (by omega) (by omega)
  simp only [Nat.mul_add] at hi hf ⊢
  omega

theorem init2_cost_le_totalCost (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (q : ℕ) : R.init.cost ≤ R.totalCost q := by unfold ReductionDsl.TwoStageCostedReduction.totalCost; omega

theorem finish2_cost_le_totalCost (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (q : ℕ) : R.finish.cost ≤ R.totalCost q := by unfold ReductionDsl.TwoStageCostedReduction.totalCost; omega

theorem chDone_cost_le_totalCost (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (q : ℕ) : R.chDone.cost ≤ R.totalCost q := by
  have := le_max_left R.chDone.cost R.resume.cost
  unfold ReductionDsl.TwoStageCostedReduction.totalCost; omega

theorem resume_cost_le_totalCost (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (q : ℕ) : R.resume.cost ≤ R.totalCost q := by
  have := le_max_right R.chDone.cost R.resume.cost
  unfold ReductionDsl.TwoStageCostedReduction.totalCost; omega

theorem handlePre_cost_le_totalCost (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    {q : ℕ} (hq : 1 ≤ q) : R.handlePre.cost ≤ R.totalCost q := by
  have h1 : R.handlePre.cost ≤ max I.uCost (max R.handlePre.cost R.handlePost.cost + C.codecCost) :=
    le_trans (le_trans (le_max_left _ _) (Nat.le_add_right _ _)) (le_max_right _ _)
  have h2 := Nat.le_mul_of_pos_left (max I.uCost (max R.handlePre.cost R.handlePost.cost +
    C.codecCost)) hq
  unfold ReductionDsl.TwoStageCostedReduction.totalCost; omega

theorem handlePost_cost_le_totalCost (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    {q : ℕ} (hq : 1 ≤ q) : R.handlePost.cost ≤ R.totalCost q := by
  have h1 : R.handlePost.cost ≤ max I.uCost (max R.handlePre.cost R.handlePost.cost + C.codecCost) :=
    le_trans (le_trans (le_max_right _ _) (Nat.le_add_right _ _)) (le_max_right _ _)
  have h2 := Nat.le_mul_of_pos_left (max I.uCost (max R.handlePre.cost R.handlePost.cost +
    C.codecCost)) hq
  unfold ReductionDsl.TwoStageCostedReduction.totalCost; omega

/-- **Two-stage wrapper** (shape of `GRed2Bounded`'s honest-time conjunct). -/
theorem redSum2_le_timeBudget_run (κ c q B : ℕ) {uW cW : ℕ} (hu : uW ≤ κ * I.uCost)
    (hcW : cW ≤ κ * (C.codecCost + C.Q.ioCap (runWidth c q (2 * B + 1)) +
      C.R.ioCap (runWidth c q (2 * B + 1))))
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (hTime : ∀ B : ℕ, R.totalCost q + R.ioTotal q (runWidth c q B) ≤ timeBudget c (runWidth c q B)) :
    redSum2 (SiteW.honest κ (runWidth c q (2 * B + 1))) uW cW R q ≤
      16 * κ * timeBudget c (runWidth c q B) := by
  have h := (redSum2_honest_le κ (runWidth c q (2 * B + 1)) hu hcW R q).trans
    (Nat.mul_le_mul_left κ (hTime (2 * B + 1)))
  rw [runWidth_two_mul_succ] at h ⊢
  have h2 := Nat.mul_le_mul_left κ (timeBudget_two_mul_le c (runWidth c q B))
  rw [Nat.mul_left_comm, ← Nat.mul_assoc] at h2
  exact h.trans h2

end TwoStage

end Computational.Proofs.ReductionDsl.CostAlg.RedHonest
