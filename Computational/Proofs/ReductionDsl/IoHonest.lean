/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.IoCharge

/-!
# Width-Uniform I/O Honesty of Shared Tables

`IoHonest O I C` packages the table-level hypotheses of `IoCharge` (`IoCapHyps` and the cap
inequality `6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ 4`) uniformly in the value width `W`. It depends only
on the shared tables `O`, `I`, `C`, not on any reduction, so one proof per table family closes the
honest-time conjunct `totalCost q + ioTotal q W ≤ timeBudget c W` of every reduction over those
tables at every width from its op-count bound `totalCost q ≤ c`. Width-uniformity is what lets
budget-monotonicity lemmas move that conjunct to a larger `costBudget`, whose run width
`2 * (costBudget + q + 1) * (B + 1)` also grows.
-/

public section

namespace ReductionDsl

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec S G}

/-- At every width `W` some cap `M` satisfies `IoCapHyps O I C W M` and
`6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ 4`. -/
@[expose] def IoHonest (O : Ops S) (I : Iface S T) (C : GameCodec S G) : Prop :=
  ∀ W : ℕ, ∃ M : ℕ, IoCapHyps O I C W M ∧ 6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ 4

/-- Canonical width-dependent cap `682 * (W + 1) ^ 4`, the largest multiple of `(W + 1) ^ 4` with
`6 * M + 1 ≤ 2 ^ 12 * (W + 1) ^ 4`. -/
@[expose] def ioM (W : ℕ) : ℕ := 682 * (W + 1) ^ 4

theorem six_ioM_add_one_le (W : ℕ) : 6 * ioM W + 1 ≤ 2 ^ 12 * (W + 1) ^ 4 := by
  unfold ioM
  have : 1 ≤ (W + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos W)
  omega

theorem succ_le_ioM (W : ℕ) : W + 1 ≤ ioM W := by
  unfold ioM
  have : W + 1 ≤ (W + 1) ^ 4 :=
    Nat.le_self_pow (by decide) (W + 1)
  omega

/-- `IoHonest` from per-table caps at the canonical cap `ioM W`, so the operator, interface, and
codec obligations can be proved separately (and shared across reductions over the same tables). -/
theorem IoHonest.of_parts (hO : ∀ W, OpsIoCapped O W (ioM W))
    (hI : ∀ W, IfaceIoCapped I W (ioM W)) (hQ : ∀ W, C.Q.ioCap W ≤ ioM W)
    (hR : ∀ W, C.R.ioCap W ≤ ioM W) : IoHonest O I C :=
  fun W => ⟨ioM W, ⟨hO W, hI W, hQ W, hR W, succ_le_ioM W⟩, six_ioM_add_one_le W⟩

variable {rIn aIn aOut out ch rIn2 : Ty S}

/-- Single-stage honest-time conjunct at any width from `IoHonest` and the op-count bound. -/
theorem CostedReduction.time_le_timeBudget_of_ioHonest (hIo : IoHonest O I C)
    (R : CostedReduction O I G C rIn aIn aOut out) {q c : ℕ} (hc : R.totalCost q ≤ c)
    (W : ℕ) : R.totalCost q + R.ioTotal q W ≤ timeBudget c W := by
  obtain ⟨M, h, hM⟩ := hIo W
  exact R.time_le_timeBudget h hM hc

/-- Two-stage honest-time conjunct at any width from `IoHonest` and the op-count bound. -/
theorem TwoStageCostedReduction.time_le_timeBudget_of_ioHonest (hIo : IoHonest O I C)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) {q c : ℕ}
    (hc : R.totalCost q ≤ c) (W : ℕ) : R.totalCost q + R.ioTotal q W ≤ timeBudget c W := by
  obtain ⟨M, h, hM⟩ := hIo W
  exact R.time_le_timeBudget h hM hc

end ReductionDsl
