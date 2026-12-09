/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Security.Auth.Game
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Specifications.Assumptions.Assumptions

/-!
# DSL-free PQXDH advantage bounds, query classifiers, and step budgets

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md`. Every definition except the static
`pqxdhKeyIndAdvantageBoundδ` (9 of 10, including `pqxdhKeyIndAdvantageBoundActiveδ` which adds
`kemDecapsFailureTermActive`) is unfolded by the promoted word-RAM headline statements
(`Pqxdh/Security/HeadlineClean.lean`, `Composition/HeadlineClean.lean`,
`LibsignalCli/HeadlineKeygenClean.lean`, `LibsignalCli/HeadlineClean.lean`). Imports nothing from
`Proofs/ReductionDsl/`.

* Advantage bounds and query budgets: `pqxdhKeyIndAdvantageBoundδ`,
  `pqxdhKeyIndAdvantageBoundActiveδ`, `pqxdhAuthAdvantageBoundδ`, and `authGdhQueryBudget`.
* Query classifiers and per-kind caps: `keyIndQueryKind`, `keyIndKindCounts`, `authQueryKind`,
  and `authKindCounts`.
* Abstract per-run cost budgets: `stepCostBudgetRAM` and `stepCostBudgetSplitRAM`, scaled by
  `ramTime c q n = 2 ^ 16 · c + 1024 · (q + 1)(n + 1) + 1024` (`MainSecurity/RAMCore.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace SignalPqxdh.Security

open scoped ENNReal
open SignalPqxdh

/-! ## 1. Advantage bounds -/

/-- Static key-indistinguishability bound `pqxdhKeyIndBound` plus `kemDecapsFailureTerm S δ`. -/
noncomputable def pqxdhKeyIndAdvantageBoundδ (S : Setup) (δ : ℝ≥0∞)
    (epsSig epsKemShCr epsGapDh : ℝ≥0∞) : ℝ≥0∞ :=
  pqxdhKeyIndBound S epsSig epsKemShCr epsGapDh + kemDecapsFailureTerm S δ

/-- Activity-bounded key-indistinguishability bound under a δ-correct KEM for online non-RO query
budget `q_on`. -/
noncomputable def pqxdhKeyIndAdvantageBoundActiveδ (S : Setup) (q_on : Nat) (δ : ℝ≥0∞)
    (epsSig epsKemShCr epsGapDh : ℝ≥0∞) : ℝ≥0∞ :=
  pqxdhKeyIndBoundActive S q_on epsSig epsKemShCr epsGapDh +
    kemDecapsFailureTermActive S q_on δ

/-- Advantage bound for `Auth` under a δ-correct KEM: `pqxdhAuthBound` plus a single
    `kemDecapsFailureTerm S δ` across all KEM decapsulations in the game. -/
noncomputable def pqxdhAuthAdvantageBoundδ (S : Setup) (q_roRoot : ℕ) (δ : ℝ≥0∞)
    (epsSig epsKemShCr epsGapDh epsPrfCk epsPrfMsgKeys epsAeadCpa epsPrfHmac : ℝ≥0∞) : ℝ≥0∞ :=
  pqxdhAuthBound S q_roRoot epsSig epsKemShCr epsGapDh epsPrfCk epsPrfMsgKeys epsAeadCpa
      epsPrfHmac +
    kemDecapsFailureTerm S δ

/-- Semantic DDH-query budget for the `sig` and `gdh` reductions in `Auth`: bilinear
    random-oracle-by-session consistency checks (`(4 · M_ro + M_root) · M_sess`) plus distinct
    session-pair checks (`3 · M_sess · (M_sess - 1)`), capped at `5 · q_total²`, together with
    `q_total + N_dh + N_sess_tot` final-extraction queries. Because only online queries create
    sessions, `M_sess` is clamped at `min (min b.q_on b.q_total) S.N_sess_tot`. -/
def authGdhQueryBudget (S : Setup) (b : QueryBudget) : Nat :=
  let M_ro := min b.q_ro b.q_total
  let M_root := min b.q_roRoot b.q_total
  let M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  min (5 * b.q_total ^ 2)
      ((4 * M_ro + M_root) * M_sess + 3 * M_sess * (M_sess - 1)) +
    b.q_total + S.N_dh + S.N_sess_tot

/-! ## 2. Query classifiers and per-kind caps -/

/-- Classifies `KeyIndQuery` into online queries (`0`, matching `isKeyIndOnlineQuery`) and offline
    `.roQuery` random-oracle queries (`1`) for per-kind step-cost accounting. -/
def keyIndQueryKind {S : Setup} : KeyIndQuery S → Fin 2
  | .roQuery _ => 1
  | _ => 0

/-- Per-kind query caps for a `b`-bounded `KeyIndAdversary`: `min b.q_on b.q_total` online queries
    (`0`) and `min b.q_ro b.q_total` random-oracle queries (`1`). -/
def keyIndKindCounts (b : QueryBudget) : Fin 2 → ℕ
  | 0 => min b.q_on b.q_total
  | 1 => min b.q_ro b.q_total

/-- Classifies `AuthQuery` into online queries (`0`, matching `isAuthOnlineQuery`) and offline
    random-oracle queries `.roQuery` and `.roRootQuery` (`1`) for per-kind step-cost accounting. -/
def authQueryKind {S : Setup} : AuthQuery S → Fin 2
  | .roQuery _       => 1
  | .roRootQuery _ _ => 1
  | _                => 0

/-- Per-kind query caps for a `b`-bounded `AuthAdversary`: `min b.q_on b.q_total` online queries
    (`0`) and `min (b.q_ro + b.q_roRoot) b.q_total` random-oracle queries (`1`). -/
def authKindCounts (b : QueryBudget) : Fin 2 → ℕ
  | 0 => min b.q_on b.q_total
  | 1 => min (b.q_ro + b.q_roRoot) b.q_total

/-! ## 3. Abstract per-run cost budgets -/

/-- Uniform polynomial per-run cost budget of the PQXDH reductions at query budget `b`, with lead
`2^16 + 64·(authMaxWireLen−32)`. -/
def stepCostBudgetRAM (S : Setup) (b : QueryBudget) : Nat :=
  let M_dh := min b.q_total S.N_dh
  let M_sess := min b.q_total S.N_sess_tot
  (2 ^ 16 + 64 * ((authMaxWireLen : Nat) - 32)) * (b.q_total + 1) * (b.q_total + 1) +
    2 ^ 15 * (b.q_total + 1) * (M_dh + M_sess) +
    2 ^ 10 * (b.q_total + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
    2 ^ 11 * M_dh ^ 2 + 2 ^ 8 * M_dh * M_sess

/-- Per-run cost budget when at most `M_on = min b.q_on b.q_total` online and
`M_off = min q_off b.q_total` offline random-oracle queries are handled: quadratic in `M_on` and
linear in `M_off` (up to the logarithm), with lead `2^16 + 64·(authMaxWireLen−32)`. -/
def stepCostBudgetSplitRAM (S : Setup) (b : QueryBudget) (q_off : Nat) : Nat :=
  let M_on := min b.q_on b.q_total
  let M_off := min q_off b.q_total
  let M_dh := min M_on S.N_dh
  let M_sess := min M_on S.N_sess_tot
  (2 ^ 16 + 64 * ((authMaxWireLen : Nat) - 32)) * (M_on + 1) * (M_on + 1) +
    2 ^ 15 * (M_on + 1) * (M_dh + M_sess) +
    2 ^ 10 * (M_on + M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
    2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) +
    2 ^ 13 * M_off * M_on +
    2 ^ 11 * M_dh ^ 2 + 2 ^ 8 * M_dh * M_sess

end SignalPqxdh.Security
