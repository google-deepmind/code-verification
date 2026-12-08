/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module -- shake: keep-all

public import Computational.Proofs.Tactics.WramOmegaDefs
public import Computational.Proofs.Tactics.WramOmega -- proof-setup: allow-public-import
public import Computational.Proofs.Tactics.StrideOmega -- proof-setup: allow-public-import
public import Computational.Proofs.Tactics.Fits -- proof-setup: allow-public-import
public import Computational.Proofs.Tactics.UpdateSimp -- proof-setup: allow-public-import
public import Computational.Proofs.Tactics.OptionMatch -- proof-setup: allow-public-import
public import Computational.Proofs.Tactics.SuppCasesDefs
public import Computational.Proofs.Tactics.SuppCases -- proof-setup: allow-public-import
public import Computational.Proofs.Tactics.PMFSwap -- proof-setup: allow-public-import
public import Computational.Proofs.Tactics.ENNRealToRealDefs
public import Computational.Proofs.Tactics.ENNRealToReal -- proof-setup: allow-public-import
public import Computational.Proofs.Tactics.GameHop -- proof-setup: allow-public-import

/-!
# Computational Proof Tactic Suite Barrel

Re-exports the `cslib-frontier`-adapted proof tactics for `Computational/Proofs/`:

* `UpdateSimp`: linear-time `update_simp` (and `reduceUpdate` simproc) for chained/conditional
  `Function.update` without exponential `split_ifs`.
* `SuppCases`: `supp_cases` / `supp_norm` for Mathlib `PMF` and VCVio `OracleComp` / `ProbComp`.
* `PMFSwap`: `pmf_swap` / `pmf_hoist` for independent `PMF.bind`, `EvalDistEq`, and `𝒟[·]` chains.
* `GameHop`: `game_trans` and `peel_binds` for `Measure.boolDist`, `measureETVDist`,
  `measureTVDist`, `EvalDistEq`, `𝒟[·]`, and `PMF`.
* `ENNRealToReal`: `ennreal_to_real` / `ennreal_toReal` with `finiteness` rules for `PMF`,
  `Measure`, `boolDist`, `boolBias`, and `measureETVDist`.
* `OptionMatch`: `option_match_to_elim` rewriting `Option` matches and combinators to `Option.elim`.
* `Fits` / `WramOmega` / `StrideOmega`: Word-RAM arithmetic (`fits`, `wram_omega`, `stride_omega`,
  `@[wram_arith]`, `reduceFits`).
-/
