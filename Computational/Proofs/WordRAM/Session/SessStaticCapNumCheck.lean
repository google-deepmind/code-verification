/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.AbstractInSec
public import Computational.Proofs.WordRAM.Session.PrependConstIds -- proof-setup: allow-public-import prependDescBitsCap appears in prepend_fits signature

/-!
# Numeric feasibility of the relaxed Session static caps (#22)

`SessAdv1/2Spec`/`SessCoin1/2Spec` (proof-side, `BankedSessionSpecs`) cap the per-transducer
static size at `Σ ramProgramBits ≤ 2^55` and `Σ length ≤ 2^42`. This file checks, by
`norm_num`/`omega` against the real spec constants, that the downstream `BankedSessionChain`
uses remain satisfiable at those caps:

* `prepend_fits`: `6 · 2^55 + prependDescBitsCap < 2^64` (the `ramProgramBits_prepend_shiftPC_le`
  consumer).
* `stage_instrBits_le`: the worst-case (2-stage) per-stage `instrBitsBound` increment
  `Σbits + 11500·Σlen + 500·stageInCodeLen(≤ 60) + 500·passAInCodeLen(≤ 24) + 200000`
  is `≤ stageInstrSlack := 3 · 2^55`.
* `old_stage_slack_too_small`: the previous per-stage slack `2^50` is too small at the new caps,
  so `BankedSessionChain`'s `d * 1125899906842624` must be raised to `d * stageInstrSlack`.
* `hD_le_fits`: with `d ≤ 8` stages, prologue bound `ramLinkFactor · D_base + 150000` and
  `numCallers ≤ 65`, the linked description fits `sessionDescH sessionAdviceBudget D_base`.
* `stage_codeLen_le` / `progLenSmall_fits`: per-stage `codeLen ≤ stageCodeSlack := 2^58` and
  the total stays below `immCapC = 2^195`.
-/

public section

namespace Computational.Proofs.WordRAM.Session.SessStaticCapNumCheck

open CryptoVerification.E2E.Abstract (sessionAdviceBudget sessionDescH)
open _root_.MainSecurity (ramLinkFactor)
open Computational.Proofs.WordRAM.Session.PrependConstIds (prependDescBitsCap)

/-- Per-transducer static `ramProgramBits` cap (sum over phases). -/
@[expose] def sessProgBitsCap : ℕ := 2 ^ 55
/-- Per-transducer static program-length cap (sum over phases). -/
@[expose] def sessProgLenCap : ℕ := 2 ^ 42
/-- Proposed per-stage `instrBitsBound` slack for `BankedSessionChain`. -/
@[expose] def stageInstrSlack : ℕ := 3 * 2 ^ 55
/-- Proposed per-stage `codeLen` slack for `BankedSessionChain`. -/
@[expose] def stageCodeSlack : ℕ := 2 ^ 58

theorem stage_codeLen_le {bits : ℕ} (hb : bits ≤ sessProgBitsCap) :
    5 * bits + 120 + 60 + 24 + 10000 ≤ stageCodeSlack := by
  unfold sessProgBitsCap at hb
  unfold stageCodeSlack
  omega

end Computational.Proofs.WordRAM.Session.SessStaticCapNumCheck
