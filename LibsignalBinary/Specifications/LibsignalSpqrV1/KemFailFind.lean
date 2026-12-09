/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.MlKemCorrect

/-!
# SPQR V1: ML-KEM-768 failure-finding assumption (`KemFailFind`) and bad event (`KemFailBad`)

**Checked by Lean.** Promoted headlines in `Computational/Theorems/` no longer charge
`MlKem.KemFailBad` (they assume honest uniform SPQR V1 send coins and charge the statistical bound
`2 * q * δ_spqr` via `MlKem.CorrectWith` in `MlKemCorrect.lean`; `DEV-KFF1`). This file retains the
legacy `KemFailFind` search game (`MlKem.KemFailFindAdversary`, `MlKem.kemFailFindGame`,
`MlKem.kemFailFindAdvantage`) and chosen-coin tape-pair predicate (`MlKem.tapePairFails`,
`MlKem.KemFailBad`) for legacy internal bridges only.
-/

@[expose] public section

namespace CryptoVerification.LibsignalSpqrV1

open OracleComp OracleSpec ENNReal

/-- Coin-only probabilistic adversary outputting a candidate 64-byte key-generation seed and 32-byte
encapsulation randomness `(seed, m)`. -/
abbrev MlKem.KemFailFindAdversary : Type :=
  ProbComp (List.Vector (BitVec 8) 64 × List.Vector (BitVec 8) 32)

/-- `KemFailFind` game for `K : MlKem`: runs `B` and returns `K.honestExchangeFails seed m`. -/
def MlKem.kemFailFindGame (K : MlKem) (B : MlKem.KemFailFindAdversary) : ProbComp Bool := do
  let (seed, m) ← B
  return K.honestExchangeFails seed m

/-- Advantage in the `KemFailFind` game (`𝒟[K.kemFailFindGame B] {true}`). -/
noncomputable def MlKem.kemFailFindAdvantage (K : MlKem) (B : MlKem.KemFailFindAdversary) :
    ℝ≥0∞ :=
  𝒟[K.kemFailFindGame B] {true}

/-- Top-level alias for `MlKem.kemFailFindAdvantage`. -/
noncomputable abbrev kemFailFindAdvantage (K : MlKem) (B : MlKem.KemFailFindAdversary) : ℝ≥0∞ :=
  K.kemFailFindAdvantage B

/-! ## Real-game KEM-failure bad event (`KemFailBad`) -/

/-- Whether 64-byte send tapes `t₁`, `t₂` form a failing honest SPQR V1 ML-KEM exchange
(`K.honestExchangeFails t₁ (t₂.take 32)`). -/
def MlKem.tapePairFails (K : MlKem) (t₁ t₂ : List (BitVec 8)) : Bool :=
  if h₁ : t₁.length = 64 then
    if h₂ : t₂.length = 64 then
      K.honestExchangeFails ⟨t₁, h₁⟩ ⟨t₂.take 32, by simp [h₂]⟩
    else false
  else false

/-- KEM-failure bad event on a log of 64-byte send tapes: some ordered pair `(t₁, t₂)` satisfies
`K.tapePairFails t₁ t₂`. -/
def MlKem.KemFailBad (K : MlKem) (log : List (List (BitVec 8))) : Bool :=
  log.any fun t₁ => log.any fun t₂ => K.tapePairFails t₁ t₂

end CryptoVerification.LibsignalSpqrV1
