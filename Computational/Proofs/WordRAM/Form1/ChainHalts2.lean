/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.ChainHalts  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: concatenated input word-count bounds for two-stage halting (`ChainHalts2`)

Untrusted. Word-count helpers shared by two-stage halting proofs (`Form1/ChainHalts2Where.lean`):
the Stage-2 `finishP` input `cAOut.encode b ++ cIn₂.encode x₂` has up to `2n` bits; at word size
`w ≥ 2` it still occupies at most `n` words (`wordsFor_le_of_le_two_mul`,
`length_packBits_append_le`), so a single shared input region of `n + 1` cells covers every phase.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Form1.Accounting (length_packBitsAux_le length_packBits_le)
open Computational.Proofs.WordRAM.Form1.ChainHalts (PhaseTotal SpaceInv phaseHaltsCont_of_total stepFuel_le)
open MainSecurity (BitCodec RAMMacros RAMPhaseHaltsCont RAMSnapshot RAMStage1ChainHaltsWithin RAMStage1LoopHalts RAMStage2DoneHalts RAMStage2PausedHalts RAMStage2PostLoopHalts TwoStageRAMTransducer TwoStageWireSpec packBits stepFuel wordsFor)

namespace Computational.Proofs.WordRAM.Form1.ChainHalts2

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot packBits wordsFor
  RAMPhaseHalts RAMPhaseHaltsCont TwoStageRAMTransducer TwoStageWireSpec stepFuel
  RAMStage2DoneHalts RAMStage2PostLoopHalts RAMStage2PausedHalts RAMStage1LoopHalts
  RAMStage1ChainHaltsWithin)
open OracleComp OracleSpec

/-! ## Word counts of concatenated inputs -/

theorem wordsFor_le_of_le_two_mul {w m n : Nat} (hw : 2 ≤ w) (hm : m ≤ 2 * n) :
    wordsFor w m ≤ n := by
  unfold wordsFor
  split_ifs with h0
  · omega
  have hwn : 2 * n ≤ n * w := by
    have := Nat.mul_le_mul_left n hw
    linarith
  have : (m + w - 1) / w < n + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [Nat.add_mul, one_mul]
    omega
  omega

theorem length_packBits_append_le {w n : Nat} (hw : 2 ≤ w) {a b : List Bool} (ha : a.length ≤ n)
    (hb : b.length ≤ n) : (packBits w (a ++ b)).length ≤ n :=
  (length_packBitsAux_le w _ _).trans
    (wordsFor_le_of_le_two_mul hw (by rw [List.length_append]; omega))

end Computational.Proofs.WordRAM.Form1.ChainHalts2
