/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.PqT1TightHalts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM  -- proof-setup: allow-public-import

/-!
# Numeric side conditions from the trusted form-1 hypotheses (`PqTagCapNumeric`)

Untrusted, proofs only. The trusted form-1 statements (`HeadlineRAM.PqxdhKeyIndRAMδ` /
`PqxdhAuth1KeyRAMδ`) assume `RAMWordWindow w`, `ramWireMin ≤ n` and
`RAMWidthOK w (2 * pqxdhRAMTime S b n) n`. From these:

* `hB192_of_trusted`: `stepCostBudget S b < 2 ^ 192`;
* `n92_of_trusted`: `92 ≤ n`;
* `wn_of_trusted`: `w ≤ n`;
* `wire_lt_of_trusted`: `n < 2 ^ w` (the bound the guard lemmas actually use, besides `pqHB`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PqTagCapNumeric

open _root_.MainSecurity (RAMWordWindow RAMWidthOK ramTime)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget stepCostBudgetRAM)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime ramWireMin)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (time_lt_two_pow_of_ramWidthOK
  wire_lt_two_pow_of_ramWidthOK)

/-- **`hB192` from the trusted hypotheses.** -/
theorem hB192_of_trusted (S : Setup) (b : QueryBudget) {w n : Nat} (hW : RAMWordWindow w)
    (hO : RAMWidthOK w (2 * pqxdhRAMTime S b n) n) : stepCostBudget S b < 2 ^ 192 := by
  have hT := time_lt_two_pow_of_ramWidthOK hO
  have hw : (2 : Nat) ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by norm_num) hW.2
  have hc : stepCostBudget S b ≤ 2 * pqxdhRAMTime S b n := by
    rw [Computational.Proofs.WordRAM.Form1.PqT1TightHalts.stepCostBudget_eq_RAM]
    unfold pqxdhRAMTime ramTime
    simp only [_root_.MainSecurity.RAMBound.ramTimeK]
    omega
  omega

/-- **`92 ≤ n` from `ramWireMin ≤ n`.** -/
theorem n92_of_trusted {n : Nat} (hn : ramWireMin ≤ n) : 92 ≤ n := by
  unfold ramWireMin at hn; omega

/-- **`w ≤ n` from the window and `ramWireMin ≤ n`.** -/
theorem wn_of_trusted {w n : Nat} (hW : RAMWordWindow w) (hn : ramWireMin ≤ n) : w ≤ n := by
  have := hW.2; unfold ramWireMin at hn; omega

/-- **`12 w ≤ n` from the window and `ramWireMin ≤ n`** (`hQne` of the two-stage Auth programs). -/
theorem wn12_of_trusted {w n : Nat} (hW : RAMWordWindow w) (hn : ramWireMin ≤ n) : 12 * w ≤ n := by
  have := hW.2; unfold ramWireMin at hn; omega

/-- **`276 ≤ n` from `ramWireMin ≤ n`** (the two-stage `nR` theorems). -/
theorem n276_of_trusted {n : Nat} (hn : ramWireMin ≤ n) : 276 ≤ n := by
  unfold ramWireMin at hn; omega

/-- **`n < 2 ^ w` from the trusted width condition.** -/
theorem wire_lt_of_trusted (S : Setup) (b : QueryBudget) {w n : Nat}
    (hO : RAMWidthOK w (2 * pqxdhRAMTime S b n) n) : n < 2 ^ w :=
  wire_lt_two_pow_of_ramWidthOK hO

end Computational.Proofs.WordRAM.Form1.PqTagCapNumeric
