/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroWordSpecSum  -- proof-setup: allow-public-import

/-!
# Compiled time from any fuel budgets below the cost budget (`CompileTimeOfSum`)

Untrusted. The time half of `MacroWordSpecSum.g5_e2eSum`, for arbitrary fuel budgets
`xI xS xF` with `xI + q * xS + xF ≤ costBudget` (instead of the specific honest site sums).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileTimeOfSum

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRed35 compileRed35_time_le_budget
  compileRed35_time_le_ramTime codecRC_phaseOverhead_le_budget ramTime)
open Computational.Proofs.WordRAM.Compile.MacroE2E (codec_const_le)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- **Compiled time from a fuel-sum bound.** Any fuel budgets with
`xI + q * xS + xF ≤ costBudget` and `R.totalCost q ≤ costBudget` give the `g5_e2eSum` time
bounds for `compileRed35 … (codecRC … xI xS xF)`. -/
theorem time_of_sum (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q xI xS xF costBudget : Nat)
    (hsum : xI + q * xS + xF ≤ costBudget) (hcost : R.totalCost q ≤ costBudget) :
    ∀ (cc : CodecCode S) (FB HB dst cC cC0 n : Nat), cc.tD + cc.tS ≤ cC * (n + 1) + cC0 →
      let P := compileRed35 w E EC R (codecRC w E EC R cc FB HB dst xI xS xF)
      P.tInit + q * P.tStep + P.tFin ≤
          36 * costBudget + (2 * cC + 2 * cC0 + 18) * (q + 1) * (n + 1) + 15 ∧
        (2 * cC + 2 * cC0 + 18 ≤ 1024 →
          P.tInit + q * P.tStep + P.tFin ≤ ramTime costBudget q n) := by
  intro cc FB HB dst cC cC0 n hcc
  have hx : (q + 2) * cC0 + (xI + q * xS + xF) ≤
      1 * costBudget + (2 * cC0) * (q + 1) * (n + 1) + 0 := by
    have := codec_const_le q n cC0
    omega
  have hover := codecRC_phaseOverhead_le_budget w E EC R cc FB HB dst xI xS xF hcc hx
  refine ⟨?_, ?_⟩
  · have h := compileRed35_time_le_budget w E EC R _ hover hcost
    simpa only [Nat.add_zero] using h
  · intro hcC
    exact compileRed35_time_le_ramTime w E EC R _ hover hcost (by omega) (by omega) (by omega)

end Computational.Proofs.WordRAM.Compile.CompileTimeOfSum
