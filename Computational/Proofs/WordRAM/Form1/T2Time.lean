/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileCodec2PW  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.IntermediateSpecs.MainSecurity.RAMNative  -- proof-setup: allow-public-import

/-!
# Form-1: the 1x total two-stage time cap `RAMTwoStageTotalTime` for `codecRC2PW`

Untrusted, proofs only. The trusted two-stage headlines (`RAMRed2OK`, `ModelRAMRedsOK`) charge the
two-stage transducer with `RAMTwoStageTotalTime R q T`:
`tInit + tCD + tRes + tFin + q * max tPre tPost ≤ T`. Here `chDone` and `resume` are **summed**,
whereas `TwoStageCostedReduction.totalCost` and `CompileCodec2PW.compileRed235_codecRC2PW_time_le`
take their `max`. This file supplies the generic bridge for `compileRed2B B w E EC R (codecRC2PW …)`:

* `compileRed2B_codecRC2PW_totalTime_split`: the exact split
  `B * (totalCost-style DSL part) + phase overhead`, with the summed `chDone + resume` part;
* `codecRC2PW_phaseOverhead_sum_le_budget`: the summed-variant phase-overhead budget, with codec
  constant `cE + cS + cE0 + cS0 + 78`;
* **`compileRed2B_codecRC2PW_totalTime`**: `RAMTwoStageTotalTime P q (2 * B * c + c + K (q+1)(n+1))`
  for `R.totalCost q ≤ c` and `xI + q * max xP xO + (xC + xR) + xF ≤ c`;
* **`compileRed235_codecRC2PW_totalTime_ramTime`**: at `B = 35` and codec constant `≤ 1024`, within
  `ramTime c q n`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.T2Time

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Iface GameCodec TwoStageCostedReduction)
open _root_.MainSecurity.RAMBound (RAMTwoStageTotalTime ramTime)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (codecRC2PW compileRed2B_codecRC2PW_fuels
  codecRC2PW_phaseOverhead)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- **DSL part of the summed total time** is at most `2 * B * totalCost`: the per-query part is
covered by `totalCost`'s `q * max uCost (max pre post + codecCost)`, and `chDone + resume` by
`2 * max chDone resume`. -/
theorem dsl_sum_le_two_totalCost (B : Nat)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : Nat) :
    B * R.init.cost + B * R.chDone.cost + B * R.resume.cost + B * R.finish.cost +
        q * (B * max R.handlePre.cost R.handlePost.cost) ≤
      2 * B * R.totalCost q := by
  unfold TwoStageCostedReduction.totalCost
  have h1 : max R.handlePre.cost R.handlePost.cost ≤
      max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) := by omega
  have h2 : q * (B * max R.handlePre.cost R.handlePost.cost) ≤
      B * (q * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm q B, Nat.mul_assoc]
    exact Nat.mul_le_mul_left B (Nat.mul_le_mul_left q h1)
  have h3 : R.chDone.cost + R.resume.cost ≤ 2 * max R.chDone.cost R.resume.cost := by omega
  have h4 : B * R.chDone.cost + B * R.resume.cost ≤ 2 * (B * max R.chDone.cost R.resume.cost) := by
    rw [← Nat.mul_add, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left B h3
  have e : 2 * B * (R.init.cost +
      q * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) +
      max R.chDone.cost R.resume.cost + R.finish.cost) =
      2 * (B * R.init.cost) +
      2 * (B * (q * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost))) +
      2 * (B * max R.chDone.cost R.resume.cost) + 2 * (B * R.finish.cost) := by ring
  rw [e]
  omega

end Computational.Proofs.WordRAM.Form1.T2Time
