/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.CT.Taint
public import ProofLib.Arm64.CT.StepDefs
public import ProofLib.Arm64.CT.CfgCheck
public import ProofLib.Arm64.CT.Lift
public import ProofLib.Arm64.CT.Bridges

/-!
# Certified Functional-to-Constant-Time Lifting Umbrella (`ProofLib.Arm64.CT`)

Re-exports the zero-TCB ISA-level functional-to-constant-time lifting metatheory:
- `Taint`: `{Pub, Sec}` bitmask abstract state `AbsState`, relational `LowEqv`, and `UserVaMapped`
  TBI0-independent address untagging.
- `StepDefs`: decidable per-instruction checker `checkInstr` and `noLrTouch` predicate covering
  AArch64 ALU, branches, `RET`, `MSR DIT`, loads/stores/pairs, `DC ZVA`, bitwise `FMOV`, NEON
  SIMD, and AES/SHA crypto instructions (backed privately by `StepSound` and `LrParam`).
- `CfgCheck`: O(N) CFG invariant checker `checkCtInv`, Kildall fixpoint inference `inferCtInv`,
  and one-call `by decide` checkers `checkCtAuto` / `checkCtBytes`.
- `Lift`: master lifting metatheorems `subroutine_ct_with_of_erased_ct_lift` and
  `computesCt_of_subroutine_ok_with`.
- `Bridges`: one-call `computesCt_of_subroutine_ok_ct_lift`, `computesCt_of_abiCallOk_ct_lift`,
  and `elfLib_computesCt_of_subroutine_ok_ct_lift` bridges.
-/
