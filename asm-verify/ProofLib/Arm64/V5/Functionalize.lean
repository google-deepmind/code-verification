/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5.FunctionalizeCore
public import ProofLib.Arm64.V5.FunctionalizeBlock
public import ProofLib.Arm64.V5.FunctionalizeStatic
public import ProofLib.Arm64.V5.FunctionalizeLoop

/-!
# Certified Block & Counted-Loop Functionalization Umbrella (`ProofLib.Arm64.V5.Functionalize`)

Re-exports the complete untrusted (`0 TCB`) AArch64 ProofLib V5 functionalization stack:
- `FunctionalizeCore`: unified deterministic `arm64RawDetEval` (legacy `0..11` + `Arm64RawSimd`),
  mixed init/uninit `FuncCell`/`FuncMem`, and decidable static pointer-slot routing.
- `FunctionalizeBlock`: straight-line pure/SIMD (`evalPureOps`, total `evalPureTypedOps`) and
  memory + SIMD (`evalFuncBlock`, `.traced` `evalCtFuncBlock`) block functionalization.
- `FunctionalizeStatic`: compile-time static-offset abstract interpreter (`checkStaticOps`),
  offset-direct `evalStaticOps`, and secret-independent `staticOpsTrace` CT lifting.
- `FunctionalizeLoop`: multi-block CFG functionalization (`evalFuncCfg`, `evalCtFuncCfg`),
  symbolic-`n` pure & memory counted-loop functionalization (`checkPureCountedLoop`,
  `wpBlockTerm_of_pureCountedLoop`, `wpTracedBlock_of_ditSafePureCountedLoop`,
  `wpBlockTerm_of_funcCountedLoop`, `wpTracedBlock_of_ctFuncCountedLoop`), and affine countdown
  helpers.
-/
