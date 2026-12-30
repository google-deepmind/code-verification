/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2.Unwind
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomTypes
public import ProofLib.Arm64.V4.Arm64Rules
public import ProofLib.Arm64.V4.Arm64RulesMemExt
public import ProofLib.Arm64.V4.Arm64StackProbe
public import ProofLib.Arm64.Core.Lo12Reloc
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge.Checkers
public import ProofLib.Arm64.V4.Arm64AtomBridge.Defs
public import ProofLib.Arm64.V4.Arm64AtomBridge.FastBlockEq
public import ProofLib.Arm64.V4.Arm64AtomBridge.FastNoTpidr
public import ProofLib.Arm64.V4.Arm64AtomBridge.StepCalls
public import ProofLib.Arm64.V4.Arm64AtomBridge.StepReloc
public import ProofLib.Arm64.V4.Arm64AtomBridge.BlockSound
public import ProofLib.Arm64.V4.Arm64AtomBridge.GoUnwind
public import ProofLib.Arm64.V4.Arm64AtomBridge.MonLlsc
public import ProofLib.Arm64.V4.Arm64AtomBridge.Partial
public import ProofLib.Arm64.V4.Arm64AtomBridge.SvcAt
public import ProofLib.Arm64.V4.Arm64AtomBridge.TermWrappersExt
public import ProofLib.Arm64.V4.Arm64AtomBridge.TermWrappers

/-!
# Placement-Generic AArch64 `CodeAtom` L0 → L1 Cyclic Soundness Bridge

Umbrella module re-exporting the placement-generic `CodeAtom` L0 → L1 cyclic soundness
predicates, `@[expose]` checkers, fast/slow equivalence theorems, and whole-atom soundness
bridges from `ProofLib.Arm64.V4.Arm64AtomBridge.*`.

- **Layer / Role**: AArch64 V4 placement-generic L0 → L1 bridge (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
-/
