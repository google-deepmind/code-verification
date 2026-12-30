/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Concurrent.Cameras
public import ProofLib.X86.Concurrent.World
public import ProofLib.X86.Concurrent.Invariants
public import ProofLib.X86.Concurrent.Ghost
public import ProofLib.X86.Concurrent.Wp
public import ProofLib.X86.Concurrent.Adequacy
public import ProofLib.X86.Concurrent.Steps
public import ProofLib.X86.Concurrent.SyscallSteps
public import ProofLib.X86.Concurrent.Ipm
public import ProofLib.X86.Concurrent.ElfBridge
public import ProofLib.X86.Concurrent.SeqLift

/-!
# Higher-Order Iris SC Concurrency Library for x86-64 (`ProofLib.X86.Concurrent`)

Re-exports the unified sequentially-consistent (SC) multi-threaded x86-64 separation logic
(`Cameras`, `World`, `Invariants`, `Ghost`, `Wp`, `Adequacy`, `Steps`, `SyscallSteps`, `Ipm`,
`ElfBridge`, `SeqLift`).
-/
