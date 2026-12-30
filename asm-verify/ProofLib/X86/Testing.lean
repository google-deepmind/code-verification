/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Testing.AdversarialShapes
public import ProofLib.X86.Testing.WxJitTests
public import ProofLib.X86.Testing.V4FreezeCheck
public import ProofLib.X86.Testing.V4StressCtUpper
public import ProofLib.X86.Testing.V4StressMemDivSys
public import ProofLib.X86.Testing.V4Cert1Check
public import ProofLib.X86.Testing.V4L2AndTacticsCheck
public import ProofLib.X86.Testing.V4EmitterAlignmentTests
public import ProofLib.X86.Testing.V5ProgramTests
public import ProofLib.X86.Testing.LoweringCertTests
public import ProofLib.X86.Testing.Effects.SubroutineCtTests
public import ProofLib.X86.Testing.Effects.SubroutineCtAllocTests
public import ProofLib.X86.Testing.Effects.SubroutineCtExtTests
public import ProofLib.X86.Testing.Effects.CryptoAcidTestCt
public import ProofLib.X86.Testing.Concurrency.SmokeTests

/-!
# x86-64 Machine Stepper Test Suite (`ProofLib.X86.Testing`)

Barrel module re-exporting conformance tests for the minimal x86-64 separation-logic stepper.
-/
