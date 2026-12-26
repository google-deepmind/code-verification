/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Core.Regs
public import ProofLib.X86.Core.Decode
public import ProofLib.X86.Logic.Core
public import ProofLib.X86.Sep.Tactics
public import ProofLib.X86.Logic.SepProp
public import ProofLib.X86.Logic.Hoare
public import ProofLib.X86.SymExec.StepShapes
public import ProofLib.X86.V4.Arch
public import ProofLib.X86.V4.L1StateRel
public import ProofLib.X86.V4.L1Rules
public import ProofLib.X86.V4.RulesAlu
public import ProofLib.X86.V4.RulesFlagsCtrl
public import ProofLib.X86.V4.RulesMem
public import ProofLib.X86.V4.L0Machine
public import ProofLib.X86.Effects.SubroutineCt
public import ProofLib.X86.Effects.SubroutineCtAlloc
public import ProofLib.X86.Effects.SubroutineCtDeclass
import ProofLib.X86.Core.World
import ProofLib.X86.Core.Model
import ProofLib.X86.Core.ModelEffects
import ProofLib.X86.Core.GroundBridge
import ProofLib.X86.Core.ModelSyscalls

/-!
# Untrusted x86-64 Minimal Machine Stepper (`ProofLib.X86`, Experimental)

**Experimental:** Linux x86-64 (`EM_X86_64`) support across `X86`, `SpecsX86`, and `ProofLib.X86`
is **experimental**, under active review and hardening, and excluded from external release exports;
interfaces and proof rules may change without notice. AArch64 (`Arm64`, `ProofLib`) remains the
primary supported target.

Barrel module re-exporting the minimal retained x86-64 separation-logic machine stepper:
- Architectural register bank (`ProofLib.X86.Core.Regs`) and variable-length decode lemmas
  (`ProofLib.X86.Core.Decode`);
- Sealed separation logic, primitive CPU/fault/syscall step rules, and `SepAlgebra` tactic
  registration (`ProofLib.X86.Logic.Core`, `ProofLib.X86.Sep.Tactics`, `ProofLib.X86.Logic.SepProp`,
  `ProofLib.X86.Logic.Hoare`);
- Single-step shape rules covering RMW ALU, partial 8-bit registers, tri-state flags, self-looping
  `rep movsq`, implicit stack ops, faulting 128/64 `div`, 16-byte aligned SSE loads/stores, and
  6-argument `syscall` (`ProofLib.X86.SymExec.StepShapes`).
-/
