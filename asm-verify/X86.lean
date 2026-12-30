/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted

/-!
# `X86`: Top-Level Trusted x86-64 Computing Base Umbrella Module (Experimental)

**Experimental:** Linux x86-64 (`EM_X86_64`) support across `X86`, `SpecsX86`, and `ProofLib.X86`
is **experimental**, under active review and hardening, and excluded from external release exports;
interfaces may change without notice. AArch64 (`Arm64`) remains the primary supported target.

Re-exports `X86.Trusted` (ISA, Linux state/program, Linux `7.3` syscalls, object relocations, and
shared pure helpers). Whole-binary ELF64 process specifications live in `X86.Trusted.Process`.
-/

@[expose] public section
