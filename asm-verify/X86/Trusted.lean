/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure
public import X86.Trusted.ISA
public import X86.Trusted.Linux.State
public import X86.Trusted.Linux.Program
public import X86.Trusted.Syscalls
public import X86.Trusted.Object.Reloc

/-!
# `X86.Trusted`: Trusted x86-64 Computing Base Umbrella (`Role::Spec`, Experimental)

**Experimental:** Linux x86-64 (`EM_X86_64`) semantics are **experimental** and under active review
and hardening. AArch64 (`Arm64.Trusted`) remains the primary supported target.

Re-exports `AsmCore.Pure`, `X86.Trusted.ISA`, `X86.Trusted.Linux.{State,Program}`,
`X86.Trusted.Syscalls`, and `X86.Trusted.Object.Reloc`.
The whole-binary ELF64 loader and process specifications live in `X86.Trusted.Process`.
-/

@[expose] public section
