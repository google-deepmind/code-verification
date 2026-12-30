/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Process.Loader
public import X86.Trusted.Process.MtState
public import X86.Trusted.Process.MtSemantics
public import X86.Trusted.Process.Semantics
public import X86.Trusted.Process.Effects

/-!
# Trusted x86-64 Static ELF64 Process Semantics (`X86.Trusted.Process`, Experimental)

**Experimental:** Linux x86-64 (`EM_X86_64`) process semantics are **experimental** and under
active review and hardening. AArch64 (`Arm64.Trusted.Process`) remains the primary supported target.

Re-exports `X86.Trusted.Process.Loader`, `X86.Trusted.Process.Semantics`, and
`X86.Trusted.Process.Effects`.
-/

@[expose] public section
