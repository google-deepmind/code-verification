/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import SpecsX86.SepLogic
public import SpecsX86.Core
public import SpecsX86.Linux
public import SpecsX86.Ct

/-!
# Opt-In x86-64 User-Readable Specification DSL (`SpecsX86`, Experimental)

**Experimental:** Linux x86-64 (`EM_X86_64`) support (`X86`, `SpecsX86`, `ProofLib.X86`) and
constant-time subroutine specifications (`SpecsX86.Ct`) are **experimental**, under active review,
and excluded from external release exports; interfaces may change without notice. (The AArch64 core
functional Spec DSL in `Specs.Dsl` is not experimental.)

Umbrella module re-exporting the ground byte-granular separation logic (`SpecsX86.SepLogic`),
OS- and ABI-parametric System V AMD64 subroutine Hoare specifications (`SpecsX86.Core`), Linux
x86-64 user-space subroutine and static ELF64 library wrappers (`SpecsX86.Linux`), and constant-time
subroutine specifications (`SpecsX86.Ct`).

Zero `Arm64`, `Specs`, `ProofLib`, or `Iris` imports; classified as `Lib::SpecsX86`
(`Role::Spec`, `TrustCategory::CaseStudiesTcb`) and gated by `LIBRARY_SPEC_MODULES` in
`tools/tcb-map` so core `[tcb]` and whole-process campaigns incur zero TCB expansion.
-/

set_option autoImplicit false

@[expose] public section

end
