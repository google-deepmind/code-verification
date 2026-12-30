/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.CxxAbiX86.Generated.CxxAbiX86Atoms
public import VerifiedLibraries.CxxAbiX86.Proofs.Vtable
public import VerifiedLibraries.CxxAbiX86.Proofs.NewDelete
public import VerifiedLibraries.CxxAbiX86.Proofs.GuardsAndAbort
public import VerifiedLibraries.CxxAbiX86.Proofs.Iface

/-!
# Verified Freestanding x86-64 Itanium C++ ABI Runtime (`VerifiedLibraries.CxxAbiX86`)

Top-level umbrella module re-exporting extracted x86-64 freestanding C++17 ABI runtime atoms
(`CxxAbiX86Atoms`), vtable/polymorphic-object/virtual-dispatch abstractions (`Proofs.Vtable`),
all 20 global `operator new` / `operator delete` `ProofLib.X86.ABI.FnSpecAt` proofs
(`Proofs.NewDelete`), static-local guards / `__cxa_atexit` / abort wrappers
(`Proofs.GuardsAndAbort`), and placement/existential interface bundles (`Proofs.Iface`).
-/
