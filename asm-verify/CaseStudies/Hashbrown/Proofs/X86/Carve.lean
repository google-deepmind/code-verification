/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Process.StaticCarve
public import CaseStudies.Hashbrown.Spec.TopX86
public import CaseStudies.Hashbrown.Generated.HashbrownBinX86Placement

/-!
# Static ELF64 Memory Carving for `hashbrown_cli_x86_64.elf` (`CaseStudies.Hashbrown.Proofs.X86.Carve`)

Carves `hashbrownCliX86Bytes` via `elab_x86_static_carve` into persistent `hashbrownCliX86LoadedCtx`
and writable `hashbrownCliX86WritableInit` independently of the proof DAG so static carving builds
in parallel with the SwissTable and CLI proofs.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown.Proofs.X86

open CaseStudies.Hashbrown CaseStudies.Hashbrown.X86

elab_x86_static_carve hashbrownCliX86 from hashbrownCliX86Bytes using hashbrownBinX86StaticConfig

end CaseStudies.Hashbrown.Proofs.X86

end
