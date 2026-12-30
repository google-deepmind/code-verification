/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Core
public import Arm64.Trusted.Process

/-!
# Top-Level Whole-Binary Specification for `ryu` v1.0.23 (`CaseStudies.Ryu.Spec.Top`)

- **Layer & Role:** Trusted whole-binary process and mathematical specification (`Role::Spec`, `0`
  theorems; imports **only** [`Spec/Core.lean`](Core.lean) and `Arm64.Trusted.Process` — zero `X86`
  imports). Zero separation logic, zero external hooks, zero instruction overrides
  (`Program.pureMem`), and zero heap/memory budget assumptions (`inputs.Valid` alone).
- **Binary (`CaseStudies/Ryu/Implementation/ryu_cli.elf`, `27,920` B):** Static AArch64 Linux
  `ET_EXEC` executable linked deterministically by
  `./CaseStudies/Ryu/Implementation/rebuild-elf.sh` (`snapshot-link --stock`, `rustc` + `zig 0.17.1`
  + stock musl 1.2.5 `crt1.o`/`libc.a` + `ld.lld --gc-sections`) from unmodified upstream `ryu`
  v1.0.23 (`third_party/ryu-1.0.23/`), the `#![no_std]` C-ABI wrapper (`Implementation/src/lib.rs`),
  and the constant-memory streaming CLI driver (`Implementation/ryu_cli.c`).
- **Observable Contract (`RyuCliStmt`):** Instantiates `RyuStmtFor` universally over every valid
  AArch64 `CpuProfile` (`Arm64.Process.arm64MachineFor cpu`) and `ryuCliBytes`.
-/

@[expose] public section

namespace CaseStudies.Ryu

open Arm64 Arm64.Process

set_option maxRecDepth 2000000 in
/-- Raw ELF64 (`ET_EXEC`) file bytes of `CaseStudies/Ryu/Implementation/ryu_cli.elf`
    (`27,920` bytes), pinned by SHA-256. -/
noncomputable def ryuCliBytes : List (BitVec 8) :=
  file_bytes% "../Implementation/ryu_cli.elf"
    sha256 "1fb11effc62773fd279c46c271f0b410ff0f73b75e586d71dd6076193bb9be2b"

/-- **Headline (whole binary)**: instantiates `RyuStmtFor` universally over every valid AArch64
    `CpuProfile` (`Arm64.Process.arm64MachineFor cpu`) and `ryuCliBytes`. -/
noncomputable def RyuCliStmt : Prop :=
  ∀ cpu : CpuProfile, cpu.Valid →
    RyuStmtFor (Arm64.Process.arm64MachineFor cpu) ryuCliBytes

example : ∃ inputs : ProcessInputs, inputs.Valid :=
  ⟨{}, by decide +kernel⟩

end CaseStudies.Ryu
