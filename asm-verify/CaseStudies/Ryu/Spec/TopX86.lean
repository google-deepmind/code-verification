/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Ryu.Spec.Core
public import X86.Trusted.Process
public import AsmCore.Surface.FileBytes
meta import AsmCore.Surface.FileBytes

/-!
# Top-Level Whole-Binary x86-64 Specification for `ryu` v1.0.23 (`CaseStudies.Ryu.Spec.TopX86`)

- **Layer & Role:** Trusted whole-binary x86-64 process specification (`Role::Spec`, `0` theorems;
  imports **only** [`Spec/Core.lean`](Core.lean), `X86.Trusted.Process`, and
  `AsmCore.Surface.FileBytes` — zero `Arm64` imports). Zero separation logic, zero external hooks,
  zero instruction overrides (`X86.Program.pureMem`), and zero heap/memory budget assumptions.
- **Binary (`CaseStudies/Ryu/Implementation/ryu_cli_x86_64.elf`, `25,624` B):** Static x86-64
  Linux `ET_EXEC` executable linked deterministically by
  `./CaseStudies/Ryu/Implementation/rebuild-elf-x86.sh` (`snapshot-link --stock --arch x86_64`,
  `rustc` + `zig 0.17.1` + stock musl 1.2.5 `crt1.o`/`libc.a` + `ld.lld --gc-sections`) from
  unmodified upstream `ryu` v1.0.23 (`third_party/ryu-1.0.23/`), the `#![no_std]` C-ABI wrapper
  (`Implementation/src/lib.rs`), and the constant-memory streaming CLI driver
  (`Implementation/ryu_cli.c`).
- **Observable Contract (`RyuCliStmtX86`):** Instantiates `RyuStmtFor` with
  `X86.Process.x86Machine` and `ryuCliX86Bytes`.
-/

@[expose] public section

namespace CaseStudies.Ryu

open X86.Process

set_option maxRecDepth 2000000 in
/-- Raw ELF64 (`ET_EXEC`) file bytes of `CaseStudies/Ryu/Implementation/ryu_cli_x86_64.elf`
    (`25,624` bytes), pinned by SHA-256. -/
noncomputable def ryuCliX86Bytes : List (BitVec 8) :=
  file_bytes% "../Implementation/ryu_cli_x86_64.elf"
    sha256 "90aef57a0cc0f10f28114227f5ba61d62e19c81555836f0401ab8f5399f9ed09"

/-- **Headline (whole binary, x86-64)**: instantiates `RyuStmtFor` with `X86.Process.x86Machine`
    and `ryuCliX86Bytes`. -/
noncomputable def RyuCliStmtX86 : Prop :=
  RyuStmtFor X86.Process.x86Machine ryuCliX86Bytes

end CaseStudies.Ryu
