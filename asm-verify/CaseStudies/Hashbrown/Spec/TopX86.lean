/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Spec.Core
public import X86.Trusted.Process
public import AsmCore.Surface.FileBytes
meta import AsmCore.Surface.FileBytes

/-!
# Whole-Binary x86-64 CLI Specification for `hashbrown` v0.17.1 (`CaseStudies.Hashbrown.Spec.TopX86`)

- **Role:** `Role::Spec` (trusted whole-binary x86-64 specification, `0` theorems; imports **only**
  [`Spec/Core.lean`](Core.lean), `X86.Trusted.Process`, and `AsmCore.Surface.FileBytes` — zero
  `Arm64` imports). Zero separation logic, zero external hooks, zero instruction overrides
  (`X86.Program.pureMem`, `oom := fun _ _ => False`).
- **Binary under verification (`hashbrownCliX86Bytes`):** Static Linux x86-64 (`ET_EXEC`)
  safe-Rust `std` executable
  ([`Implementation/hashbrown_cli_x86_64.elf`](../Implementation/hashbrown_cli_x86_64.elf),
  `568,000` B, embedded via `file_bytes%` with SHA-256 pin), compiled deterministically by
  `./CaseStudies/Hashbrown/Implementation/rebuild-elf-x86.sh`
  (`cargo +1.98.1 build --release --locked --bin hashbrown-cli --target x86_64-unknown-linux-musl`)
  from [`Implementation/Cargo.toml`](../Implementation/Cargo.toml) and linked by `rust-lld` against
  prebuilt Rust `std` and `musl` 1.2.5 (`crt1.o` + `libc.a` `mallocng`).
- **Observable Contract (`HashbrownCliX86UniversalStmt`):** Instantiates
  [`HashbrownCliUniversalStmtFor`](Core.lean) with `X86.Process.x86Machine` and
  `hashbrownCliX86Bytes`.
-/

@[expose] public section

namespace CaseStudies.Hashbrown

open X86.Process

set_option maxRecDepth 2000000 in
/-- Raw ELF64 (`ET_EXEC`) file bytes of the static safe-Rust `std` + stock `musl` `mallocng` x86-64
    CLI binary (`hashbrown_cli_x86_64.elf`, `568,000` bytes, linked by stock `rust-lld`). -/
noncomputable def hashbrownCliX86Bytes : List (BitVec 8) :=
  file_bytes% "../Implementation/hashbrown_cli_x86_64.elf" sha256 "a1a1ff213642a51737d08d87864cf6b10dfb56c8f86817a6d2a28005a8f52f26"

/-- End-to-end whole-binary x86-64 specification for `hashbrown_cli_x86_64.elf`: instantiates
    [`HashbrownCliUniversalStmtFor`](Core.lean) with `X86.Process.x86Machine` and
    `hashbrownCliX86Bytes`. -/
noncomputable def HashbrownCliX86UniversalStmt : Prop :=
  HashbrownCliUniversalStmtFor X86.Process.x86Machine hashbrownCliX86Bytes

end CaseStudies.Hashbrown
