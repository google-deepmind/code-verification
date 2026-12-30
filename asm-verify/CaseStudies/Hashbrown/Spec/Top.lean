/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Spec.Core
public import Arm64.Trusted.Process
public import Arm64.Trusted.Spec.AsciiNum

/-!
# Whole-Binary CLI Specification for `hashbrown` v0.17.1 (`CaseStudies.Hashbrown.Spec.Top`)

- **Role:** `Role::Spec` (trusted top-level specification, `0` theorems; imports **only**
  [`Spec/Core.lean`](Core.lean), `Arm64.Trusted.Process`, and `Arm64.Trusted.Spec.AsciiNum` — zero
  `X86` imports; concrete checked `example`s live right next door in
  [`CaseStudies/Hashbrown/SpecExamples.lean`](../SpecExamples.lean)).
- **Binary under verification (`hashbrownCliBytes`):** Static Linux AArch64 (`ET_EXEC`) safe-Rust
  `std` executable ([`Implementation/hashbrown_cli.elf`](../Implementation/hashbrown_cli.elf),
  embedded via `file_bytes%` with SHA-256 pin and parsed via `ElfImage.parse`), compiled by stock
  `cargo +1.98.1 build --release --locked --target aarch64-unknown-linux-musl` from the single
  package [`Implementation/Cargo.toml`](../Implementation/Cargo.toml) hosting both
  [`Implementation/src/main.rs`](../Implementation/src/main.rs) (`#![forbid(unsafe_code)]`) and
  [`Implementation/src/lib.rs`](../Implementation/src/lib.rs) (`hashbrown` v0.17.1
  `HashMap<u64, u64, FxBuildHasher>`), and [`Implementation/build.rs`](../Implementation/build.rs),
  and linked by `rust-lld` (`ld.lld`) against prebuilt Rust `std` and `musl` 1.2.5 (`crt1.o` +
  `libc.a` `mallocng`) into a single `R E` `.text` segment (`0x224e00`). There are **zero hooks and
  zero instruction overrides** (`Program.pureMem`, `oom := fun _ _ => False`).
- **Observable Contract (`HashbrownCliUniversalStmt`):** Instantiates
  [`HashbrownCliUniversalStmtFor`](Core.lean) universally over every valid AArch64 `CpuProfile`
  (`Arm64.Process.arm64MachineFor cpu`) and `hashbrownCliBytes`.
-/

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process

set_option maxRecDepth 2000000 in
/-- Raw ELF64 (`ET_EXEC`) file bytes of the static safe-Rust `std` + stock `musl` `mallocng` AArch64
    CLI binary (`hashbrown_cli.elf`, linked by stock `rust-lld`). -/
noncomputable def hashbrownCliBytes : List (BitVec 8) :=
  file_bytes% "../Implementation/hashbrown_cli.elf" sha256 "9c0415743bb4bfd56f8166494597606ec6682f063f31acb02f27749c10089d92"

/-- Headline end-to-end theorem statement for `hashbrown_cli.elf`: instantiates
    [`HashbrownCliUniversalStmtFor`](Core.lean) universally over every valid AArch64 `CpuProfile`
    (`Arm64.Process.arm64MachineFor cpu`) and `hashbrownCliBytes`. -/
noncomputable def HashbrownCliUniversalStmt : Prop :=
  ∀ cpu : CpuProfile, cpu.Valid →
    HashbrownCliUniversalStmtFor (Arm64.Process.arm64MachineFor cpu) hashbrownCliBytes

-- Witness for `HashbrownCliUniversalStmt`.
example : ∃ (inputs : ProcessInputs), inputs.Valid ∧ HashbrownStdinBudget inputs :=
  ⟨{ init := { physMemAvail := 8 * 2 ^ 20 } }, by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩⟩

end CaseStudies.Hashbrown
