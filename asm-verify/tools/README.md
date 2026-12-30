# `tools/` — Host Rust Workspace & Verification Tooling

Shipped binary-translation, TCB-auditing, process-snapshot, and ISA differential-testing crates live in [`tools/Cargo.toml`](./Cargo.toml).

> **Important (`--release` Requirement):** Always invoke workspace binaries with `--release` (`cargo run --release --locked --manifest-path tools/Cargo.toml --bin <tool> -- ...`). Repository-wide scanners and binary translation drivers process hundreds of megabytes of generated Lean modules and ELF sections; debug builds are an order of magnitude slower. Keep `cargo test --locked --manifest-path tools/Cargo.toml` without `--release` (`[profile.dev]` builds crate tests with `opt-level = 1` and dependencies with `opt-level = 3`).

## Quick Lookup Table: Which Tool to Run or Read for X

| Task / Question ("X") | Tool / Directory | Trust Role | Command / Entry Point |
| :--- | :--- | :--- | :--- |
| **Compile Rust/C to `.o` and emit fine-grained `AtomSep.ObjLink` atoms (`<ObjName>Atoms.lean` + `.bin` sidecar)** | [`elf2lean`](./elf2lean/README.md) (`untrusted_driver` + `trusted_*` + `untrusted_atoms`) | `[TCB]` / `[OUTSIDE TCB]` | `cargo run --release --locked --manifest-path tools/Cargo.toml --bin elf2lean -- --config <translation.toml>` |
| **Emit ELF64 `LinkPlacement` + `PT_LOAD` slice witnesses (`<ObjName>Placement.lean`)** | [`elf2lean`](./elf2lean/README.md) (`untrusted_atoms::elf_placement`) | `[OUTSIDE TCB]` | Same as above (`[atoms] elf = "..."` or `--elf <bin>`) |
| **Inspect DWARF struct/union/enum layouts from `.o` objects or `*Index.json`** | [`elf2lean`](./elf2lean/README.md) (`untrusted_dwarf`) | `[OUTSIDE TCB]` | `cargo run --release --locked --manifest-path tools/Cargo.toml --bin elf2lean -- layout <file.o \| *Index.json> [FILTER] [--lean]` |
| **Decompile AArch64 `CodeAtom`s into kernel-checked `VDec` `LowIR` / `HighIR` / monadic views, struct lenses, equivalence proofs, and proof skeletons** | [`arm64-decompile`](./arm64-decompile/README.md) | `[OUTSIDE TCB]` (`[proof]`) | `cargo run --release --locked --manifest-path tools/Cargo.toml --bin arm64-decompile -- --config <decompile.toml>` |
| **Unified multi-ISA VDec core (`vdec-core`) and thin ARM64 frontend (`vdec-arm64`) emitting ProofLib V4 Cert 1 (`L0+L1` sharded) & Cert 2 (`L2` composed + origin hints)** | [`vdec`](./vdec/README.md) | `[OUTSIDE TCB]` (`[proof]`) | `cargo test --locked --manifest-path tools/Cargo.toml -p vdec-core -p vdec-arm64` |
| **Solve `QF_UFBVLIA` bit-vector / linear-integer / EUF goals and emit kernel-checked Lean proof certificates for `ProofLib.Core.BV.BvSmt`** | [`bv-smt`](./bv-smt/src/lib.rs) | `[OUTSIDE TCB]` (`[proof]`) | `cargo run --release --locked --manifest-path tools/Cargo.toml --bin bv-smt -- --proof <query.smt2>` |
| **Print the `[tcb]`/`[case-studies-tcb]`/`[proof]`/`[testing]`/`[infra]`/`[doc]` directory hierarchy and enforce `Spec`/`Proof`/`Theorems` import isolation, library layering, and core soundness rules (`sorry`, `axiom`, `unsafe`, `native_decide`, `@[implemented_by]`, `@[extern]`, `@[csimp]`)** | [`tcb-map`](./tcb-map/README.md) | `[AUDIT/LINTER]` | `scripts/tcb-map --tree` (or `scripts/tcb-map --check`) |
| **Dump an AArch64 process snapshot (memory regions + registers at exec entry and `main`) under qemu-aarch64 user mode** | [`proc-snapshot`](./proc-snapshot/README.md) | `[CASE-STUDIES TCB]` | `cargo run --release --locked --manifest-path tools/Cargo.toml --bin proc-snapshot -- snapshot --elf <bin> --qemu "$(scripts/fetch-qemu-aarch64)" --out-dir <dir>` |
| **Link a `translation.toml` build with stock `ld.lld` into a static AArch64 musl executable (input for `proc-snapshot` and whole-ELF placement witnesses)** | [`snapshot-link`](./snapshot-link/README.md) | `[OUTSIDE TCB]` | `cargo run --release --locked --manifest-path tools/Cargo.toml --bin snapshot-link -- --stock --config CaseStudies/<Campaign>/Implementation/translation.toml --out-dir <dir>` |
| **Run differential ISA validation of `Arm64/Trusted/` (`diff_eval`) against LLVM (`ld.lld`), Unicorn (`UC_ARCH_ARM64`), and Sail Armv9.4-A (`rems-project/sail-arm`)** | [`run-trusted-tests`](./run-trusted-tests/src/lib.rs) / [`sail-aarch64`](./sail-aarch64/README.md) | `[TEST ONLY]` | `cargo run --release --locked --manifest-path tools/Cargo.toml --bin run-trusted-tests` |
| **Run multi-oracle differential ISA validation of `X86/Trusted/` (`x86_diff_eval`) against Sail x86-64 (`shina-lab/sail-x86`), Unicorn (`UC_ARCH_X86`), and optional native Linux x86-64 silicon** | [`run-trusted-tests`](./run-trusted-tests/src/bin/run-x86-trusted-tests.rs) / [`sail-x86`](./sail-x86/README.md) | `[TEST ONLY]` | `cargo run --release --locked --manifest-path tools/Cargo.toml --bin run-x86-trusted-tests -- --trace-diff` |

---

## Trust Boundary Classification

Every Rust source file under `tools/*/src/**/*.rs` carries a top-of-file `//!` module header declaring its trust role:

- **`[TCB]` (Trusted Computing Base)**:
  - `tools/elf2lean/src/trusted_common/`
  - `tools/elf2lean/src/trusted_extractor/`
  - Not `[TCB]`: `tools/tcb-map/` (classified `[testing]`)belongs to the audit tooling; no `[tcb]` Rust file references it (`tcb-map` rule `tcb-rust-import`).
  - The `trusted_*` modules parse in-memory relocatable ELF `.o` objects, check symbol collisions, and emit pre-link `<ObjName>ExtractedObj.lean` modules (`List Obj.ExtractedObj`). They contain **zero** subprocess invocations, static linking, archive unpacking, reachability pruning, instruction decoding, or theorem generation and never import `untrusted_*` modules.
- **`[CASE-STUDIES TCB]` (Optional Process-Snapshot Dumper)**:
  - `tools/proc-snapshot/src/{rsp,elf,snapshot}.rs` (process snapshots under qemu-aarch64 user mode, trusted only by optional snapshot-based proofs and outside the core engine `[tcb]`; the pinned runner comes from `scripts/fetch-qemu-aarch64`).
- **`[OUTSIDE TCB]` (Untrusted Build Driver, Fine-Grained Atom & ELF64 Placement Emitter, DWARF/Index Helpers & Developer Tooling)**:
  - `tools/elf2lean/src/untrusted_driver/` (CLI/`translation.toml` loader, `cargo rustc`/`zig cc` build driver, `.rlib`/`.a` archive unpacking, Q1 `ExternDecl` synthesis, and `root_section_closure` reachability selector; classified `[infra]` by `tcb-map`)
  - `tools/elf2lean/src/untrusted_atoms/` (fine-grained per-section `AtomSep.ObjLink` `CodeAtom` / `ObjDataAtom` / `ExportDef` extraction and emission, pure AArch64 relocation/instruction decoding, and ELF64 `LinkPlacement` + `PT_LOAD` slice `by decide` witness emission; classified `[proof]` by `tcb-map`)
  - `tools/elf2lean/src/untrusted_dwarf/` (pure `gimli` DWARF reader and `elf2lean layout` CLI; classified `[infra]` by `tcb-map`)
  - `tools/elf2lean/src/untrusted_index/` (`*Index.json` symbol/function-index schema and loader; classified `[infra]` by `tcb-map`)
  - `tools/arm64-decompile/` and `tools/vdec/` (`vdec-core` + `vdec-arm64`: unified ISA-neutral VDec core, AArch64-to-`LowIR` / V4 decompiler, DWARF/ABI inference, `HighIR`/lens/monadic/skeleton/equivalence and V4 Cert 1/2 emitters; classified `[proof]` by `tcb-map`; all generated certificates and proof terms are kernel-checked in Lean)
  - `tools/bv-smt/` (proof-producing `QF_UFBVLIA` bit-vector / linear-integer / EUF SMT solver backing `ProofLib.Core.BV.BvSmt`; classified `[proof]` by `tcb-map`; all proof certificates are kernel-checked in Lean)
  - Every `LinkPlacement` and `checkPhdrSlice*` theorem generated by `untrusted_atoms` is checked by Lean's kernel (`by decide`) against the target ELF binary and per-atom definitions, and `trusted_extractor` fails closed if `untrusted_driver` omits a referenced local section or symbol. Bugs here can only cause `lake build` to fail, never unsoundness.
- **`[AUDIT/LINTER]` (Static & Dynamic Policy / Spec Auditors)**:
  - `tools/tcb-map/`
  - `tcb-map` is the self-contained trust-model auditor (`--tree`, `--check`), so `tcb-map --tree` classifies `tools/tcb-map/`and `scripts/tcb-map` (with the differential ISA harnesses) as `[testing]`.
- **`[TEST ONLY]` (Differential & Unit Test Suites)**:
  - `tools/run-trusted-tests/`
  - `tools/sail-aarch64/`, `tools/sail-x86/`
  - `tools/isa-oracle/`, `tools/unicorn-aarch64/`, `tools/unicorn-x86/`, `tools/x86-native-oracle/`
  - Unit tests of the `[TCB]` crates in separate files (`tools/elf2lean/src/**/tests.rs`, `tools/proc-snapshot/tests/*.rs`; `#[cfg(test)]`). `tcb-map` classifies these as `[testing]`, classifies `untrusted_atoms/` (non-test) as `[proof]` and other `untrusted_*` modules plus `src/main.rs` entry stubs of those crates as `[infra]`, and rejects references from `[tcb]` Rust files to non-`[tcb]` workspace crates, `tests`/`*_tests` modules, or `untrusted_*` / `test_infra` modules (`tcb-rust-import`); `repo-lints` also rejects inline test code (`#[test]`, `#[cfg(test)] mod tests { ... }`) in `[tcb]` Rust files (`inline-test-in-tcb`).
  - `tools/tcb-map/src/tests.rs` (`#[cfg(test)]`)
  - Validate the trusted Lean ISA semantics, object placement/slice checks, and static ELF loader against LLVM (`llvm-mc`, `ld.lld`), the Linux kernel ELF loader (`binfmt_elf`), Unicorn (`UC_ARCH_ARM64`), and the official Sail Armv9.4-A (`rems-project/sail-arm`) formal ISA semantics.

---

## Shipped Workspace Crates (`tools/Cargo.toml`)

1. **[`elf2lean`](./elf2lean/README.md)** — Object-level Rust/C -> Lean 4 fine-grained `AtomSep.ObjLink` atom exporter, ELF64 `LinkPlacement` & `PT_LOAD` slice witness generator, and `layout` DWARF inspector.
2. **[`arm64-decompile`](./arm64-decompile/README.md)** — Deterministic AArch64-to-`LowIR` decompiler CLI and Rust library (`arm64_decompile`): emits `MachCFG`, `LeafHints`, `IRFn`, kernel-checked `decide +kernel` translation certificates, shallow `VDec.Extract` / `HighIR` / monadic views, DWARF-guided struct/enum lenses, equivalence proofs, and proof skeletons.
3. **[`bv-smt`](./bv-smt/src/lib.rs)** — Proof-producing `QF_UFBVLIA` BitVector, linear integer arithmetic, and EUF SMT solver CLI and Rust library (`bv_smt`) backing `ProofLib.Core.BV.BvSmt`.
4. **[`tcb-map`](./tcb-map/README.md)** — Self-contained auditor-facing TCB classification and soundness checker (`scripts/tcb-map`) with zero internal workspace dependencies: directory-hierarchy trust classification (`[tcb]`, `[case-studies-tcb]`, `[proof]`, `[testing]`, `[infra]`, `[doc]`; [`tree.rs`](./tcb-map/src/tree.rs)), `Arm64 < ProofLib < VerifiedLibraries < CaseStudies` and `Theorems`-sink layering, `Spec`/`Proof`/`Theorems` import isolation, pairwise standalone case-study package isolation, `[tcb]` Rust import isolation ([`tcb_rust_import.rs`](./tcb-map/src/tcb_rust_import.rs)), and core soundness/role-purity checks (`sorry`, `axiom`, `unsafe`, `native_decide`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, `Spec` definition-only, `Theorems` `theorem`-only).
5. **[`run-trusted-tests`](./run-trusted-tests/src/lib.rs)** — Dual-oracle differential test harness comparing Lean's `diff_eval` (`Arm64/Testing/Generators/TrustedSuite.lean`) against LLVM assembly, Unicorn AArch64 execution, and the authoritative Sail Armv9.4-A (`rems-project/sail-arm`) formal ISA semantics (via [`sail-aarch64`](./sail-aarch64/README.md)), plus standalone IEEE-754 floating-point differential testing (`--fp-only`) against Berkeley SoftFloat 3e, TestFloat 3e, and IBM FPgen.
6. **[`sail-aarch64`](./sail-aarch64/README.md)** & **[`sail-x86`](./sail-x86/README.md)** — Standalone safe Rust interfaces wrapping the official Sail Armv9.4-A (`rems-project/sail-arm`) and MIT-licensed Sail x86-64 (`shina-lab/sail-x86`) simulators behind `isa-oracle`. Building either crate requires GNU MP (`libgmp-dev` on Debian/Ubuntu: `sudo apt install libgmp-dev`) for the Sail C runtime.
7. **[`isa-oracle`](./isa-oracle/README.md)**, **[`unicorn-aarch64`](./unicorn-aarch64/README.md)**, `unicorn-x86`, & `x86-native-oracle` — Shared AArch64 and x86-64 CPU state/oracle traits, Unicorn (`UC_ARCH_ARM64` / `UC_ARCH_X86`) wrappers, and optional `ptrace` native Linux x86-64 silicon oracle used by `run-trusted-tests`.
8. **[`proc-snapshot`](./proc-snapshot/README.md)** — `[CASE-STUDIES TCB]` process-snapshot dumper: runs a static AArch64 ELF under qemu-aarch64 user mode (GDB RSP client, no ptrace) and writes `entry`/`main` snapshots (`arm64-proc-snapshot/1` JSON + concatenated region bytes) with frozen-region consistency checks.
9. **[`snapshot-link`](./snapshot-link/README.md)** — Untrusted stock-`ld.lld` link step (`--stock`) for static AArch64 musl/Rust executables, `proc-snapshot` inputs, and static ELF placement witnesses.

---

## Running Tests

Always test the Rust workspace from the repository root with `--locked` (building `run-trusted-tests` requires `libgmp-dev`, e.g., `sudo apt install libgmp-dev`):

```sh
# Run the shipped workspace unit & differential test suite:
cargo test --locked --manifest-path tools/Cargo.toml
```
