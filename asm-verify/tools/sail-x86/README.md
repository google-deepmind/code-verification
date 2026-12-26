# `sail-x86` (`[TEST ONLY]`, Experimental)

> [!NOTE]
> **Experimental:** Validates the experimental Linux x86-64 (`EM_X86_64`) ISA semantics in [`X86/Trusted/ISA/`](../../X86/README.md) and is excluded from external release exports.

Safe Rust FFI wrapper around the MIT-licensed [`shina-lab/sail-x86`](https://github.com/shina-lab/sail-x86)
formal x86-64 Sail ISA specification, implementing [`isa_oracle::x86::X86Oracle`] (plus
per-instruction memory-access trace capture) for differential validation of `X86/Trusted/ISA/`.

## Architecture

- **`scripts/fetch-upstream-sources.sh sail-x86`** downloads and SHA-256-verifies both the pinned
  `shina-lab/sail-x86` model archive and the prebuilt standalone Sail `0.20.3` compiler/runtime
  tarball (bundling `z3` and the Sail C runtime).
- **`build.rs` + `csrc/Makefile`** compiles `model/x86.sail_project` to C++23 (`sail_x86_model.cpp`),
  caches the generated C++ and compiled archive (`libsail_x86-<hash>.a`) in
  `$ARM64_UPSTREAM_CACHE/sail-x86/`, and links it with `csrc/sail_x86_ffi.cpp` into
  `libsail_x86_ffi.a`.
- **`csrc/sail_x86_ffi.cpp`** backs Sail memory with an isolated sparse virtual 4 KiB page table
  and constructs a synthetic 4-level x86-64 identity page table (`CR0.PG = 1`, `EFER.NXE = 1`,
  `CPL = 3`) from `X86TestInput::mapped` so Sail's architectural page-table walker enforces exact
  `R`/`W`/`X` page permissions and raises architectural `#PF` without host `mmap` or signals.
- **`src/lib.rs`** exposes [`SailX86Simulator`] and [`SailX86Oracle`] behind the same uniform
  [`isa_oracle::x86::X86Oracle`] interface shared with `UnicornX86Oracle`, `NativeX86Oracle`,
  and `LeanX86Oracle`.
