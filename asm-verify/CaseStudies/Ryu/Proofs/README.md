# `CaseStudies/Ryu/Proofs/`: Proof Architecture

This directory contains the untrusted (`Role::Proof`, `0` TCB) mathematical and AArch64
machine-code proofs discharging [`../Spec/Top.lean`](../Spec/Top.lean) for `ryu_cli.elf`
(alongside x86-64 ProofLib V5 in `Proofs/X86/`):

- **AArch64 ProofLib V2 (`Proofs/V2/`):** backs [`../Theorems/Top.lean`](../Theorems/Top.lean)
  (`ryu_cli_correct`, plus the four pure declarative/equivalence theorems) using `arm64-decompile`
  (`v2 = true`) and `ProofLib.Arm64.VDec.V2` / `AtomSep` + structured `ipm` DSL, re-exported by
  [`../Theorems.lean`](../Theorems.lean).

## Module Map

| Layer | Modules | Role |
|---|---|---|
| **Build & Decompile Configs (`Proofs/Build/`)** | `build_ryu.sh`, [`decompile.toml`](Build/decompile.toml) | Host-independent Rust build script and V2 `arm64-decompile` config (`Generated/*Decomp.lean`), alongside x86-64 V5 configs. |
| **Pure Mathematics (`Proofs/Math/`)** | `Interval`, `DeclarativeCore`, `Declarative`, `Render32Length`, `ChooseDecimalBounds`, `D2DModel`, `D2DTable*`, `D2DEquiv*`, `F2DModel`, `F2DTable`, `F2DEquiv*`, `F2DFields` | Proves Option A (`RoundsTo`) ↔ Option B (`InRyuInterval`), declarative adequacy and uniqueness of `render64`/`render32`, `render32` 16-byte length bound, and equivalence of Ryu's `d2d`/`f2d` integer algorithms with `chooseDecimal64`/`chooseDecimal32`. |
| **Shared Contracts & Pure Helpers (`Proofs/Shared/`)** | `Interfaces`, `RoTables`, `WriteMantissaDigits`, `Format32/{PrettyLemmas,Step3Arith,Step4Lemmas}`, `Format64/{PrettyLemmas,Step3Cert,Step3Lane,Step3NegCert}` | Placement-generic `AbiSpec` contracts, existential `*Iface` bundles (`RyuMemmoveIface`, `RyuWriteMantissaIface`, `RyuFormat64Iface`, `RyuFormat32Iface`, `RyuEntryIface`), low-RSS `withNat`-checked `.rodata` lemmas (`"inf"`, `"-inf"`, `"NaN"`, `DIGIT_TABLE`, `DOUBLE_POW5_SPLIT`, `DOUBLE_POW5_INV_SPLIT`), and arithmetic/formatting helper lemmas. |
| **AArch64 ProofLib V2 (`Proofs/V2/`)** | `Memmove`, `WriteMantissa`, `RyuFormatF64`, `RyuFormatF32`, `CliMain`, `Format64/*`, `Format32/*`, `Link` | Stable V2 (`VDec.V2` + `AtomSep` + structured `ipm` DSL) proofs for all 7 Ryu + CLI atoms and whole-binary `elab_static_carve` linking (`ryu_cli_correct_proof`), consumed by [`../Theorems/Top.lean`](../Theorems/Top.lean). |

## Key Invariants & Design Notes

- **Host-independent crate build (`Proofs/Build/build_ryu.sh`)**: Copies `Implementation/` into a temporary staging workspace with `vendor/ryu` symlinked to `third_party/ryu-1.0.23` and compiles without host-path `RUSTFLAGS` so Cargo's crate disambiguator (`CsjwhwT8Uq2Ur`) and `.o` bytes are identical across machines and CI runners.
- **Magic-wand return contract (`ryuFormatF64Spec` / `ryuFormatF32Spec`)**: Returns `ptsTo rb'.x0 dq (render64/32 x) ∗ (ptsTo rb'.x0 dq (render64/32 x) -∗ ptsTo rb.x0 .full buf1)`, unifying `.discarded` `.rodata` slices (`NaN`/`±inf`) and `.full` stack buffer prefixes (finite floats) so `CliMain` passes the returned pointer straight into `muslStdoutWriteSpec` without case-splitting.
- **Stack frames**: `memmove` (`0` B), `write_mantissa_long` (`0` B), `format32` (`48` B), `format64` (`64` B), `ryu_format_f32` (`80` B), `ryu_format_f64` (`96` B), `main` (`208` B = `112` frame + `96` callee max) — zero heap allocation, zero `physMemAvail` budget needed.
