# `CaseStudies/Ryu/`: `ryu` v1.0.23 Whole-Binary Verification (`ryu_cli.elf`)

This standalone Lake package (`casestudy-ryu`) verifies unmodified upstream **`ryu` v1.0.23**
(`dtolnay/ryu`, `Buffer::format::<f64>` and `Buffer::format::<f32>`) inside complete statically
linked AArch64 ([`Implementation/ryu_cli.elf`](Implementation/ryu_cli.elf), `27,920` bytes) and
x86-64 ([`Implementation/ryu_cli_x86_64.elf`](Implementation/ryu_cli_x86_64.elf), `25,624` bytes)
Linux `ET_EXEC` binaries from `_start` through `main` and `exit` against minimal trusted
specifications (`ElfRunsTo` over `Program.pureMem`, zero external hooks, zero heap allocation).

## Build and Audit

```bash
scripts/fetch-upstream-sources.sh ryu             # ryu 1.0.23 crate (checksummed, not committed)
# AArch64 whole-binary build & strict axiom audit:
timeout 600 lake -d CaseStudies/Ryu build --no-ansi
./scripts/axiom-audit --strict --batch CaseStudies.Ryu.Theorems
# x86-64 whole-binary build & strict axiom audit (experimental):
timeout 600 lake -d CaseStudies/Ryu build --no-ansi RyuTheoremsX86
./scripts/axiom-audit --strict --batch CaseStudies.Ryu.Theorems.TopX86
```

## Trusted Surface (`Role::Spec` & `Role::Theorems`)

| File | Content |
|---|---|
| [`Spec/Model.lean`](Spec/Model.lean) | Pure mathematical & executable specification generic over `RyuFormat` (`ryuFormat64`, `ryuFormat32`): `floatVal`, `decimalVal`, `RoundsTo` (Option A), `InRyuInterval` (Option B), `IsShortest`, `IsClosestAmongShortest`, `IsNormalizedDecimal`, `IsRyuDecimal64`/`32`, `ryuLayout64`/`32`, `chooseDecimal64`/`32`, `render64`/`32`, and `RyuOutputSpec64`/`32`. |
| [`Spec/Top.lean`](Spec/Top.lean) | Pinned `ryuCliBytes` (`file_bytes% ... sha256`), `evalRyuStream`, whole-binary `RyuCliStmt` (`ElfRunsTo` under `inputs.Valid`, `oom := fun _ _ => False`, `Program.pureMem`), and declarative statements `RyuRender64DeclarativeStmt`, `RyuRender32DeclarativeStmt`, `RyuIntervalIffRoundsTo64Stmt`, `RyuIntervalIffRoundsTo32Stmt`. |
| [`Spec/TopX86.lean`](Spec/TopX86.lean) | Experimental x86-64 whole-binary specification (`RyuCliStmtX86`) pinning `ryuCliX86Bytes` (`Implementation/ryu_cli_x86_64.elf`). |
| [`Theorems/Top.lean`](Theorems/Top.lean) | Closed, zero-`sorry` end-to-end AArch64 theorems backed by **ProofLib V2** (`Role::Theorems`). |
| [`Theorems/TopX86.lean`](Theorems/TopX86.lean) | Closed, zero-`sorry` end-to-end x86-64 theorem (`ryu_cli_x86_verified : RyuCliStmtX86`) backed by **ProofLib X86** (`Role::Theorems`). |
| [`Theorems.lean`](Theorems.lean) | Top-level umbrella re-exporting `Theorems/Top.lean`. |
| [`Implementation/src/lib.rs`](Implementation/src/lib.rs) | `#![no_std]` C-ABI wrappers `ryu_format_f64`, `ryu_format_f32`, and `memmove`. |
| [`Implementation/ryu_cli.c`](Implementation/ryu_cli.c) | Constant-memory streaming CLI reading tagged LE records (`'d'` + 8 B `f64`, `'f'` + 4 B `f32`) from `stdin` and writing formatted decimals + `'\n'` to `stdout`. |
| `third_party/ryu-1.0.23/` (fetched) | Unmodified upstream `ryu` v1.0.23 crate. |

## Verification Plan

### Phase 1: Specification, Pure Math, & Atom Extraction {#phase-1}
- Pin static `ryu_cli.elf` (`snapshot-link --stock` with `VerifiedLibraries/Musl`).
- Port `Spec/Model.lean`, whole-binary `Spec/Top.lean`, and all `Proofs/Math/*.lean` mathematical
  equivalence and declarative adequacy proofs (`0 sorry`).
- Extract `AtomSep` atoms (`RyuAtoms`, `RyuCliMainAtoms`) and ELF placement (`RyuCliBinPlacement`).

### Phase 2: Leaf Atoms & CLI Driver {#phase-2}
- Define placement-generic `AbiSpec` contracts and `.rodata` table lemmas (`Proofs/Shared/Interfaces.lean`,
  `Proofs/Shared/RoTables.lean`).
- Prove `memmove`, `write_mantissa_long`, `ryu_format_f64`, `ryu_format_f32`, and `main`.

### Phase 3: Core Formatters (`format32` & `format64`) {#phase-3}
- Port Step 3 (table lookup & `mulShift`), Step 4 (interval shrinking), and Pretty decimal layout
  segments of `ryu::pretty::format32` and `ryu::pretty::format64` onto `AtomSep` (`ProofLib` V2,
  `Proofs/V2/`), alongside x86-64 ProofLib V5 (`Proofs/X86/`).

### Phase 4: Whole-Binary Linking & Audit {#phase-4}
- Link all verified atoms (`VerifiedLibraries.Musl`, `Ryu`, `RyuCliMain`) via `elab_static_carve`
  and `musl_execve_start_reaches` in `Proofs/V2/Link.lean`.
- Export `ryu_cli_correct : RyuCliStmt` in `Theorems/Top.lean`, and pass strict axiom & trust audits.
