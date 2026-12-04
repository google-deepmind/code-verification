# `arm64-decompile`

Deterministic AArch64-to-`LowIR` decompiler for `ProofLib.VDec`.

Reads an extracted `Carbon.ObjLink` `*Atoms.lean` (+ companion `.bin`) file, automatically infers module paths, ABI signatures, callee/indirect call arities, and stack-frame layout (using DWARF/`.elf`/`.o`/`.a`/`*Index.json` when available plus static inter-procedural and dataflow analysis), lifts the function into `VDec.IR.IRFn`, and emits a standalone Lean 4 module with a kernel-checked `decide +kernel` translation certificate.

## Declarative TOML Config & Out-of-Source Generation (Recommended)

Packages declare their decompilation targets in a small committed `Proofs/Build/decompile.toml` and generate `*Decomp.lean` files **out-of-source into `Generated/`** (gitignored, excluded from Proof LOC measurements) during `lake build` (`ensureDecompiles` in `scripts/LakeExports.lean`):

```toml
# CaseStudies/<Campaign>/Proofs/Build/decompile.toml
base_dir = "../.."
atoms = "Generated/WidgetAtoms.lean"
out_dir = "Generated"

[[fn]]
atom = "widget"
out = "WidgetDecomp.lean"

[[fn]]
atom = "big_loop"
fn_name = "bigLoop"
out = "BigLoopDecomp.lean"
max_block_insns = 128
shards = 4
```

Then import the generated module privately from `Proofs/`:

```lean
import CaseStudies.<Campaign>.Generated.WidgetDecomp
```

Run standalone (or selectively with `--only`):

```bash
cargo run --release --locked --manifest-path tools/Cargo.toml --bin arm64-decompile -- \
  --config CaseStudies/<Campaign>/Proofs/Build/decompile.toml
```

### TOML Schema (`decompile.toml`)

- **Top-level defaults** (inherited by every `[[fn]]` entry unless overridden): `base_dir` (default `"."`, relative to the TOML file's directory), `out_dir` (default `"Generated"`), `atoms`, `mode` (`"fn"` | `"leaf"`), `atom_import`, `dwarf`, `no_dwarf`, `extra_imports`, `open`, `max_block_insns`, `emit_pure` (omit = auto, `true` = require, `false` = disable), `emit_monadic`, `emit_high`, `emit_lenses`, `layout_json`, `struct_specs`, `shards`.
- **Per-target `[[fn]]` fields**: `atom` (required), `out` (optional; defaults to `<UpperCamel(fn_name)>Decomp.lean` under `out_dir`), `fn_name`, `namespace`, `atom_expr`, `args` (e.g. `["x0", "x1"]` or `[]`), `ret` (e.g. `["x0"]`, `["x0", "x1"]`, or `[]`), `call_sigs`, `indirect_sigs`, `max_callee_stack`, `allocas`, `dwarf_fn`, `names`, `param_structs`, plus any top-level default override.
- **Batch flags**: `--config <path>`, `--base-dir <dir>` (override `base_dir`), `--out-manifest <path>` (write sorted relative output paths for Lake), `--only <atom|fn_name|stem>` (repeatable filter). Unchanged files keep their mtimes (`write_if_changed`) and obsolete shard files are cleaned automatically.

## Direct Single-Function CLI

```bash
cargo run --release --locked --manifest-path tools/Cargo.toml --bin arm64-decompile -- \
  --atoms MyPkg/Generated/WidgetAtoms.lean \
  --atom widget \
  --out MyPkg/Generated/WidgetDecomp.lean
```

With the minimal invocation above, `arm64-decompile` defaults to `--mode fn`, prints a compact provenance summary to `stderr` (silence with `-q`), and automatically infers:
- **`--atom-import` & `--namespace` & `--open`**: derived from `--atoms`, `--out`, and the `namespace` declared in `*Atoms.lean`.
- **`--args` & `--ret`**: inferred from DWARF (auto-discovered nearby or supplied via `--dwarf <path>`) combined with static upward-exposed liveness and dead-under-void return analysis (`x0..x7`, `x8` `sret`, void, and 2-register `(x0, x1)` returns).
- **`--call-sig` & `--indirect-sig`**: resolved per callee via DWARF → sibling atoms in the same `*Atoms.lean` → built-in C/libc table → caller-site static dataflow.
- **`--allocas`**: inferred from escaped `sp`/`x29` addresses (promoting directly-stored escaped buffers from private slots) and refined with DWARF local variable sizes when available.
- **Shallow `VDec.Extract` output**: emitted automatically (`<fn>Pure*`/`<fn>PureFuel*` + `extractPure`/`extractState` proofs) whenever the lifted function is eligible, and skipped cleanly otherwise.

### Modes & Override Flags

- **Modes**: `--mode fn` (default: stack frames, spills, allocas, direct/indirect calls, PC-relative addressing, NEON SIMD) or `--mode leaf` (frameless, zero-relocation `LeafSound` certificates).
- **DWARF**: `--dwarf <path>` (repeatable; accepts `.elf`, `.o`, `.a`, or `*Index.json`), `--no-dwarf` (disable auto-discovery).
- **ABI overrides**: `--args x0,x1` (`--args ""` for 0 args), `--ret x0` / `--ret x0,x1` (`--ret ""` for void), `--call-sig name:a:r` / `atom:id_expr:a:r`, `--indirect-sig <off>:a:r` / `default:a:r` / `tail:<off>:a` / `tail-default:a`, `--allocas off:sz,...`, `--max-callee-stack <N>`.
- **Output & build controls**: `--fn-name <id>`, `--atom-import <Mod>`, `--namespace <Ns>`, `--extra-import <Mod>`, `--open <Ns>`, `--emit-pure` (require `VDec.Extract`), `--no-pure` (disable `VDec.Extract`), `--emit-monadic`, `--emit-high`, `--emit-lenses`, `--emit-shared-lenses`, `--shards <N>` (parallel per-block Lake shard modules), `-q` / `--quiet`.

## High-IR & Lens/Codec Passes

When `--emit-high` or `--emit-lenses` / `--emit-shared-lenses` is enabled, `arm64-decompile` runs five deterministic analysis and lowering passes paired with `ProofLib/VDec/High/` (auto-importing only the Lean modules referenced by the emitted output):

- **Expression & guard normalization (`src/norm.rs` → `ProofLib.VDec.High.Norm`)**: Fixpoint normalizer over High-IR expressions and branch guards (cast-tower collapse, algebraic & `allOnes` constant folding, `cmn` equality/signed-flag reductions, non-wrapping unsigned range-shift folding, guard negation push, and `ite`-bool roundtrip collapse), discharged in Lean via `vdec_norm`.
- **Static `.rodata` inlining (`src/rodata_inline.rs` → `ProofLib.VDec.High.Rodata`)**: Tracks symbolic `.rodata` addresses during High-IR lowering, inlining relocation-free scalar constants and contiguous indexed lookup tables (default cap `256` entries) into `roTableLookup{8,16,32,64}` and `RodataTablesOk` requirements.
- **Counted `Nat`-loop lifting (`src/nat_loops.rs` → `ProofLib.VDec.High.NatLoops`)**: Detects counted SSA natural loops (`<u`, `!=`, `≤u`, zero-based unit-stride or affine-pointer stride) and lowers them to `forRange` / `valForLoop` / `valFind` with `whileFuel_eq_forRange_{nat,affine}` bridge lemmas.
- **Contiguous & SIMD store coalescing (`src/coalesce.rs` → `ProofLib.VDec.High.StoreCoalesce`)**: Tracks per-base byte-map store sequences across scalar and SIMD (`stp x,x`, `str q`, `stp q,q`) initializations, respecting overwrites and aliasing barriers and coalescing runs into canonical ascending byte payloads or 8-byte word-patch windows (`writeRWRegions_coalesce_*`).
- **DWARF5 enum/niche & `[T; N]` array recovery (`src/dwarf_enum.rs` → `ProofLib.VDec.High.EnumLens`)**: Reads DWARF5 `DW_TAG_enumeration_type`, `DW_TAG_variant_part`, and `DW_TAG_array_type` directly from `.elf`/`.o`/`.a` via `gimli`/`object`, transparently unwraps `MaybeUninit<T>` / `ManuallyDrop<T>`, and feeds `src/lens_emit.rs` to emit `CEnumCodec`, `FlagEnumCodec`, `SingleWordNicheCodec`, `Packed2NicheCodec`, `TaggedEnumCodec`, and arbitrary-stride `ArrayFieldLens` declarations.

## Build & Test

```bash
cargo test --locked --manifest-path tools/Cargo.toml --package arm64-decompile
cargo build --release --locked --manifest-path tools/Cargo.toml --bin arm64-decompile
```
