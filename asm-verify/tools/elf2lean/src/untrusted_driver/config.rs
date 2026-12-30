// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! CLI Argument Definitions and `translation.toml` Configuration Loader
//! (`untrusted_driver::config`) — `[OUTSIDE TCB]`.
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (parses CLI flags and `translation.toml` files to configure
//!   which Rust crates or C/C++ translation units the build driver compiles and where generated files
//!   are written; does not parse ELF bytes, link sections, or emit trusted Lean definitions).
//! - **Purpose:** Defines the [`Cli`] / [`CommandName`] command-line interface, the
//!   [`TranslationConfig`] / [`ExportConfig`] / [`ExportTarget`] schema and loader
//!   ([`load_config`], [`load_configs`], [`select_configs`], [`apply_overrides`]), and the
//!   deterministic compiler flag sets ([`DETERMINISTIC_CODEGEN_FLAGS`], [`NATIVE_CFLAGS`],
//!   [`NATIVE_CXX_EXTRA_FLAGS`]).
//!
//! # Key Types & Functions
//! - [`Cli`], [`CommandName`]: `clap` CLI definition for `elf2lean`.
//! - [`TranslationConfig`], [`ExportConfig`], [`ExportTarget`]: `translation.toml` schema and
//!   resolved configuration.
//! - [`load_config`], [`load_configs`], [`select_configs`], [`apply_overrides`],
//!   [`default_config_paths`]: Configuration loading, filtering, and CLI flag overrides.
//! - [`DEFAULT_TARGET`], [`DETERMINISTIC_CODEGEN_FLAGS`], [`NATIVE_CFLAGS`],
//!   [`NATIVE_CXX_EXTRA_FLAGS`], [`native_cflags_string`], [`native_cxxflags_string`]:
//!   Deterministic Rust, C, and C++ compilation flags.
//!
//! # When to Read This File
//! - Read this file when adding fields to `translation.toml`, adding CLI options, or changing path
//!   resolution for `--out-dir` / `--output`.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use clap::{Parser, Subcommand};
use itertools::Itertools;
use serde::Deserialize;

use crate::trusted_common::{
    Arch, ConfiguredExtern, ExternKind, ObjModuleMeta, sha256_hex, upper_camel,
};

pub const DEFAULT_TARGET: &str = "aarch64-unknown-linux-gnu";
pub const DEFAULT_TARGET_X86_64: &str = "x86_64-unknown-linux-gnu";
pub const DEFAULT_CONFIG_REL_PATHS: &[&str] = &[
    "CaseStudies/Hpack/Implementation/translation.toml",
    "CaseStudies/U128/Implementation/translation.toml",
    "CaseStudies/Protobuf/Implementation/translation.toml",
    "CaseStudies/Postcard/Implementation/translation.toml",
    "CaseStudies/Zerocopy/Implementation/translation.toml",
];
pub const DETERMINISTIC_CODEGEN_FLAGS: &[&str] = &[
    "-C",
    "target-cpu=generic",
    "-C",
    "no-vectorize-slp",
    "-C",
    "no-vectorize-loops",
];

/// Environment variable fallback for `--perturb-layout <BYTES>` when not passed on the CLI.
pub const PERTURB_LAYOUT_ENV: &str = "ELF2LEAN_PERTURB_BYTES";
/// Deprecated compat alias for `ELF2LEAN_PERTURB_BYTES` (still used by downstream repos).
const LEGACY_PERTURB_LAYOUT_ENV: &str = "RUST_OBJ2LEAN_PERTURB_BYTES";

/// Validate that a layout-perturbation byte count is a multiple of 4.
pub fn validate_perturb_layout_bytes(bytes: u64, source: &str) -> Result<u64> {
    if bytes % 4 != 0 {
        bail!("{source}: layout perturbation byte count ({bytes}) must be a multiple of 4");
    }
    Ok(bytes)
}

fn parse_arch_arg(raw: &str) -> std::result::Result<Arch, String> {
    Arch::parse(raw).ok_or_else(|| {
        format!("invalid `--arch` value `{raw}`: expected `aarch64` or `x86_64`")
    })
}

fn parse_perturb_layout_arg(raw: &str) -> std::result::Result<u64, String> {
    let bytes: u64 = raw.trim().parse().map_err(|_| {
        format!("invalid `--perturb-layout` value `{raw}`: expected a non-negative integer multiple of 4")
    })?;
    validate_perturb_layout_bytes(bytes, "`--perturb-layout`").map_err(|e| e.to_string())
}

/// Resolve the active layout-perturbation byte count with precedence:
/// `--perturb-layout <BYTES>` CLI flag > `$ELF2LEAN_PERTURB_BYTES` env var > `0`.
pub fn resolve_perturb_layout_bytes(
    cli_flag: Option<u64>,
    env_val: Option<&str>,
) -> Result<u64> {
    if let Some(b) = cli_flag {
        return validate_perturb_layout_bytes(b, "`--perturb-layout`");
    }
    if let Some(raw) = env_val.map(str::trim).filter(|s| !s.is_empty()) {
        let b: u64 = raw.parse().with_context(|| {
            format!(
                "invalid `{PERTURB_LAYOUT_ENV}` value `{raw}` (expected a non-negative integer multiple of 4)"
            )
        })?;
        return validate_perturb_layout_bytes(b, &format!("`{PERTURB_LAYOUT_ENV}`"));
    }
    Ok(0)
}

// ---------------------------------------------------------------------------
// CLI definitions
// ---------------------------------------------------------------------------

#[derive(Parser, Debug)]
#[command(
    about = "Extract fine-grained relocatable AArch64 section atoms (`AtomSep.ObjLink`) and ELF64 placement witnesses to Lean 4.",
    after_help = "Additional subcommands (dispatched directly):\n  layout          Print DWARF struct/union layouts (`elf2lean layout --help`)\n\nEnvironment variables:\n  ELF2LEAN_PERTURB_BYTES=<BYTES>  Fallback for `--perturb-layout <BYTES>` when not set on the CLI.\n\nExamples:\n  tools/target/release/elf2lean --config CaseStudies/<Campaign>/Implementation/translation.toml\n  tools/target/release/elf2lean --check --only MyTarget\n  tools/target/release/elf2lean print-cflags\n  tools/target/release/elf2lean layout path/to/file.o MyStruct"
)]
pub struct Cli {
    /// Path(s) to per-crate TOML translation configuration file(s).
    /// May be specified multiple times; defaults to all crate `translation.toml` files under `VerifiedLibraries/*/Implementation/` and `CaseStudies/*/Implementation/`.
    #[arg(short, long = "config", value_name = "FILE", global = true)]
    pub config: Vec<PathBuf>,

    /// Output base directory for generated `.lean` files (resolves each target's relative `lean_file` under `<DIR>`).
    // Deprecated CLI alias `--out-root` is retained for downstream compatibility.
    #[arg(long = "out-dir", alias = "out-root", value_name = "DIR", global = true)]
    pub out_dir: Option<PathBuf>,

    /// Explicit output `.lean` file path when exporting a single target.
    #[arg(short = 'o', long = "output", value_name = "FILE", global = true)]
    pub output: Option<PathBuf>,

    /// Override the Lean module prefix for generated modules (e.g. `CaseStudies.<Lib>.Generated`).
    #[arg(long = "module-prefix", value_name = "PREFIX", global = true)]
    pub module_prefix: Option<String>,

    /// Override the top-level Lean namespace prefix (defaults to `Examples`).
    #[arg(long = "namespace-prefix", value_name = "PREFIX", global = true)]
    pub namespace_prefix: Option<String>,

    /// Override the target's sub-namespace inside the namespace prefix (pass `""` to clear).
    #[arg(long = "sub-namespace", value_name = "NAMESPACE", global = true)]
    pub sub_namespace: Option<String>,

    /// Deterministically shift `.text` and `.rodata`/`.data` symbol offsets by `<BYTES>`
    /// (must be a multiple of 4; falls back to `$ELF2LEAN_PERTURB_BYTES`).
    #[arg(
        long = "perturb-layout",
        value_name = "BYTES",
        global = true,
        value_parser = parse_perturb_layout_arg
    )]
    pub perturb_layout: Option<u64>,

    /// Emit pre-link `<ObjName>ExtractedObj.lean` (`List Obj.ExtractedObj`) and its `.bin`
    /// sidecar directly from `trusted_extractor`.
    #[arg(long = "extracted-obj", global = true)]
    pub extracted_obj: bool,

    /// Emit advisory LLVM/MIR/Clang compiler-oracle sidecars (`.ll`, `.mir`, `.opt.yaml`,
    /// `.layouts.txt`) into `<atoms_dir>/.oracle/` for `arm64-decompile` (outside TCB).
    #[arg(long = "emit-oracle", global = true)]
    pub emit_oracle: bool,

    /// Target architecture (`aarch64` or `x86_64`); overrides `arch` in `translation.toml` and
    /// selects target flags for `print-cflags` / `print-cxxflags`. When omitted, inferred from
    /// object `e_machine` or defaults to `aarch64`.
    #[arg(
        long = "arch",
        value_name = "ARCH",
        global = true,
        value_parser = parse_arch_arg
    )]
    pub arch: Option<Arch>,

    /// Linked static ELF64 binary to emit `<ObjName>Placement.lean` (`LinkPlacement` +
    /// `PT_LOAD` slice theorems) against.
    #[arg(long = "elf", value_name = "ELF_FILE")]
    pub elf: Option<PathBuf>,

    /// Do not write: fail if a generated file differs from what the compiler produces now.
    #[arg(long)]
    pub check: bool,

    /// Only export the named target(s) from the translation config(s).
    #[arg(long = "only", value_name = "NAME")]
    pub only: Vec<String>,

    #[command(subcommand)]
    pub command: Option<CommandName>,
}

#[derive(Subcommand, Debug)]
pub enum CommandName {
    /// Export fine-grained `AtomSep.ObjLink` atoms (and optional ELF64 placement witnesses) to Lean 4 (default).
    #[command(
        after_help = "Examples:\n  tools/target/release/elf2lean export --config CaseStudies/<Campaign>/Implementation/translation.toml\n  tools/target/release/elf2lean export --check --only MyTarget"
    )]
    Export {
        /// Linked static ELF64 binary to emit `<ObjName>Placement.lean` (`LinkPlacement` +
        /// `PT_LOAD` slice theorems) against.
        #[arg(long = "elf", value_name = "ELF_FILE")]
        elf: Option<PathBuf>,

        /// Do not write: fail if a generated file differs from what the compiler produces now.
        #[arg(long)]
        check: bool,

        /// Only export the named target(s) from the translation config(s).
        #[arg(long = "only", value_name = "NAME")]
        only: Vec<String>,
    },
    /// Extract placement-generic `CodeAtom`s (and optionally Go `ObjDataAtom`s) directly from a
    /// static AArch64 `ET_EXEC` ELF64 binary (unstripped or `-s -w` stripped via `.gopclntab`).
    #[command(name = "extract-elf")]
    ExtractElf {
        /// Linked static AArch64 `ET_EXEC` ELF64 binary to extract atoms from.
        #[arg(long = "elf", value_name = "ELF_FILE")]
        elf_file: PathBuf,

        /// Optional companion unstripped ELF supplying `.symtab` symbols for a stripped `--elf`.
        #[arg(long = "sym-elf", value_name = "SYM_ELF_FILE")]
        sym_elf: Option<PathBuf>,

        /// Symbol-name prefix filter (repeatable; e.g. `--prefix main. --prefix runtime.`).
        #[arg(long = "prefix", value_name = "PREFIX")]
        prefixes: Vec<String>,

        /// Root function symbols (exact name or prefix ending in `.` or `*`) for reachable
        /// call-graph cone slicing (repeatable).
        #[arg(long = "root", value_name = "SYM")]
        roots: Vec<String>,

        /// When combined with `--root` and `--prefix`, restrict to the intersection of the
        /// reachable cone and `--prefix`.
        #[arg(long = "cone-only")]
        cone_only: bool,

        /// Extract all executable functions in the ELF (ignoring `--prefix` / `--root`).
        #[arg(long)]
        all: bool,

        /// Also extract Go static `ObjDataAtom`s (`firstmoduledata`, `gcdata`/`gcbss`,
        /// `..inittask`, referenced `go:funcdesc`/`go:itab`/`go:type`, and `.rodata`/`.data`/`.bss`).
        #[arg(long = "extract-data")]
        extract_data: bool,

        /// Additional data symbol prefixes to extract unconditionally with `--extract-data`.
        #[arg(long = "extra-data-prefix", value_name = "PREFIX")]
        extra_data_prefixes: Vec<String>,

        /// Optional second static ELF64 binary for 2-ELF differential relocation verification.
        #[arg(long = "verify-elf", value_name = "ELF2_FILE")]
        verify_elf: Option<PathBuf>,

        /// Optional Lean namespace wrapping the emitted atoms module.
        #[arg(long = "module-name", value_name = "NAMESPACE")]
        module_name: Option<String>,

        /// Output `.lean` file path (omit to print extraction/verification summary only).
        #[arg(long = "out", value_name = "LEAN_FILE")]
        out: Option<PathBuf>,

        /// `AtomId.unit` name for extracted atoms (defaults to the ELF file stem).
        #[arg(long = "unit-name", value_name = "UNIT")]
        unit_name: Option<String>,

        /// Emit all atom byte arrays inline (no companion `.bin` sidecar).
        #[arg(long = "inline-all")]
        inline_all: bool,

        /// Do not write: fail if `--out` differs from disk.
        #[arg(long)]
        check: bool,
    },
    /// Emit a single unified ELF64 `LinkPlacement` + `PT_LOAD` slice witness across one or more
    /// separately compiled atom bundles (`VerifiedLibraries/*`, `CaseStudies/*`, `main.c`).
    #[command(name = "place-elf")]
    PlaceElf {
        /// Linked static AArch64 ELF64 binary to match.
        #[arg(long = "elf", value_name = "ELF_FILE")]
        elf_file: PathBuf,

        /// Optional expected lowercase hex SHA-256 of `--elf`.
        #[arg(long = "elf-sha256", value_name = "HEX")]
        elf_sha256: Option<String>,

        /// Optional companion unstripped ELF supplying `.symtab` symbols for a stripped `--elf`.
        #[arg(long = "sym-elf", value_name = "SYM_ELF_FILE")]
        sym_elf: Option<PathBuf>,

        /// Output `.lean` file path for the combined placement witness.
        #[arg(long = "placement-out", value_name = "LEAN_FILE")]
        placement_out: PathBuf,

        /// Identifier prefix `<p>` for `<p>HdrBytes`, `<p>Pl`, `<p><Atom>Slice`, `<p>_<atom>_slice_ok`.
        #[arg(long = "prefix", value_name = "IDENT")]
        prefix: String,

        /// Optional Lean namespace wrapping the emitted module.
        #[arg(long = "placement-namespace", value_name = "NAMESPACE")]
        placement_namespace: Option<String>,

        /// Atom bundle unit specification `<config.toml>=<AtomsLeanModule>[:<AtomsLeanNamespace>]`.
        #[arg(long = "unit", value_name = "SPEC")]
        units: Vec<String>,

        /// Direct static-ELF atom unit `<src.elf>=<AtomsLeanModule>[:<AtomsLeanNamespace>]`.
        #[arg(long = "elf-unit", value_name = "SPEC")]
        elf_units: Vec<String>,

        /// Symbol-name prefix filter applied when extracting `--elf-unit` bundles.
        #[arg(long = "elf-unit-prefix", value_name = "PREFIX")]
        elf_unit_prefixes: Vec<String>,

        /// Additional required exported symbol names to verify in `--elf`.
        #[arg(long = "require-export", value_name = "SYM")]
        require_exports: Vec<String>,

        /// Carve linked read-only unwind tables (`.eh_frame_hdr`, `.eh_frame`, `.gcc_except_table`)
        /// as `StaticAtomKind.rawRoSlice` entries in the placement witness.
        #[arg(long = "carve-unwind-tables")]
        carve_unwind_tables: bool,

        /// Do not write: fail if `--placement-out` differs from disk.
        #[arg(long)]
        check: bool,
    },
    /// Emit a Go static ELF64 `LinkPlacement` + `StaticElfConfig` + Go `firstmoduledata` /
    /// `gcdata`/`gcbss` / `..inittask` placement witness directly consumable by `elab_static_carve`.
    #[command(name = "place-go-elf")]
    PlaceGoElf {
        /// Linked static AArch64 Go `ET_EXEC` ELF64 binary (stripped or unstripped).
        #[arg(long = "elf", value_name = "ELF_FILE")]
        elf_file: PathBuf,

        /// Optional expected lowercase hex SHA-256 of `--elf`.
        #[arg(long = "elf-sha256", value_name = "HEX")]
        elf_sha256: Option<String>,

        /// Optional companion unstripped Go ELF supplying `.symtab` symbols for a stripped `--elf`.
        #[arg(long = "sym-elf", value_name = "SYM_ELF_FILE")]
        sym_elf: Option<PathBuf>,

        /// Output `.lean` file path for the Go placement witness (`StaticElfConfig` + Go metadata).
        #[arg(long = "placement-out", value_name = "LEAN_FILE")]
        placement_out: PathBuf,

        /// Identifier prefix `<p>` for `<p>HdrBytes`, `<p>Pl`, `<p>StaticConfig`, `<p>GoInitTasks`, ...
        #[arg(long = "prefix", value_name = "IDENT")]
        prefix: String,

        /// Optional Lean namespace wrapping the emitted module.
        #[arg(long = "placement-namespace", value_name = "NAMESPACE")]
        placement_namespace: Option<String>,

        /// Optional `translation.toml` unit specs `<config.toml>=<AtomsLeanModule>[:<AtomsNs>]`.
        #[arg(long = "unit", value_name = "SPEC")]
        units: Vec<String>,

        /// Optional pre-extracted Go ELF unit specs `<src.elf>=<AtomsLeanModule>[:<AtomsNs>]`.
        #[arg(long = "elf-unit", value_name = "SPEC")]
        elf_units: Vec<String>,

        /// Symbol-name prefix filter applied when extracting `--elf-unit` or single-ELF atoms.
        #[arg(long = "elf-unit-prefix", alias = "extract-prefix", value_name = "PREFIX")]
        extract_prefixes: Vec<String>,

        /// Root function symbols for call-graph cone slicing in single-ELF mode.
        #[arg(long = "root", value_name = "SYM")]
        roots: Vec<String>,

        /// In single-ELF mode (when no `--unit`/`--elf-unit` is given), write extracted atoms to
        /// this `.lean` path and import `--atoms-module` in the placement witness.
        #[arg(long = "atoms-out", value_name = "LEAN_FILE")]
        atoms_out: Option<PathBuf>,

        /// Lean module import name for `--atoms-out` (inferred from `--atoms-out` if omitted).
        #[arg(long = "atoms-module", value_name = "MODULE")]
        atoms_module: Option<String>,

        /// `AtomId.unit` name for single-ELF extraction (defaults to `--prefix`).
        #[arg(long = "unit-name", value_name = "UNIT")]
        unit_name: Option<String>,

        /// Also extract Go static `ObjDataAtom`s in single-ELF mode.
        #[arg(long = "extract-data")]
        extract_data: bool,

        /// Disable automatic `.gopclntab` (`pcHeader`/`findfunctab`) raw RO slice carving.
        #[arg(long = "no-carve-gopclntab")]
        no_carve_gopclntab: bool,

        /// Disable automatic `runtime.gcdata` / `runtime.gcbss` raw RO slice carving.
        #[arg(long = "no-carve-gc-bitmaps")]
        no_carve_gc_bitmaps: bool,

        /// Disable emitting `<p>GoInitTasks` ordered init-task witness.
        #[arg(long = "no-inittask-witness")]
        no_inittask_witness: bool,

        /// Disable emitting `<p>Go*` `firstmoduledata` section-bound constants.
        #[arg(long = "no-data-split")]
        no_data_split: bool,

        /// Additional required exported symbol names to verify in `--elf`.
        #[arg(long = "require-export", value_name = "SYM")]
        require_exports: Vec<String>,

        /// Do not write: fail if generated file(s) differ from disk.
        #[arg(long)]
        check: bool,
    },
    /// Print the verification-friendly C compiler flags (`NATIVE_CFLAGS`), space-separated.
    #[command(
        name = "print-cflags",
        alias = "cflags",
        after_help = "Examples:\n  tools/target/release/elf2lean print-cflags"
    )]
    PrintCflags,
    /// Print the verification-friendly C++ compiler flags (`NATIVE_CFLAGS` + `NATIVE_CXX_EXTRA_FLAGS`), space-separated.
    #[command(
        name = "print-cxxflags",
        alias = "cxxflags",
        after_help = "Examples:\n  tools/target/release/elf2lean print-cxxflags"
    )]
    PrintCxxflags,
}

// ---------------------------------------------------------------------------
// Translation Configuration (`translation.toml`)
// ---------------------------------------------------------------------------

/// A `translation.toml`: either a pure-Rust configuration (`crates` and optional
/// `[[sysroot_objects]]`) or a pure-C configuration (`[native_compiler]`,
/// `[[native_objects]]`, `c_sources`, `c_objects`, `c_archives`, `build_script`,
/// `build_command`), extracted into one trusted `Obj` module and its lemma files.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TranslationConfig {
    pub crate_dir: Option<PathBuf>,
    /// Target CPU architecture (`"aarch64"` or `"x86_64"`). When omitted, auto-inferred from
    /// object `e_machine` for prebuilt `.o`/`.a` inputs and defaults to AArch64 for compilation.
    pub arch: Option<String>,
    /// Rust target triple for `cargo rustc` and sysroot `.rlib` lookup
    /// (defaults to [`DEFAULT_TARGET`], `"aarch64-unknown-linux-gnu"`, or
    /// [`DEFAULT_TARGET_X86_64`] when `arch = "x86_64"`).
    pub target: Option<String>,
    /// Rust crates whose `.o` files are extracted (default: the package in `crate_dir`;
    /// must be omitted for pure-C configurations).
    pub crates: Option<Vec<String>>,
    /// Stem of the generated Lean names: `<obj_name>Atoms`, `<obj_name>Placement`, `<obj_name>ExtractedObj`.
    pub obj_name: String,
    /// Deprecated compat shim for downstream `translation.toml` files (anchors `<ObjName>ExtractedObj.lean`
    /// and fallback `Generated/` directory when `targets` is empty).
    pub obj_file: Option<PathBuf>,
    /// Deprecated compat shim for downstream `translation.toml` files (ignored).
    pub code_file: Option<PathBuf>,
    /// Deprecated compat shim for downstream `translation.toml` files (ignored).
    #[serde(default)]
    pub layout_generic_relocs: bool,
    /// Deprecated compat shim for downstream `translation.toml` files (ignored).
    #[serde(default)]
    pub slice_stubs_in_code: bool,
    /// Deprecated compat shim for downstream `translation.toml` files (still forwarded to `snapshot-link`
    /// and `spec-oracle` for `DataLayout::PageSeparated`).
    #[serde(default)]
    pub page_separate_data: bool,
    /// Opt in to skipping `.gcc_except_table*` LSDA sections during per-object atom extraction
    /// for C++ exception-handling targets (carved at link time via `place-elf --carve-unwind-tables`).
    #[serde(default)]
    pub allow_exceptions: bool,
    /// Deprecated compat shim for downstream `translation.toml` files (ignored).
    #[serde(default)]
    pub legacy_linked_image: bool,
    /// Deprecated compat shim for downstream `translation.toml` files (also accepted inside `[placed]`).
    #[serde(default)]
    pub placed_only: bool,
    pub namespace_prefix: Option<String>,
    pub title: Option<String>,
    #[serde(default)]
    pub license_header: Vec<String>,
    pub upstream: Option<UpstreamConfig>,
    #[serde(default)]
    pub hashed_inputs: Vec<String>,
    /// Extra `rustc` flags appended to `RUSTFLAGS` for the whole build (every crate, including
    /// dependencies), one argument per entry, e.g. `["--cfg", "aes_backend=\"soft\""]`.
    #[serde(default)]
    pub rustflags: Vec<String>,
    /// Functions to extract from the precompiled objects of sysroot crates (loaded after
    /// the crates' or native objects, in this order).
    #[serde(default)]
    pub sysroot_objects: Vec<SysrootObjectConfig>,
    /// The C/C++ compiler configuration for `[[native_objects]]` / `c_sources` / `cxx_sources` / `build_script`.
    pub native_compiler: Option<NativeCompilerConfig>,
    /// C/C++ translation units compiled to AArch64 and extracted in full (in this order).
    #[serde(default)]
    pub native_objects: Vec<NativeObjectConfig>,
    /// C source files (`.c`, relative to the config directory) compiled with the configured
    /// native compiler using `NATIVE_CFLAGS` + `c_flags` and extracted in full.
    #[serde(default)]
    pub c_sources: Vec<PathBuf>,
    /// C++ source files (`.cc` / `.cpp` / `.cxx`, relative to the config directory) compiled
    /// with the configured native compiler using `native_cxxflags()` + `c_flags` + `cxx_flags`
    /// and extracted in full.
    #[serde(default)]
    pub cxx_sources: Vec<PathBuf>,
    /// Pre-compiled relocatable AArch64 ELF `.o` object files (or `.a` archives), relative
    /// to the config directory, loaded directly without recompiling.
    #[serde(default)]
    pub c_objects: Vec<PathBuf>,
    /// Pre-compiled static library archives (`.a`), relative to the config directory, whose
    /// `.o` members are extracted in archive order.
    #[serde(default)]
    pub c_archives: Vec<PathBuf>,
    /// Extra compiler flags appended to `NATIVE_CFLAGS` when compiling `c_sources` /
    /// `cxx_sources` / `[[native_objects]]` and passed in `CFLAGS` / `CXXFLAGS` to
    /// `build_script` / `build_command`.
    #[serde(default)]
    pub c_flags: Vec<String>,
    /// Extra C++ compiler flags appended after `NATIVE_CXX_EXTRA_FLAGS` and `c_flags` when
    /// compiling C++ `cxx_sources` / `[[native_objects]]` and passed in `CXXFLAGS` to
    /// `build_script` / `build_command`.
    #[serde(default)]
    pub cxx_flags: Vec<String>,
    /// Optional build script (relative to the config directory) executed via `sh` before
    /// loading `c_archives`, `c_objects`, `c_sources`, and `[[native_objects]]`.
    pub build_script: Option<PathBuf>,
    /// Optional build command + arguments (executed in the config directory) before loading
    /// `c_archives`, `c_objects`, `c_sources`, and `[[native_objects]]`.
    pub build_command: Option<Vec<String>>,
    /// Explicit external symbol declarations (`[[externs]]`) overriding or specifying the
    /// kind, size, and alignment of undefined symbols.
    #[serde(default)]
    pub externs: Vec<ExternConfig>,
    #[serde(default)]
    pub targets: Vec<TargetConfig>,
    /// `[go_binary]`: deterministic Go static ELF64 build & extraction driver configuration.
    pub go_binary: Option<GoBinaryTomlConfig>,
    /// `[atoms]`: fine-grained `AtomSep.ObjLink` atom and ELF64 placement witness outputs.
    pub atoms: Option<AtomsTomlConfig>,
    /// Deprecated compat shim for downstream `translation.toml` files carrying a `[placed]` table.
    /// Accepts any TOML table; `exports`, `elf`, `elf_sha256`, `extern_boundary`, `placed_only`,
    /// and `emit_extracted_obj` fall back into `[atoms]` when not explicitly set there.
    pub placed: Option<toml::Value>,
}

fn default_true() -> bool {
    true
}

fn default_goos() -> String {
    "linux".to_string()
}

fn default_goarch() -> String {
    "arm64".to_string()
}

/// `[go_binary]`: deterministic Go static ELF64 build configuration in `translation.toml`.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GoBinaryTomlConfig {
    /// Go main package path passed to `go build` (e.g. `"./my_app"` or `"."`).
    pub package: String,
    /// Directory containing `go.mod` (relative to the config directory; auto-detected when omitted).
    pub module_dir: Option<PathBuf>,
    /// Required Go toolchain version (e.g. `"go1.28rc1"` or `"1.28rc1"`).
    pub go_version: Option<String>,
    /// Explicit path to the `go` binary (overrides `$GO` and `$HOME/.local/opt/go-<ver>/bin/go`).
    pub go_bin: Option<PathBuf>,
    /// `GOOS` environment variable (default `"linux"`).
    #[serde(default = "default_goos")]
    pub goos: String,
    /// `GOARCH` environment variable (default `"arm64"`).
    #[serde(default = "default_goarch")]
    pub goarch: String,
    /// `CGO_ENABLED` flag (default `false` for static `ET_EXEC` binaries).
    #[serde(default)]
    pub cgo_enabled: bool,
    /// Pass `-trimpath` for reproducible builds (default `true`).
    #[serde(default = "default_true")]
    pub trimpath: bool,
    /// Pass `-buildvcs=false` when `false` (default `false` for reproducibility).
    #[serde(default)]
    pub buildvcs: bool,
    /// Go linker `-ldflags` string (default `"-s -w"`).
    pub ldflags: Option<String>,
    /// Optional Go compiler `-gcflags` string.
    pub gcflags: Option<String>,
    /// Optional Go build tags (`-tags=...`).
    #[serde(default)]
    pub tags: Vec<String>,
    /// Optional output path (relative to config directory) to persist the compiled ELF binary.
    pub elf_out: Option<PathBuf>,
    /// Optional output path (relative to config directory) to persist the companion unstripped
    /// symbol+DWARF ELF binary.
    pub sym_elf_out: Option<PathBuf>,
    /// Optional expected lowercase hex SHA-256 of the compiled ELF (checked fail-closed).
    pub sha256: Option<String>,
}

/// Resolved `[go_binary]` configuration on [`ExportConfig`].
#[derive(Clone, Debug)]
pub struct GoBinaryConfig {
    pub package: String,
    pub module_dir: PathBuf,
    pub go_version: Option<String>,
    pub go_bin: Option<PathBuf>,
    pub goos: String,
    pub goarch: String,
    pub cgo_enabled: bool,
    pub trimpath: bool,
    pub buildvcs: bool,
    pub ldflags: Option<String>,
    pub gcflags: Option<String>,
    pub tags: Vec<String>,
    pub elf_out: Option<PathBuf>,
    pub sym_elf_out: Option<PathBuf>,
    pub sha256: Option<String>,
}

/// `[atoms]`: fine-grained `AtomSep.ObjLink` atom and ELF64 placement witness outputs.
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AtomsTomlConfig {
    /// Output `.lean` file path for standalone per-atom definitions (default: `<ObjName>Atoms.lean`).
    pub atoms_file: Option<PathBuf>,
    /// Static AArch64 ELF64 executable (relative to the config directory) for placement witness emission.
    pub elf: Option<PathBuf>,
    /// Expected lowercase hex SHA-256 of `elf` (checked fail-closed when set).
    pub elf_sha256: Option<String>,
    /// Output `.lean` file path for the `LinkPlacement` + `PT_LOAD` slice witness (default: `<ObjName>Placement.lean`).
    pub placement_file: Option<PathBuf>,
    /// Identifier prefix `<p>` for `<p>HdrBytes`, `<p>Pl`, `<p><Atom>Slice`, `<p>_<atom>_slice_ok`.
    pub prefix: Option<String>,
    /// Exported symbol names (required in ELF when `elf` is set, and roots when `cone_only = true`).
    #[serde(default)]
    pub exports: Vec<String>,
    /// Defined function/object names treated as external symbol boundaries.
    #[serde(default)]
    pub extern_boundary: Vec<String>,
    /// Rewrite non-weak `TargetRef::Sym` references matching strong exports directly to `TargetRef::Atom`.
    #[serde(default = "default_true")]
    pub bind_strong_exports: bool,
    /// Restrict emitted atoms to the transitive reachability cone of `exports`.
    #[serde(default)]
    pub cone_only: bool,
    /// Also emit pre-link `<ObjName>ExtractedObj.lean` + `.bin` from `trusted_extractor`.
    #[serde(default)]
    pub emit_extracted_obj: bool,
    /// Emit advisory compiler-oracle sidecars (`.ll`, `.mir`, `.opt.yaml`, `.layouts.txt`)
    /// into `oracle_dir` (default: `<atoms_dir>/.oracle/`) for `arm64-decompile` (outside TCB).
    #[serde(default)]
    pub emit_oracle: bool,
    /// Optional output directory for compiler-oracle sidecars (defaults to `<atoms_dir>/.oracle/`).
    pub oracle_dir: Option<PathBuf>,
    /// Byte threshold above which atom contents use a companion `.bin` sidecar + `include_bytes%`.
    pub inline_bytes_threshold: Option<usize>,
    /// Optional shared verified bundle directories referenced by a `[go_binary]` target.
    #[serde(default)]
    pub shared_bundles: Vec<PathBuf>,
    /// Symbol-name prefixes extracted by `[go_binary]` (e.g. `["main."]`).
    #[serde(default)]
    pub extract_prefixes: Vec<String>,
    /// Root function symbols for call-graph cone slicing in `[go_binary]` mode.
    #[serde(default)]
    pub extract_roots: Vec<String>,
    /// Whether `[go_binary]` extracts Go static `ObjDataAtom`s (defaults to `true` for Go).
    pub extract_data: Option<bool>,
    /// Additional data symbol prefixes extracted unconditionally in `[go_binary]` mode.
    #[serde(default)]
    pub extra_data_prefixes: Vec<String>,
    /// Optional output `.lean` file path for `.gopclntab` + Go ABI metadata (`[go_binary]`).
    pub gopclntab_file: Option<PathBuf>,
    /// Optional regex filtering functions emitted into `gopclntab_file`.
    pub gopclntab_func_regex: Option<String>,
    /// Include raw `pctab` / `stackmap` bytes in `gopclntab_file`.
    #[serde(default)]
    pub gopclntab_emit_raw: bool,
    /// Emit Go `ABIInternal`/`ABI0` + `morestack` + `gcWriteBarrier` metadata in `gopclntab_file`
    /// (defaults to `true`).
    pub gopclntab_emit_abi: Option<bool>,
    /// Optional output `.lean` file path for Go DWARF struct layouts (`[go_binary]`).
    pub layout_file: Option<PathBuf>,
    /// Optional struct-name filter for `layout_file`.
    pub layout_filter: Option<String>,
    /// Emit `<p>GoInitTasks` ordered init-task witness in the Go placement module (defaults to `true`).
    pub emit_inittask_witness: Option<bool>,
    /// Emit `<p>Go*` `firstmoduledata` section-bound constants in the Go placement module (defaults to `true`).
    pub emit_data_split: Option<bool>,
}

/// Resolved `[atoms]` configuration on [`ExportConfig`].
#[derive(Clone, Debug)]
pub struct AtomsConfig {
    pub atoms_file: PathBuf,
    pub atoms_module: String,
    pub elf: Option<PathBuf>,
    pub elf_sha256: Option<String>,
    pub placement_file: PathBuf,
    pub placement_module: String,
    pub prefix: String,
    pub exports: Vec<String>,
    pub extern_boundary: Vec<String>,
    pub bind_strong_exports: bool,
    pub cone_only: bool,
    pub emit_extracted_obj: bool,
    pub emit_oracle: bool,
    pub oracle_dir: Option<PathBuf>,
    pub inline_bytes_threshold: usize,
    pub shared_bundles: Vec<PathBuf>,
    pub extract_prefixes: Vec<String>,
    pub extract_roots: Vec<String>,
    pub extract_data: bool,
    pub extra_data_prefixes: Vec<String>,
    pub gopclntab_file: Option<PathBuf>,
    pub gopclntab_func_regex: Option<String>,
    pub gopclntab_emit_raw: bool,
    pub gopclntab_emit_abi: bool,
    pub layout_file: Option<PathBuf>,
    pub layout_filter: Option<String>,
    pub emit_inittask_witness: bool,
    pub emit_data_split: bool,
}

impl AtomsConfig {
    /// Effective output directory for compiler-oracle sidecars: the explicit `oracle_dir` when
    /// configured, otherwise `<atoms_dir>/.oracle` derived from the current `atoms_file` (so
    /// `--output` overrides redirect the default `.oracle` directory alongside `*Atoms.lean`).
    pub fn resolved_oracle_dir(&self) -> PathBuf {
        self.oracle_dir.clone().unwrap_or_else(|| {
            let parent = self.atoms_file.parent().unwrap_or_else(|| Path::new(""));
            if parent.as_os_str().is_empty() {
                PathBuf::from(".oracle")
            } else {
                parent.join(".oracle")
            }
        })
    }
}

/// `[[sysroot_objects]]`: extract the named global functions or objects of a sysroot crate
/// (e.g. `alloc` or `compiler_builtins`), with every section they reach through relocations
/// against local symbols, from the single precompiled `.o` member defining them in the target's
/// sysroot rlib. Relocations against other global symbols are left undefined (resolved like any
/// other extern).
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SysrootObjectConfig {
    /// Crate name of the sysroot rlib (`lib<crate>-<hash>.rlib`).
    #[serde(rename = "crate")]
    pub krate: String,
    /// Optional distinct object name (a C identifier; defaults to `crate`), used when
    /// extracting multiple members from a multi-object sysroot rlib.
    #[serde(default)]
    pub name: Option<String>,
    /// Demangled (`{:#}`) or raw names of the global functions or objects to extract.
    pub roots: Vec<String>,
}

impl SysrootObjectConfig {
    /// Object name used in the linked image and local-symbol disambiguation suffix.
    pub fn obj_name(&self) -> &str {
        self.name.as_deref().unwrap_or(&self.krate)
    }
}

/// Compiler driver for native C/C++ translation units (`[native_compiler].driver`).
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum NativeDriver {
    Llvm,
    Zig,
}

/// `[native_compiler]`: the C/C++ compiler driver used for `[[native_objects]]`, `c_sources`,
/// `cxx_sources`, and `build_script` / `build_command`. Supports standard LLVM (`clang` /
/// `clang++` / `ld.lld` / `llvm-ar`) and `zig` (`zig cc` / `zig c++`).
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeCompilerConfig {
    pub driver: Option<NativeDriver>,
    pub llvm_version: Option<String>,
    pub sysroot: Option<PathBuf>,
    /// Deprecated compat shim for downstream `translation.toml` files using `zig cc`.
    pub zig_version: Option<String>,
}

impl NativeCompilerConfig {
    /// Resolve the configured compiler driver and reject contradictory driver/version combinations.
    pub fn resolved_driver(&self) -> Result<NativeDriver> {
        if self.llvm_version.as_deref().is_some_and(|v| v.trim().is_empty()) {
            bail!("`[native_compiler]` `llvm_version` must not be empty");
        }
        if self.zig_version.as_deref().is_some_and(|v| v.trim().is_empty()) {
            bail!("`[native_compiler]` `zig_version` must not be empty");
        }
        if self.llvm_version.is_some() && self.zig_version.is_some() {
            bail!("`[native_compiler]` cannot specify both `llvm_version` and `zig_version`");
        }
        match self.driver {
            Some(NativeDriver::Llvm) => {
                if self.zig_version.is_some() {
                    bail!(
                        "`[native_compiler]` sets `driver = \"llvm\"` and cannot also specify `zig_version`"
                    );
                }
                Ok(NativeDriver::Llvm)
            }
            Some(NativeDriver::Zig) => {
                if self.llvm_version.is_some() {
                    bail!(
                        "`[native_compiler]` sets `driver = \"zig\"` and cannot also specify `llvm_version`"
                    );
                }
                Ok(NativeDriver::Zig)
            }
            None => {
                if self.zig_version.is_some() {
                    Ok(NativeDriver::Zig)
                } else {
                    Ok(NativeDriver::Llvm)
                }
            }
        }
    }
}

/// `[[native_objects]]`: compile one C or C++ translation unit (`source`, relative to the config
/// directory) to a relocatable AArch64 object (`NATIVE_CFLAGS`, plus `NATIVE_CXX_EXTRA_FLAGS` for
/// C++, include directories, defines, `c_flags`, and `cxx_flags`) and extract the entire `.o` file.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeObjectConfig {
    /// The object's name (a C identifier; distinct from every other object).
    pub name: String,
    pub source: PathBuf,
    #[serde(default)]
    pub include_dirs: Vec<PathBuf>,
    /// `NAME` or `NAME=VALUE`, passed as `-D`.
    #[serde(default)]
    pub defines: Vec<String>,
    /// Additional per-object compiler flags appended after `NATIVE_CFLAGS`.
    #[serde(default)]
    pub c_flags: Vec<String>,
    /// Additional per-object C++ compiler flags appended after `NATIVE_CXX_EXTRA_FLAGS` and `c_flags`.
    #[serde(default)]
    pub cxx_flags: Vec<String>,
    /// Explicitly mark this translation unit as C++ (`true`) or C (`false`); when omitted,
    /// inferred from the extension of `source`.
    #[serde(default)]
    pub is_cxx: Option<bool>,
}

impl NativeObjectConfig {
    /// Return `true` if this translation unit should be compiled as C++.
    pub fn is_cpp(&self) -> bool {
        if let Some(explicit) = self.is_cxx {
            return explicit;
        }
        self.source
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|ext| matches!(ext, "cc" | "cpp" | "cxx" | "C" | "c++" | "cp"))
    }
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum ExternKindSimple {
    Func,
    Object,
    Tls,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(untagged)]
pub enum ExternKindConfig {
    Simple(ExternKindSimple),
    DataMap {
        data: u64,
    },
    TlsMap {
        tls: u64,
    },
    FuncMap {
        func: u64,
    },
}

/// `[[externs]]`: explicit declaration of an external symbol's kind, size, and alignment.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct ExternConfig {
    pub name: String,
    pub kind: ExternKindConfig,
    pub size: Option<u64>,
    pub align: Option<u64>,
}

/// Fixed `zig cc` flags for `[[native_objects]]` / `c_sources`: freestanding-friendly, static
/// relocation model, no unwind tables / debug info / stack protector / auto-vectorization /
/// jump tables / common symbols, one section per function/datum.
pub const NATIVE_CFLAGS: &[&str] = &[
    "-target",
    "aarch64-linux-musl",
    "-mcpu=generic",
    "-O2",
    "-g0",
    "-fno-pic",
    "-fno-pie",
    "-fno-stack-protector",
    "-fno-asynchronous-unwind-tables",
    "-fno-unwind-tables",
    "-fno-vectorize",
    "-fno-slp-vectorize",
    "-fno-jump-tables",
    "-fno-common",
    "-ffunction-sections",
    "-fdata-sections",
    "-fno-ident",
];

/// Fixed C compiler flags for x86-64 `[[native_objects]]` / `c_sources`: freestanding-friendly,
/// static relocation model, no unwind tables / debug info / stack protector / auto-vectorization /
/// jump tables / common symbols, one section per function/datum.
pub const NATIVE_CFLAGS_X86_64: &[&str] = &[
    "-target",
    "x86_64-linux-musl",
    "-O2",
    "-g0",
    "-fno-pic",
    "-fno-pie",
    "-fno-stack-protector",
    "-fno-asynchronous-unwind-tables",
    "-fno-unwind-tables",
    "-fno-vectorize",
    "-fno-slp-vectorize",
    "-fno-jump-tables",
    "-fno-common",
    "-ffunction-sections",
    "-fdata-sections",
    "-fno-ident",
];

/// Base C compiler flags for `arch` (`NATIVE_CFLAGS` for AArch64, `NATIVE_CFLAGS_X86_64` for x86-64).
pub fn native_cflags_for_arch(arch: Arch) -> &'static [&'static str] {
    match arch {
        Arch::AArch64 => NATIVE_CFLAGS,
        Arch::X86_64 => NATIVE_CFLAGS_X86_64,
    }
}

/// Format `NATIVE_CFLAGS` (plus optional `extra` flags) as a single space-separated string.
pub fn native_cflags_string(extra: &[String]) -> String {
    native_cflags_for_arch_string(Arch::AArch64, extra)
}

/// Format architecture-specific C compiler flags (plus optional `extra` flags) as a single
/// space-separated string.
pub fn native_cflags_for_arch_string(arch: Arch, extra: &[String]) -> String {
    native_cflags_for_arch(arch)
        .iter()
        .copied()
        .chain(extra.iter().map(String::as_str))
        .join(" ")
}

/// Additional fixed C++ compiler flags appended after `NATIVE_CFLAGS` for C++ translation units:
/// C++17, no exceptions/RTTI, no thread-safe static guard locks or atexit static destructors,
/// and no C++17 aligned `operator new` overloads.
pub const NATIVE_CXX_EXTRA_FLAGS: &[&str] = &[
    "-std=c++17",
    "-fno-exceptions",
    "-fno-rtti",
    "-fno-threadsafe-statics",
    "-fno-c++-static-destructors",
    "-fno-aligned-allocation",
];

/// Full verification-friendly C++ compiler flags (`NATIVE_CFLAGS` followed by
/// `NATIVE_CXX_EXTRA_FLAGS`).
pub fn native_cxxflags() -> Vec<&'static str> {
    NATIVE_CFLAGS
        .iter()
        .copied()
        .chain(NATIVE_CXX_EXTRA_FLAGS.iter().copied())
        .collect()
}

/// Format `native_cxxflags()` (plus optional `extra` flags) as a single space-separated string.
pub fn native_cxxflags_string(extra: &[String]) -> String {
    native_cxxflags_for_arch_string(Arch::AArch64, extra)
}

/// Format architecture-specific C++ compiler flags (plus optional `extra` flags) as a single
/// space-separated string.
pub fn native_cxxflags_for_arch_string(arch: Arch, extra: &[String]) -> String {
    native_cflags_for_arch(arch)
        .iter()
        .copied()
        .chain(NATIVE_CXX_EXTRA_FLAGS.iter().copied())
        .chain(extra.iter().map(String::as_str))
        .join(" ")
}

/// Return `Some(tok)` if `flag` contains an optimization flag that overrides the verified
/// `-O2` optimization level (anything starting with `-O` or `--optimize` other than `-O2`,
/// `-O3`, `--optimize=2`, or `--optimize=3`).
pub fn disallowed_opt_flag(flag: &str) -> Option<&str> {
    flag.split_whitespace().find(|&tok| {
        (tok.starts_with("-O") && tok != "-O2" && tok != "-O3")
            || tok == "--optimize"
            || (tok.starts_with("--optimize=") && tok != "--optimize=2" && tok != "--optimize=3")
    })
}

/// Derive a valid C identifier from a file path's stem (stripping a trailing `.c`, `.cc`,
/// `.cpp`, or `.cxx` before `.o` if present, and replacing non-alphanumeric characters with `_`).
pub fn c_stem_ident(path: &Path) -> Result<String> {
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or_default();
    let stem = stem
        .strip_suffix(".cpp")
        .or_else(|| stem.strip_suffix(".cxx"))
        .or_else(|| stem.strip_suffix(".cc"))
        .or_else(|| stem.strip_suffix(".c"))
        .unwrap_or(stem);
    let mut s: String = stem
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if s.is_empty() || s.chars().all(|c| c == '_') {
        bail!("cannot derive a C identifier from `{}`", path.display());
    }
    if s.starts_with(|c: char| c.is_ascii_digit()) {
        s.insert(0, '_');
    }
    Ok(s)
}

/// A lemma file (`[[targets]]`): fetch lemmas for the functions matching `lemma_allowlist`.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TargetConfig {
    pub name: String,
    pub lean_file: PathBuf,
    pub sub_namespace: Option<String>,
    pub prog_name: String,
    pub title: String,
    #[serde(default)]
    pub hashed_inputs: Vec<String>,
    /// Regexes matched (anchored) against demangled names or their last `::` component.
    pub lemma_allowlist: Vec<String>,
    /// Split the per-instruction lemmas into this many shard modules (`<lean_file>Shard<i>.lean`,
    /// imported by `lean_file`), so Lake checks them in parallel. Lemma names do not change.
    #[serde(default)]
    pub lemma_shards: Option<usize>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UpstreamConfig {
    pub name: String,
    pub repo_url: String,
    pub tag: String,
    pub commit: Option<String>,
    pub vendor_symlink: Option<PathBuf>,
    pub probe_path: Option<PathBuf>,
    pub env_var: Option<String>,
    pub no_clone_env_var: Option<String>,
    pub home_subdir: Option<PathBuf>,
}

/// A resolved `translation.toml`.
#[derive(Clone, Debug)]
pub struct ExportConfig {
    pub config_rel: String,
    pub config_hash: String,
    pub crate_dir: PathBuf,
    /// Optional explicit target architecture (`None` = infer from object `e_machine`).
    pub arch: Option<Arch>,
    pub target: String,
    pub crates: Vec<String>,
    pub obj_name: String,
    /// Anchor path used by `trusted_extractor::extracted_obj_files` (`<ObjName>ExtractedObj.lean`).
    pub obj_file: PathBuf,
    /// Whether to place non-empty `.rodata`, writable `.data`/`.bss`/extern-data, and the GOT on
    /// separate 4 KiB pages (`DataLayout::PageSeparated`; default `false` = `DataLayout::Interleaved`).
    pub page_separate_data: bool,
    /// Opt in to skipping `.gcc_except_table*` LSDA sections during per-object atom extraction.
    pub allow_exceptions: bool,
    /// Deterministic layout perturbation shift in bytes (`0` for normal layout, else multiple of 4).
    pub perturb_layout_bytes: u64,
    pub namespace_prefix: String,
    pub title: String,
    pub license_header: Vec<String>,
    pub upstream: Option<UpstreamConfig>,
    pub hashed_inputs: Vec<String>,
    pub rustflags: Vec<String>,
    pub sysroot_objects: Vec<SysrootObjectConfig>,
    pub native_compiler: Option<NativeCompilerConfig>,
    pub native_objects: Vec<NativeObjectConfig>,
    pub c_sources: Vec<PathBuf>,
    pub cxx_sources: Vec<PathBuf>,
    pub c_objects: Vec<PathBuf>,
    pub c_archives: Vec<PathBuf>,
    pub c_flags: Vec<String>,
    pub cxx_flags: Vec<String>,
    pub build_script: Option<PathBuf>,
    pub build_command: Option<Vec<String>>,
    pub externs: Vec<ConfiguredExtern>,
    pub targets: Vec<ExportTarget>,
    pub go_binary: Option<GoBinaryConfig>,
    pub atoms: AtomsConfig,
}

/// A resolved lemma file.
#[derive(Clone, Debug)]
pub struct ExportTarget {
    pub name: String,
    pub lean_file: PathBuf,
    pub lean_module: String,
    pub sub_namespace: Option<String>,
    pub prog_name: String,
    pub title: String,
    pub hashed_inputs: Vec<String>,
    pub lemma_allowlist: Vec<String>,
    /// Number of shard modules for the per-instruction lemmas (1 = everything in `lean_file`).
    pub lemma_shards: usize,
    /// Explicit `lemma_shards` setting from the `.toml` config (`None` when omitted).
    pub explicit_lemma_shards: Option<usize>,
}

impl ExportConfig {
    /// `Obj` module metadata passed to `trusted_extractor`.
    pub fn obj_meta(&self) -> ObjModuleMeta {
        ObjModuleMeta {
            obj_name: self.obj_name.clone(),
            obj_file: self.obj_file.clone(),
            namespace_prefix: self.namespace_prefix.clone(),
            title: self.title.clone(),
            license_header: self.license_header.clone(),
        }
    }

    /// Names of all statically known single-file objects, in load order: the crates, the
    /// native objects, `c_sources`, `cxx_sources`, non-archive `c_objects`, and the sysroot
    /// objects.
    pub fn object_names(&self) -> Vec<String> {
        self.crates
            .iter()
            .cloned()
            .chain(self.native_objects.iter().map(|n| n.name.clone()))
            .chain(
                self.c_sources
                    .iter()
                    .filter_map(|p| c_stem_ident(p).ok()),
            )
            .chain(
                self.cxx_sources
                    .iter()
                    .filter_map(|p| c_stem_ident(p).ok()),
            )
            .chain(
                self.c_objects
                    .iter()
                    .filter(|p| p.extension().is_none_or(|e| e != "a"))
                    .filter_map(|p| c_stem_ident(p).ok()),
            )
            .chain(self.sysroot_objects.iter().map(|s| s.obj_name().to_string()))
            .collect()
    }

    /// `<obj_name>Image` identifier derived from `obj_name` (used by `spec-oracle`).
    pub fn image_def_name(&self) -> String {
        self.obj_meta().image_def_name()
    }
}

/// Lean module name of a file given relative to its library's source directory.
pub fn lean_module_of(rel: &Path) -> String {
    rel.with_extension("")
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .join(".")
}

#[derive(Deserialize)]
struct CargoManifestPackageOnly {
    package: CargoPackageName,
}

#[derive(Deserialize)]
struct CargoPackageName {
    name: String,
}

pub fn infer_target_crate_name(crate_dir: &Path) -> Result<String> {
    let manifest_path = crate_dir.join("Cargo.toml");
    let raw = fs::read_to_string(&manifest_path).with_context(|| {
        format!(
            "failed to read `{}` to infer crate name",
            manifest_path.display()
        )
    })?;
    let parsed: CargoManifestPackageOnly = toml::from_str(&raw).with_context(|| {
        format!(
            "failed to parse `[package].name` from `{}`",
            manifest_path.display()
        )
    })?;
    Ok(parsed.package.name.replace('-', "_"))
}

pub fn normalize_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                if !out.pop() {
                    out.push(comp);
                }
            }
            c => out.push(c),
        }
    }
    if out.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        out
    }
}

pub fn resolve_path_from(base: &Path, path: &Path) -> PathBuf {
    if path.is_relative() {
        normalize_path(&base.join(path))
    } else {
        normalize_path(path)
    }
}

pub fn resolve_target_lean_file(out_base: &Path, lean_file: &Path) -> PathBuf {
    if lean_file.is_relative()
        && out_base
            .file_name()
            .is_some_and(|n| n == "Generated" || n == "GeneratedLean" || lean_file.starts_with(n))
        && let Some(fname) = lean_file.file_name()
    {
        return normalize_path(&out_base.join(fname));
    }
    resolve_path_from(out_base, lean_file)
}

pub fn infer_namespace_prefix_from_out_dir(out_dir: Option<&Path>) -> Option<String> {
    let out = out_dir?;
    if out.file_name().is_some_and(|n| n == "Generated") {
        let parent_name = out.parent()?.file_name()?.to_str()?;
        if !parent_name.is_empty()
            && parent_name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            return Some(parent_name.to_string());
        }
    } else if out
        .file_name()
        .is_some_and(|n| n == "GeneratedLean" || n == ".GeneratedLean")
    {
        return Some("GeneratedLean".to_string());
    }
    None
}

pub fn resolve_cli_existing_or_repo_path(repo_root: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        return normalize_path(path);
    }
    if let Ok(cwd) = env::current_dir() {
        let from_cwd = normalize_path(&cwd.join(path));
        if from_cwd.exists() {
            return from_cwd;
        }
    }
    let from_repo = normalize_path(&repo_root.join(path));
    if from_repo.exists() {
        return from_repo;
    }
    if let Ok(cwd) = env::current_dir() {
        normalize_path(&cwd.join(path))
    } else {
        from_repo
    }
}

pub fn resolve_cli_output_path(repo_root: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        return normalize_path(path);
    }
    if let Ok(cwd) = env::current_dir() {
        normalize_path(&cwd.join(path))
    } else {
        normalize_path(&repo_root.join(path))
    }
}

pub fn resolve_crate_dir(
    config_path: &Path,
    repo_root: &Path,
    configured: Option<&Path>,
) -> PathBuf {
    let config_dir = config_path.parent().unwrap_or_else(|| Path::new("."));
    match configured {
        None => normalize_path(config_dir),
        Some(dir) if dir.is_absolute() => normalize_path(dir),
        Some(dir) => {
            let from_config = normalize_path(&config_dir.join(dir));
            if dir == Path::new(".") || from_config.join("Cargo.toml").exists() {
                from_config
            } else {
                let from_repo = normalize_path(&repo_root.join(dir));
                if from_repo.join("Cargo.toml").exists()
                    || (!from_config.exists() && from_repo.exists())
                {
                    from_repo
                } else {
                    from_config
                }
            }
        }
    }
}

pub fn merge_hashed_inputs(crate_inputs: &[String], target_inputs: &[String]) -> Vec<String> {
    let mut combined = Vec::new();
    let mut seen = BTreeSet::new();
    for item in crate_inputs.iter().chain(target_inputs.iter()) {
        if seen.insert(item.clone()) {
            combined.push(item.clone());
        }
    }
    combined
}

/// `path` relative to `base` (climbing with `..` if needed), so that provenance does not
/// depend on where the repository is checked out.
pub fn relative_display(path: &Path, base: &Path) -> String {
    let mut up = PathBuf::new();
    let mut anc = Some(base);
    while let Some(a) = anc {
        if let Ok(rest) = path.strip_prefix(a) {
            return up.join(rest).to_string_lossy().into_owned();
        }
        up.push("..");
        anc = a
            .parent()
            .filter(|p| !p.as_os_str().is_empty() && *p != Path::new("/"));
    }
    path.to_string_lossy().into_owned()
}

/// Default path of a generated module next to the first target's lemma file.
fn default_generated_file(first_lean_file: &Path, stem: &str) -> PathBuf {
    first_lean_file
        .parent()
        .unwrap_or_else(|| Path::new(""))
        .join(format!("{stem}.lean"))
}

pub fn load_config(
    config_path: &Path,
    repo_root: &Path,
    out_dir: Option<&Path>,
) -> Result<ExportConfig> {
    let raw = fs::read_to_string(config_path).with_context(|| {
        format!(
            "failed to read translation config `{}`",
            config_path.display()
        )
    })?;
    let cfg: TranslationConfig = toml::from_str(&raw).with_context(|| {
        format!(
            "failed to parse translation config `{}`",
            config_path.display()
        )
    })?;

    let config_rel = relative_display(config_path, repo_root);
    let config_hash = sha256_hex(raw.as_bytes());
    let crate_dir = resolve_crate_dir(config_path, repo_root, cfg.crate_dir.as_deref());
    let arch = match cfg.arch.as_deref() {
        Some(raw) => Some(Arch::parse(raw).ok_or_else(|| {
            anyhow::anyhow!(
                "`arch` {raw:?} in `{}` must be `\"aarch64\"` or `\"x86_64\"`",
                config_path.display()
            )
        })?),
        None => None,
    };
    let target = cfg.target.clone().unwrap_or_else(|| match arch {
        Some(Arch::X86_64) => DEFAULT_TARGET_X86_64.to_string(),
        None | Some(Arch::AArch64) => DEFAULT_TARGET.to_string(),
    });
    match arch {
        Some(Arch::X86_64) => {
            if !matches!(
                target.as_str(),
                "x86_64-unknown-linux-gnu" | "x86_64-unknown-linux-musl"
            ) {
                bail!(
                    "`target` {target:?} in `{}` must be `\"x86_64-unknown-linux-gnu\"` or `\"x86_64-unknown-linux-musl\"` when `arch = \"x86_64\"`",
                    config_path.display()
                );
            }
        }
        None | Some(Arch::AArch64) => {
            if !matches!(
                target.as_str(),
                "aarch64-unknown-linux-gnu" | "aarch64-unknown-linux-musl"
            ) {
                bail!(
                    "`target` {target:?} in `{}` must be `\"aarch64-unknown-linux-gnu\"` or `\"aarch64-unknown-linux-musl\"`",
                    config_path.display()
                );
            }
        }
    }
    if let Some(nc) = &cfg.native_compiler {
        nc.resolved_driver().with_context(|| {
            format!("invalid `[native_compiler]` in `{}`", config_path.display())
        })?;
    }
    let has_c_inputs = !cfg.native_objects.is_empty()
        || !cfg.c_sources.is_empty()
        || !cfg.cxx_sources.is_empty()
        || !cfg.c_objects.is_empty()
        || !cfg.c_archives.is_empty();
    let is_c_config = has_c_inputs
        || cfg.native_compiler.is_some()
        || cfg.build_script.is_some()
        || cfg.build_command.is_some()
        || !cfg.c_flags.is_empty()
        || !cfg.cxx_flags.is_empty();
    if !cfg.native_objects.is_empty() && cfg.native_compiler.is_none() {
        bail!(
            "`[native_compiler]` must be given exactly when there are `[[native_objects]]` (in `{}`)",
            config_path.display()
        );
    }
    if is_c_config && !has_c_inputs {
        bail!(
            "`[native_compiler]` / C/C++ configuration must specify at least one of `[[native_objects]]`, `c_sources`, `cxx_sources`, `c_objects`, or `c_archives` (in `{}`)",
            config_path.display()
        );
    }
    let is_go_config = cfg.go_binary.is_some();
    if is_go_config && (is_c_config || cfg.crates.is_some() || !cfg.rustflags.is_empty()) {
        bail!(
            "`[go_binary]` cannot be combined with Rust crates or C/C++ native inputs (in `{}`)",
            config_path.display()
        );
    }
    let crates: Vec<String> = if is_go_config {
        Vec::new()
    } else if is_c_config && cfg.crates.is_none() {
        if !cfg.rustflags.is_empty() || crate_dir.join("Cargo.toml").is_file() {
            bail!(
                "translation config `{}` cannot combine Rust crates (`Cargo.toml` / `rustflags`) with C/C++ `[[native_objects]]` / `c_sources` / `cxx_sources` / `c_objects` / `c_archives` unless `crates = [...]` is explicitly listed",
                config_path.display()
            );
        }
        Vec::new()
    } else {
        let cs: Vec<String> = match &cfg.crates {
            Some(cs) => cs.iter().map(|c| c.replace('-', "_")).collect(),
            None => vec![infer_target_crate_name(&crate_dir)?],
        };
        if cs.is_empty() {
            bail!(
                "translation config `{}` defines no crates",
                config_path.display()
            );
        }
        cs
    };
    if let Some(dup) = crates.iter().duplicates().next() {
        bail!("duplicate crate `{dup}` in `{}`", config_path.display());
    }
    if let Some(f) = cfg.rustflags.iter().find(|f| {
        f.is_empty()
            || f
                .chars()
                .any(|c| c.is_ascii_whitespace() || c.is_ascii_control())
    }) {
        bail!(
            "`rustflags` entry {f:?} in `{}` must be one non-empty argument without whitespace",
            config_path.display()
        );
    }
    for s in &cfg.sysroot_objects {
        if s.krate.is_empty()
            || !s
                .krate
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            bail!(
                "sysroot object crate `{}` in `{}` is not a crate name",
                s.krate,
                config_path.display()
            );
        }
        if let Some(name) = &s.name
            && (name.is_empty()
                || name.starts_with(|c: char| c.is_ascii_digit())
                || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'))
        {
            bail!(
                "sysroot object name `{name}` in `{}` is not a C identifier",
                config_path.display()
            );
        }
        if s.roots.is_empty() {
            bail!(
                "sysroot object `{}` in `{}` has no roots",
                s.obj_name(),
                config_path.display()
            );
        }
        if let Some(dup) = s.roots.iter().duplicates().next() {
            bail!(
                "duplicate root `{dup}` of sysroot object `{}`",
                s.obj_name()
            );
        }
    }
    for n in &cfg.native_objects {
        if n.name.is_empty()
            || n.name.starts_with(|c: char| c.is_ascii_digit())
            || !n
                .name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            bail!(
                "native object name `{}` in `{}` is not a C identifier",
                n.name,
                config_path.display()
            );
        }
        if n.source.as_os_str().is_empty()
            || n.source.is_absolute()
            || n.include_dirs
                .iter()
                .any(|d| d.as_os_str().is_empty() || d.is_absolute())
        {
            bail!(
                "native object `{}`: `source` and `include_dirs` must be non-empty and relative to the crate directory",
                n.name
            );
        }
        if let Some(d) = n.defines.iter().find(|d| {
            let (name, val) = match d.split_once('=') {
                Some((name, val)) => (name, Some(val)),
                None => (d.as_str(), None),
            };
            name.is_empty()
                || name.starts_with(|c: char| c.is_ascii_digit())
                || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                || val.is_some_and(|v| {
                    v.chars()
                        .any(|c| c.is_ascii_whitespace() || c.is_ascii_control())
                })
        }) {
            bail!("native object `{}`: bad define `{d}`", n.name);
        }
        if n.c_flags.iter().any(|f| f.trim().is_empty()) {
            bail!("native object `{}`: empty flag in `c_flags`", n.name);
        }
        if let Some(bad) = n.c_flags.iter().find_map(|f| disallowed_opt_flag(f)) {
            bail!(
                "native object `{}`: flag `{bad}` in `c_flags` overrides `-O2` optimization level (only `-O2` or `-O3` allowed)",
                n.name
            );
        }
        if n.cxx_flags.iter().any(|f| f.trim().is_empty()) {
            bail!("native object `{}`: empty flag in `cxx_flags`", n.name);
        }
        if let Some(bad) = n.cxx_flags.iter().find_map(|f| disallowed_opt_flag(f)) {
            bail!(
                "native object `{}`: flag `{bad}` in `cxx_flags` overrides `-O2` optimization level (only `-O2` or `-O3` allowed)",
                n.name
            );
        }
    }
    if cfg.c_flags.iter().any(|f| f.trim().is_empty()) {
        bail!("empty flag in `c_flags` in `{}`", config_path.display());
    }
    if let Some(bad) = cfg.c_flags.iter().find_map(|f| disallowed_opt_flag(f)) {
        bail!(
            "flag `{bad}` in `c_flags` in `{}` overrides `-O2` optimization level (only `-O2` or `-O3` allowed)",
            config_path.display()
        );
    }
    if cfg.cxx_flags.iter().any(|f| f.trim().is_empty()) {
        bail!("empty flag in `cxx_flags` in `{}`", config_path.display());
    }
    if let Some(bad) = cfg.cxx_flags.iter().find_map(|f| disallowed_opt_flag(f)) {
        bail!(
            "flag `{bad}` in `cxx_flags` in `{}` overrides `-O2` optimization level (only `-O2` or `-O3` allowed)",
            config_path.display()
        );
    }
    if cfg.build_script.is_some() && cfg.build_command.is_some() {
        bail!(
            "cannot specify both `build_script` and `build_command` in `{}`",
            config_path.display()
        );
    }
    if let Some(script) = &cfg.build_script
        && (script.as_os_str().is_empty() || script.is_absolute())
    {
        bail!(
            "`build_script` in `{}` must be non-empty and relative to the config directory",
            config_path.display()
        );
    }
    if let Some(cmd) = &cfg.build_command
        && (cmd.is_empty() || cmd.iter().any(|a| a.trim().is_empty()))
    {
        bail!(
            "`build_command` in `{}` must be a non-empty list of non-empty strings",
            config_path.display()
        );
    }
    let mut c_source_names = Vec::with_capacity(cfg.c_sources.len());
    for src in &cfg.c_sources {
        if src.as_os_str().is_empty() || src.is_absolute() {
            bail!(
                "`c_sources` entry `{}` in `{}` must be non-empty and relative to the config directory",
                src.display(),
                config_path.display()
            );
        }
        c_source_names.push(c_stem_ident(src)?);
    }
    let mut cxx_source_names = Vec::with_capacity(cfg.cxx_sources.len());
    for src in &cfg.cxx_sources {
        if src.as_os_str().is_empty() || src.is_absolute() {
            bail!(
                "`cxx_sources` entry `{}` in `{}` must be non-empty and relative to the config directory",
                src.display(),
                config_path.display()
            );
        }
        cxx_source_names.push(c_stem_ident(src)?);
    }
    let mut c_object_names = Vec::new();
    for obj in &cfg.c_objects {
        if obj.as_os_str().is_empty() || obj.is_absolute() {
            bail!(
                "`c_objects` entry `{}` in `{}` must be non-empty and relative to the config directory",
                obj.display(),
                config_path.display()
            );
        }
        if obj.extension().is_none_or(|e| e != "a") {
            c_object_names.push(c_stem_ident(obj)?);
        }
    }
    for arch in &cfg.c_archives {
        if arch.as_os_str().is_empty() || arch.is_absolute() {
            bail!(
                "`c_archives` entry `{}` in `{}` must be non-empty and relative to the config directory",
                arch.display(),
                config_path.display()
            );
        }
    }
    if let Some(dup) = crates
        .iter()
        .map(String::as_str)
        .chain(cfg.sysroot_objects.iter().map(|s| s.obj_name()))
        .chain(cfg.native_objects.iter().map(|n| n.name.as_str()))
        .chain(c_source_names.iter().map(String::as_str))
        .chain(cxx_source_names.iter().map(String::as_str))
        .chain(c_object_names.iter().map(String::as_str))
        .duplicates()
        .next()
    {
        bail!(
            "duplicate object name `{dup}` in `{}`",
            config_path.display()
        );
    }
    let mut configured_externs = Vec::with_capacity(cfg.externs.len());
    let mut seen_externs = BTreeSet::new();
    for ext in cfg.externs {
        if ext.name.trim().is_empty() {
            bail!("empty `name` in `[[externs]]` in `{}`", config_path.display());
        }
        if !seen_externs.insert(ext.name.clone()) {
            bail!(
                "duplicate `[[externs]]` entry `{}` in `{}`",
                ext.name,
                config_path.display()
            );
        }
        let (kind, size, default_align) = match ext.kind {
            ExternKindConfig::Simple(ExternKindSimple::Func)
            | ExternKindConfig::FuncMap { .. } => (ExternKind::Func, Some(0), 1),
            ExternKindConfig::Simple(ExternKindSimple::Object) => {
                (ExternKind::Object, ext.size, 8)
            }
            ExternKindConfig::Simple(ExternKindSimple::Tls) => (ExternKind::Tls, ext.size, 8),
            ExternKindConfig::DataMap { data } => {
                (ExternKind::Object, Some(ext.size.unwrap_or(data)), 8)
            }
            ExternKindConfig::TlsMap { tls } => {
                (ExternKind::Tls, Some(ext.size.unwrap_or(tls)), 8)
            }
        };
        if matches!(kind, ExternKind::Object | ExternKind::Tls) && size == Some(0) {
            bail!(
                "`[[externs]]` entry `{}` in `{}`: data/tls externs cannot have size 0",
                ext.name,
                config_path.display()
            );
        }
        let align = ext.align.unwrap_or(default_align);
        if !align.is_power_of_two() || align > 4096 {
            bail!(
                "`[[externs]]` entry `{}` in `{}` has unsupported alignment {align}",
                ext.name,
                config_path.display()
            );
        }
        configured_externs.push(ConfiguredExtern {
            name: ext.name,
            kind,
            size,
            align,
        });
    }
    if cfg.obj_name.is_empty()
        || !cfg
            .obj_name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic())
        || !cfg
            .obj_name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        bail!(
            "`obj_name` `{}` in `{}` is not a simple Lean identifier",
            cfg.obj_name,
            config_path.display()
        );
    }
    let default_out_base;
    let mut default_mod_prefix: Option<String> = None;
    let out_base = match out_dir {
        Some(d) => d,
        None => {
            let parts: Vec<&str> = config_rel.split('/').collect();
            if let [top @ ("CaseStudies" | "VerifiedLibraries"), lib, ..] = parts.as_slice()
                && !lib.starts_with('_')
            {
                default_out_base = repo_root.join(top).join(lib);
                default_mod_prefix = Some(format!("{top}.{lib}"));
                default_out_base.as_path()
            } else {
                repo_root
            }
        }
    };
    let resolve_mod = |rel: &Path| -> String {
        let m = lean_module_of(rel);
        if let Some(pfx) = &default_mod_prefix
            && !m.starts_with(&format!("{pfx}."))
        {
            format!("{pfx}.{m}")
        } else {
            m
        }
    };
    let namespace_prefix = cfg
        .namespace_prefix
        .clone()
        .or_else(|| infer_namespace_prefix_from_out_dir(out_dir))
        .unwrap_or_else(|| "Examples".to_string());

    let placed_tbl = cfg.placed.as_ref().and_then(toml::Value::as_table);
    let placed_str_vec = |key: &str| -> Vec<String> {
        placed_tbl
            .and_then(|t| t.get(key))
            .and_then(toml::Value::as_array)
            .map(|arr| {
                arr.iter()
                    .filter_map(|v| v.as_str().map(str::to_string))
                    .collect()
            })
            .unwrap_or_default()
    };
    let placed_only = cfg.placed_only
        || placed_tbl
            .and_then(|t| t.get("placed_only"))
            .and_then(toml::Value::as_bool)
            .unwrap_or(false);
    let stem = upper_camel(&cfg.obj_name);
    let anchor_lean_file = match cfg.targets.first() {
        Some(first) => first.lean_file.clone(),
        None if cfg.atoms.is_some() || placed_only || cfg.obj_file.is_some() || is_go_config => cfg
            .atoms
            .as_ref()
            .and_then(|a| a.atoms_file.clone().or_else(|| a.placement_file.clone()))
            .or_else(|| cfg.obj_file.clone())
            .unwrap_or_else(|| PathBuf::from(format!("Generated/{stem}Atoms.lean"))),
        None => {
            bail!(
                "translation config `{}` defines no targets",
                config_path.display()
            );
        }
    };
    let obj_rel = cfg
        .obj_file
        .clone()
        .unwrap_or_else(|| default_generated_file(&anchor_lean_file, &format!("{stem}Obj")));
    // Deprecated compat shims retained on `TranslationConfig` for downstream `translation.toml` files.
    let _ = (
        &cfg.code_file,
        cfg.layout_generic_relocs,
        cfg.slice_stubs_in_code,
        cfg.legacy_linked_image,
    );

    let config_dir = config_path.parent().unwrap_or_else(|| Path::new("."));
    let atoms_toml = cfg.atoms.clone().unwrap_or_default();
    let atoms_rel = atoms_toml
        .atoms_file
        .unwrap_or_else(|| default_generated_file(&anchor_lean_file, &format!("{stem}Atoms")));
    let placement_rel = atoms_toml
        .placement_file
        .unwrap_or_else(|| default_generated_file(&anchor_lean_file, &format!("{stem}Placement")));
    let atoms_elf = atoms_toml
        .elf
        .as_ref()
        .map(|e| normalize_path(&config_dir.join(e)))
        .or_else(|| {
            placed_tbl
                .and_then(|t| t.get("elf"))
                .and_then(toml::Value::as_str)
                .map(|e| normalize_path(&config_dir.join(e)))
        });
    let atoms_elf_sha = atoms_toml.elf_sha256.or_else(|| {
        placed_tbl
            .and_then(|t| t.get("elf_sha256"))
            .and_then(toml::Value::as_str)
            .map(str::to_string)
    });
    let atoms_exports = if !atoms_toml.exports.is_empty() {
        atoms_toml.exports
    } else {
        placed_str_vec("exports")
    };
    let atoms_boundary = if !atoms_toml.extern_boundary.is_empty() {
        atoms_toml.extern_boundary
    } else {
        placed_str_vec("extern_boundary")
    };
    let placed_emit_extracted_obj = placed_tbl
        .and_then(|t| t.get("emit_extracted_obj").or_else(|| t.get("extracted_obj")))
        .and_then(toml::Value::as_bool)
        .unwrap_or(false);
    let resolved_atoms_file = resolve_target_lean_file(out_base, &atoms_rel);
    let resolved_oracle_dir = atoms_toml
        .oracle_dir
        .as_ref()
        .map(|rel| resolve_target_lean_file(out_base, rel));
    let go_binary = cfg.go_binary.as_ref().map(|g| {
        let module_dir = if let Some(ref md) = g.module_dir {
            normalize_path(&config_dir.join(md))
        } else if config_dir.join("go.mod").is_file() {
            config_dir.to_path_buf()
        } else if config_dir.join("go/go.mod").is_file() {
            config_dir.join("go")
        } else {
            config_dir.to_path_buf()
        };
        GoBinaryConfig {
            package: g.package.clone(),
            module_dir,
            go_version: g.go_version.clone(),
            go_bin: g.go_bin.as_ref().map(|p| {
                if p.is_absolute() {
                    p.clone()
                } else {
                    normalize_path(&config_dir.join(p))
                }
            }),
            goos: g.goos.clone(),
            goarch: g.goarch.clone(),
            cgo_enabled: g.cgo_enabled,
            trimpath: g.trimpath,
            buildvcs: g.buildvcs,
            ldflags: Some(g.ldflags.clone().unwrap_or_else(|| "-s -w".to_string())),
            gcflags: g.gcflags.clone(),
            tags: g.tags.clone(),
            elf_out: g.elf_out.as_ref().map(|p| normalize_path(&config_dir.join(p))),
            sym_elf_out: g
                .sym_elf_out
                .as_ref()
                .map(|p| normalize_path(&config_dir.join(p))),
            sha256: g.sha256.clone(),
        }
    });
    let resolved_gopclntab_file = atoms_toml
        .gopclntab_file
        .as_ref()
        .map(|rel| resolve_target_lean_file(out_base, rel));
    let resolved_layout_file = atoms_toml
        .layout_file
        .as_ref()
        .map(|rel| resolve_target_lean_file(out_base, rel));
    let atoms = AtomsConfig {
        atoms_file: resolved_atoms_file,
        atoms_module: resolve_mod(&atoms_rel),
        elf: atoms_elf,
        elf_sha256: atoms_elf_sha,
        placement_file: resolve_target_lean_file(out_base, &placement_rel),
        placement_module: resolve_mod(&placement_rel),
        prefix: atoms_toml.prefix.unwrap_or_else(|| cfg.obj_name.clone()),
        exports: atoms_exports,
        extern_boundary: atoms_boundary,
        bind_strong_exports: atoms_toml.bind_strong_exports,
        cone_only: atoms_toml.cone_only,
        emit_extracted_obj: atoms_toml.emit_extracted_obj || placed_emit_extracted_obj,
        emit_oracle: atoms_toml.emit_oracle,
        oracle_dir: resolved_oracle_dir,
        inline_bytes_threshold: atoms_toml
            .inline_bytes_threshold
            .unwrap_or(crate::untrusted_atoms::emit::DEFAULT_INLINE_BYTES_THRESHOLD),
        shared_bundles: atoms_toml.shared_bundles,
        extract_prefixes: atoms_toml.extract_prefixes,
        extract_roots: atoms_toml.extract_roots,
        extract_data: atoms_toml.extract_data.unwrap_or(is_go_config),
        extra_data_prefixes: atoms_toml.extra_data_prefixes,
        gopclntab_file: resolved_gopclntab_file,
        gopclntab_func_regex: atoms_toml.gopclntab_func_regex,
        gopclntab_emit_raw: atoms_toml.gopclntab_emit_raw,
        gopclntab_emit_abi: atoms_toml.gopclntab_emit_abi.unwrap_or(true),
        layout_file: resolved_layout_file,
        layout_filter: atoms_toml.layout_filter,
        emit_inittask_witness: atoms_toml.emit_inittask_witness.unwrap_or(true),
        emit_data_split: atoms_toml.emit_data_split.unwrap_or(true),
    };

    let mut targets = Vec::new();
    let mut seen_names = BTreeSet::new();
    for tgt in cfg.targets {
        if !seen_names.insert(tgt.name.clone()) {
            bail!(
                "duplicate target name `{}` in `{}`",
                tgt.name,
                config_path.display()
            );
        }
        targets.push(ExportTarget {
            name: tgt.name,
            lean_file: resolve_target_lean_file(out_base, &tgt.lean_file),
            lean_module: resolve_mod(&tgt.lean_file),
            sub_namespace: tgt.sub_namespace,
            prog_name: tgt.prog_name,
            title: tgt.title,
            hashed_inputs: merge_hashed_inputs(&cfg.hashed_inputs, &tgt.hashed_inputs),
            lemma_allowlist: tgt.lemma_allowlist,
            lemma_shards: tgt.lemma_shards.unwrap_or(1).max(1),
            explicit_lemma_shards: tgt.lemma_shards.map(|n| n.max(1)),
        });
    }

    let hashed_inputs = targets.iter().fold(cfg.hashed_inputs.clone(), |acc, t| {
        merge_hashed_inputs(&acc, &t.hashed_inputs)
    });
    let env_perturb = env::var(PERTURB_LAYOUT_ENV)
        .ok()
        .filter(|s| !s.trim().is_empty())
        .or_else(|| env::var(LEGACY_PERTURB_LAYOUT_ENV).ok());
    let perturb_layout_bytes = resolve_perturb_layout_bytes(None, env_perturb.as_deref())?;
    Ok(ExportConfig {
        config_rel,
        config_hash,
        crate_dir,
        arch,
        target,
        crates,
        obj_file: resolve_target_lean_file(out_base, &obj_rel),
        page_separate_data: cfg.page_separate_data,
        allow_exceptions: cfg.allow_exceptions,
        perturb_layout_bytes,
        title: cfg.title.unwrap_or_else(|| {
            targets
                .first()
                .map(|t| t.title.clone())
                .unwrap_or_else(|| cfg.obj_name.clone())
        }),
        obj_name: cfg.obj_name,
        namespace_prefix,
        license_header: cfg.license_header,
        upstream: cfg.upstream,
        hashed_inputs,
        rustflags: cfg.rustflags,
        sysroot_objects: cfg.sysroot_objects,
        native_compiler: cfg.native_compiler,
        native_objects: cfg.native_objects,
        c_sources: cfg.c_sources,
        cxx_sources: cfg.cxx_sources,
        c_objects: cfg.c_objects,
        c_archives: cfg.c_archives,
        c_flags: cfg.c_flags,
        cxx_flags: cfg.cxx_flags,
        build_script: cfg.build_script,
        build_command: cfg.build_command,
        externs: configured_externs,
        targets,
        go_binary,
        atoms,
    })
}

pub fn load_configs(
    config_paths: &[PathBuf],
    repo_root: &Path,
    out_dir: Option<&Path>,
) -> Result<Vec<ExportConfig>> {
    let mut configs: Vec<ExportConfig> = Vec::new();
    let mut seen_names: BTreeMap<String, PathBuf> = BTreeMap::new();
    let mut seen_files: BTreeMap<PathBuf, PathBuf> = BTreeMap::new();
    let mut seen_objs: BTreeMap<String, PathBuf> = BTreeMap::new();
    for config_path in config_paths {
        let loaded = load_config(config_path, repo_root, out_dir)?;
        if let Some(prev) = seen_objs.insert(loaded.obj_name.clone(), config_path.clone()) {
            bail!(
                "duplicate `obj_name` `{}` across `{}` and `{}`",
                loaded.obj_name,
                prev.display(),
                config_path.display()
            );
        }
        for tgt in &loaded.targets {
            if let Some(prev) = seen_names.insert(tgt.name.clone(), config_path.clone()) {
                bail!(
                    "duplicate target name `{}` across `{}` and `{}`",
                    tgt.name,
                    prev.display(),
                    config_path.display()
                );
            }
        }
        let mut files = vec![loaded.atoms.atoms_file.clone()];
        if loaded.atoms.elf.is_some() || loaded.go_binary.is_some() {
            files.push(loaded.atoms.placement_file.clone());
        }
        if let Some(ref p) = loaded.atoms.gopclntab_file {
            files.push(p.clone());
        }
        if let Some(ref p) = loaded.atoms.layout_file {
            files.push(p.clone());
        }
        if let Some(ref go) = loaded.go_binary {
            if let Some(ref p) = go.elf_out {
                files.push(p.clone());
            }
            if let Some(ref p) = go.sym_elf_out {
                files.push(p.clone());
            }
        }
        if loaded.atoms.emit_extracted_obj {
            let (lean_path, bin_path) =
                crate::trusted_extractor::extracted_obj_files(&loaded.obj_meta());
            files.push(lean_path);
            files.push(bin_path);
        }
        files.extend(loaded.targets.iter().map(|t| t.lean_file.clone()));
        for file in files {
            if let Some(prev) = seen_files.insert(file.clone(), config_path.clone()) {
                bail!(
                    "output file `{}` is generated by both `{}` and `{}`",
                    file.display(),
                    prev.display(),
                    config_path.display()
                );
            }
        }
        configs.push(loaded);
    }
    Ok(configs)
}

/// Keep only the configurations with a target named in `only` (all if `only` is empty).
pub fn select_configs(configs: Vec<ExportConfig>, only: &[String]) -> Result<Vec<ExportConfig>> {
    if only.is_empty() {
        return Ok(configs);
    }
    let known: BTreeSet<&str> = configs
        .iter()
        .flat_map(|c| c.targets.iter().map(|t| t.name.as_str()))
        .collect();
    if let Some(missing) = only.iter().find(|n| !known.contains(n.as_str())) {
        bail!(
            "unknown target `{missing}` (known: {})",
            known.iter().join(", ")
        );
    }
    Ok(configs
        .into_iter()
        .filter(|c| c.targets.iter().any(|t| only.contains(&t.name)))
        .collect())
}

pub fn apply_overrides(
    configs: &mut [ExportConfig],
    output: Option<&Path>,
    namespace_prefix: Option<&str>,
    sub_namespace: Option<&str>,
) -> Result<()> {
    if let Some(out_file) = output {
        let n_targets: usize = configs.iter().map(|c| c.targets.len()).sum();
        if n_targets != 1 {
            bail!(
                "`--output` can only be used with a single target (selected {n_targets}); \
                 use `--out-dir <DIR>` for multiple targets"
            );
        }
        let cfg = &mut configs[0];
        let dir = out_file.parent().unwrap_or_else(|| Path::new(""));
        let stem = upper_camel(&cfg.obj_name);
        cfg.obj_file = dir.join(format!("{stem}Obj.lean"));
        cfg.atoms.atoms_file = dir.join(format!("{stem}Atoms.lean"));
        cfg.atoms.placement_file = dir.join(format!("{stem}Placement.lean"));
        if cfg.atoms.gopclntab_file.is_some() {
            cfg.atoms.gopclntab_file = Some(dir.join(format!("{stem}Pcln.lean")));
        }
        if cfg.atoms.layout_file.is_some() {
            cfg.atoms.layout_file = Some(dir.join(format!("{stem}Layout.lean")));
        }
        cfg.targets[0].lean_file = out_file.to_path_buf();
    }
    if let Some(prefix) = namespace_prefix {
        for cfg in configs.iter_mut() {
            cfg.namespace_prefix = prefix.to_string();
        }
    }
    if let Some(sub) = sub_namespace {
        let sub_opt = (!sub.trim().is_empty()).then(|| sub.trim().to_string());
        for tgt in configs.iter_mut().flat_map(|c| c.targets.iter_mut()) {
            tgt.sub_namespace = sub_opt.clone();
        }
    }
    Ok(())
}

pub fn apply_module_prefix_override(configs: &mut [ExportConfig], module_prefix: Option<&str>) {
    let Some(mp) = module_prefix.map(str::trim).filter(|s| !s.is_empty()) else {
        return;
    };
    let mp = mp.trim_end_matches('.');
    for cfg in configs.iter_mut() {
        let stem = upper_camel(&cfg.obj_name);
        cfg.atoms.atoms_module = format!("{mp}.{stem}Atoms");
        cfg.atoms.placement_module = format!("{mp}.{stem}Placement");
        for tgt in &mut cfg.targets {
            let leaf = tgt
                .lean_module
                .rsplit('.')
                .next()
                .unwrap_or(&tgt.lean_module);
            tgt.lean_module = format!("{mp}.{leaf}");
        }
    }
}

pub fn apply_arch_override(configs: &mut [ExportConfig], arch: Option<Arch>) -> Result<()> {
    let Some(a) = arch else {
        return Ok(());
    };
    for cfg in configs.iter_mut() {
        cfg.arch = Some(a);
        match a {
            Arch::X86_64 => {
                if cfg.target == "aarch64-unknown-linux-gnu" {
                    cfg.target = "x86_64-unknown-linux-gnu".to_string();
                } else if cfg.target == "aarch64-unknown-linux-musl" {
                    cfg.target = "x86_64-unknown-linux-musl".to_string();
                }
            }
            Arch::AArch64 => {
                if cfg.target == "x86_64-unknown-linux-gnu" {
                    cfg.target = "aarch64-unknown-linux-gnu".to_string();
                } else if cfg.target == "x86_64-unknown-linux-musl" {
                    cfg.target = "aarch64-unknown-linux-musl".to_string();
                }
            }
        }
    }
    Ok(())
}

pub fn apply_perturb_layout_override(
    configs: &mut [ExportConfig],
    perturb_layout: Option<u64>,
) -> Result<()> {
    let Some(bytes) = perturb_layout else {
        return Ok(());
    };
    validate_perturb_layout_bytes(bytes, "`--perturb-layout`")?;
    for cfg in configs.iter_mut() {
        cfg.perturb_layout_bytes = bytes;
    }
    Ok(())
}

pub fn default_config_paths(repo_root: &Path) -> Vec<PathBuf> {
    if let Ok(cwd) = env::current_dir() {
        let local = normalize_path(&cwd.join("translation.toml"));
        if local.is_file() {
            return vec![local];
        }
    }
    DEFAULT_CONFIG_REL_PATHS
        .iter()
        .map(|rel| normalize_path(&repo_root.join(rel)))
        .collect()
}

#[cfg(test)]
mod cli_alias_tests {
    use super::*;
    use clap::CommandFactory;

    #[test]
    fn cli_aliases_work_but_are_hidden_from_help() {
        let c1 = Cli::try_parse_from(["elf2lean", "--out-root", "out", "cflags"])
            .expect("--out-root and cflags aliases should parse");
        assert_eq!(c1.out_dir, Some(PathBuf::from("out")));
        assert!(matches!(c1.command, Some(CommandName::PrintCflags)));

        let c2 = Cli::try_parse_from(["elf2lean", "cxxflags"])
            .expect("cxxflags alias should parse");
        assert!(matches!(c2.command, Some(CommandName::PrintCxxflags)));

        assert!(
            Cli::try_parse_from(["elf2lean", "--print-cflags"]).is_err(),
            "removed --print-cflags flag should be rejected"
        );
        assert!(
            Cli::try_parse_from(["elf2lean", "--print-cxxflags"]).is_err(),
            "removed --print-cxxflags flag should be rejected"
        );

        let help = Cli::command().render_long_help().to_string();
        assert!(help.contains("--out-dir"));
        assert!(help.contains("print-cflags"));
        assert!(help.contains("print-cxxflags"));
        for hidden in ["[aliases:", "out-root"] {
            assert!(
                !help.contains(hidden),
                "elf2lean --help should hide `{hidden}`:\n{help}"
            );
        }
    }

    #[test]
    fn downstream_compat_toml_keys_parse_and_removed_keys_fail() {
        let compat: TranslationConfig = toml::from_str(
            r#"
obj_name = "compatLib"
obj_file = "Generated/CompatLibObj.lean"
code_file = "Generated/CompatLibCode.lean"
layout_generic_relocs = true
slice_stubs_in_code = true
page_separate_data = true
legacy_linked_image = false
placed_only = true

[native_compiler]
zig_version = "0.17.1"

[placed]
placed_only = true
multi = true
exports = ["foo"]
elf = "foo.elf"
elf_sha256 = "00"
linked = true
"#,
        )
        .expect("downstream compat translation.toml keys should deserialize");
        assert!(compat.page_separate_data);
        assert!(compat.placed.is_some());

        for removed in [
            "obj_name = \"x\"\nregistry_facts = true\n",
            "obj_name = \"x\"\nemit_symbol_unique_lemmas = true\n",
        ] {
            assert!(
                toml::from_str::<TranslationConfig>(removed).is_err(),
                "removed key should be rejected: {removed}"
            );
        }
    }
}
