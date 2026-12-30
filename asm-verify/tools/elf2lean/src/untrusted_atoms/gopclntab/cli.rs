// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `gopclntab` Subcommand (`untrusted_atoms::gopclntab::cli`) — `[OUTSIDE TCB]`.
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (reads an ELF64 binary and optional `-verifyhints` JSON
//!   directory and writes JSON, Lean 4, or summary output).
//! - **`elf2lean gopclntab <ELF>`**: parses Go `.gopclntab` and stack-map metadata and emits
//!   deterministic JSON or a Lean 4 `module` importing `ProofLib.Arm64.Go.StackMapTV`.
//!
//! # When to Read This File
//! - Read this file when changing CLI flags, hint-directory loading, or output routing for
//!   `elf2lean gopclntab`.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use anyhow::{Context, Result, bail};
use clap::{Parser, ValueEnum};
use regex::Regex;
use walkdir::WalkDir;

use super::abi::{GoFuncAbiMeta, analyze_go_abi_metadata};
use super::emit::{EmitLeanOptions, emit_lean_module_with_abi, render_summary};
use super::{
    HintMap, ParseOptions, parse_gopclntab, parse_verify_hints_json, resolve_report_hints,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
enum OutputFormat {
    Json,
    Lean,
}

#[derive(Parser, Debug)]
#[command(
    name = "elf2lean gopclntab",
    about = "Parse Go .gopclntab and stack-map metadata from an ELF64 binary",
    after_help = "Examples:\n  elf2lean gopclntab app.elf --summary\n  elf2lean gopclntab app.elf --format json --func '^main\\.'\n  elf2lean gopclntab app.elf --format lean --emit-raw --namespace MyApp.GoMeta --out GoMeta.lean"
)]
struct GopclntabArgs {
    /// Linked 64-bit little-endian Go ELF binary (stripped or unstripped).
    elf: PathBuf,
    /// Output format (defaults to `json` unless only `--summary` is requested).
    #[arg(long, value_enum)]
    format: Option<OutputFormat>,
    /// Regex restricting emitted functions by Go symbol name.
    #[arg(long = "func")]
    func_regex: Option<String>,
    /// Write formatted output to this path instead of stdout.
    #[arg(long)]
    out: Option<PathBuf>,
    /// Lean namespace used with `--format lean`.
    #[arg(long, default_value = "GoPcln")]
    namespace: String,
    /// Include exact consumed raw `pctab`, `stackmap`, and `stackObjects` byte slices.
    #[arg(long)]
    emit_raw: bool,
    /// Directory containing compiler `-verifyhints` JSON files.
    #[arg(long)]
    hints_dir: Option<PathBuf>,
    /// Emit Go `ABIInternal` / `ABI0`, `morestack`, and `gcWriteBarrier` metadata per function.
    #[arg(long)]
    emit_abi: bool,
    /// Optional companion unstripped Go ELF supplying DWARF parameter signatures for `--emit-abi`.
    #[arg(long = "sym-elf")]
    sym_elf: Option<PathBuf>,
    /// Print aggregate counts and warnings.
    #[arg(long)]
    summary: bool,
}

/// Recursively load all `.json` `-verifyhints` files under `dir` in deterministic path order.
///
/// Retains multiple candidates per function name (e.g. `ABI0` wrapper vs. `ABIInternal` body),
/// deduplicating entries that are equal modulo `pkg` (such as `DUPOK` symbols emitted across
/// packages).
pub fn load_hints_dir(dir: &Path) -> Result<HintMap> {
    if !dir.is_dir() {
        bail!(
            "hints directory `{}` does not exist or is not a directory",
            dir.display()
        );
    }
    let mut paths = Vec::new();
    for entry in WalkDir::new(dir) {
        let entry = entry.with_context(|| format!("failed to walk `{}`", dir.display()))?;
        if entry.file_type().is_file() && entry.path().extension().is_some_and(|e| e == "json") {
            paths.push(entry.into_path());
        }
    }
    paths.sort();

    let mut hints: HintMap = BTreeMap::new();
    for path in paths {
        let text = fs::read_to_string(&path)
            .with_context(|| format!("failed to read hint file `{}`", path.display()))?;
        let parsed = parse_verify_hints_json(&text)
            .with_context(|| format!("failed to parse hint file `{}`", path.display()))?;
        for h in parsed {
            let bucket = hints.entry(h.func.clone()).or_default();
            if !bucket.iter().any(|prev| prev.eq_ignoring_pkg(&h)) {
                bucket.push(h);
            }
        }
    }
    Ok(hints)
}

fn run_inner(args: &GopclntabArgs) -> Result<()> {
    let elf_bytes =
        fs::read(&args.elf).with_context(|| format!("failed to read `{}`", args.elf.display()))?;
    let regex = args
        .func_regex
        .as_deref()
        .map(|pat| Regex::new(pat).with_context(|| format!("invalid `--func` regex `{pat}`")))
        .transpose()?;
    let mut report = parse_gopclntab(
        &elf_bytes,
        &ParseOptions {
            func_filter: regex.as_ref(),
            emit_raw: args.emit_raw,
        },
    )?;
    let hints = match &args.hints_dir {
        Some(dir) => load_hints_dir(dir)?,
        None => BTreeMap::new(),
    };
    let mut hint_warnings = Vec::new();
    let resolved_hints = if hints.is_empty() {
        Vec::new()
    } else {
        resolve_report_hints(&report, &hints, &mut hint_warnings)?
    };
    if !args.summary {
        for w in &hint_warnings {
            eprintln!("warning: {w}");
        }
    }
    report.warnings.extend(hint_warnings);

    let abi_entries: Option<Vec<GoFuncAbiMeta>> = if args.emit_abi {
        let sym_bytes = match &args.sym_elf {
            Some(p) => Some(
                fs::read(p)
                    .with_context(|| format!("failed to read `--sym-elf` `{}`", p.display()))?,
            ),
            None => None,
        };
        Some(analyze_go_abi_metadata(
            &report,
            &elf_bytes,
            sym_bytes.as_deref(),
        ))
    } else {
        None
    };

    let emit_format = match args.format {
        Some(fmt) => Some(fmt),
        None if args.summary && args.out.is_none() => None,
        None => Some(OutputFormat::Json),
    };

    if let Some(fmt) = emit_format {
        let rendered = match fmt {
            OutputFormat::Json => {
                let mut s = if let Some(ref abi) = abi_entries {
                    let combined = serde_json::json!({
                        "report": &report,
                        "abi": abi,
                    });
                    serde_json::to_string_pretty(&combined)?
                } else {
                    serde_json::to_string_pretty(&report)?
                };
                s.push('\n');
                s
            }
            OutputFormat::Lean => {
                let source_label = args
                    .elf
                    .file_name()
                    .map(|n| n.to_string_lossy().into_owned());
                emit_lean_module_with_abi(
                    &report,
                    &resolved_hints,
                    abi_entries.as_deref(),
                    &EmitLeanOptions {
                        namespace: args.namespace.clone(),
                        emit_raw: args.emit_raw,
                        source_label,
                    },
                )
            }
        };
        if let Some(out_path) = &args.out {
            if let Some(parent) = out_path.parent()
                && !parent.as_os_str().is_empty()
            {
                fs::create_dir_all(parent)
                    .with_context(|| format!("failed to create `{}`", parent.display()))?;
            }
            fs::write(out_path, rendered)
                .with_context(|| format!("failed to write `{}`", out_path.display()))?;
        } else {
            print!("{rendered}");
        }
    }

    if args.summary {
        let summary = render_summary(&report);
        if emit_format.is_some() && args.out.is_none() {
            eprint!("{summary}");
        } else {
            print!("{summary}");
        }
    }
    Ok(())
}

/// Entry point for `elf2lean gopclntab ...`.
pub fn run_gopclntab_cli(args: &[String]) -> ExitCode {
    let parsed = match GopclntabArgs::try_parse_from(
        std::iter::once("gopclntab".to_string()).chain(args.iter().cloned()),
    ) {
        Ok(a) => a,
        Err(e) => {
            let _ = e.print();
            return if e.use_stderr() {
                ExitCode::FAILURE
            } else {
                ExitCode::SUCCESS
            };
        }
    };
    match run_inner(&parsed) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e:#}");
            ExitCode::FAILURE
        }
    }
}
