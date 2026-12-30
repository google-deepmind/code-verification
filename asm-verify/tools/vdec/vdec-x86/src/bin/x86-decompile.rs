// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! `[OUTSIDE TCB]` CLI entry point (`x86-decompile`) for x86-64 ProofLib V4 liftability census
//! and placement-generic `ProofLib.X86.Lowering.Cert` Lean 4 certificate emission (single-shot
//! `--emit-certs` or declarative TOML batch `--config <decompile_x86.toml>`).

use anyhow::{Context, Result, bail};
use clap::{Parser, ValueEnum};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};
use vdec_core::leak::LeakModel;
use vdec_x86::census::{X86CensusOptions, format_x86_v4_census_text, run_x86_v4_census};
use vdec_x86::emit_cert::{
    X86AtomInput, X86CertCc, X86CertEmitConfig, X86CertLeakMode, build_x86_atom_cert,
    emit_x86_atom_certs_lean, emit_x86_atom_certs_lean_sharded, extract_x86_elf_atoms,
    filter_x86_atoms, parse_x86_atoms_lean, sanitize_lean_ident,
};

#[derive(Debug, Clone, Copy, ValueEnum)]
enum CliLeakModel {
    Erased,
    Traced,
    Both,
}

impl From<CliLeakModel> for X86CertLeakMode {
    fn from(value: CliLeakModel) -> Self {
        match value {
            CliLeakModel::Erased => X86CertLeakMode::Erased,
            CliLeakModel::Traced => X86CertLeakMode::Traced,
            CliLeakModel::Both => X86CertLeakMode::Both,
        }
    }
}

fn parse_leak_mode(s: &str) -> Result<X86CertLeakMode> {
    match s.trim() {
        "erased" => Ok(X86CertLeakMode::Erased),
        "traced" => Ok(X86CertLeakMode::Traced),
        "both" => Ok(X86CertLeakMode::Both),
        other => bail!("invalid `leak_model = \"{other}\"` (expected `erased`, `traced`, or `both`)"),
    }
}

/// x86-64 (AMD64) ProofLib V4 decompiler, cert emitter, and liftability census CLI.
#[derive(Debug, Parser)]
#[command(name = "x86-decompile", version, about)]
struct Cli {
    /// Declarative TOML config (`decompile_x86.toml`) with one or more `[[target]]` stanzas
    /// for out-of-source certificate emission into `Generated/`.
    #[arg(long = "config", value_name = "CONFIG_TOML")]
    config: Option<PathBuf>,

    /// Write sorted unique generated output paths (one per line, relative to `--base-dir` or
    /// the config base directory) when running with `--config`.
    #[arg(long = "manifest-out", value_name = "MANIFEST")]
    manifest_out: Option<PathBuf>,

    /// Base directory for relative paths written into `--manifest-out` (defaults to TOML
    /// top-level `base_dir` if set, or the TOML file's directory).
    #[arg(long = "base-dir", value_name = "DIR")]
    base_dir: Option<PathBuf>,

    /// Suppress non-error progress output in `--config` mode.
    #[arg(short = 'q', long = "quiet", default_value_t = false)]
    quiet: bool,

    /// Run a V4 liftability census over an `EM_X86_64` ELF binary or `.o` object file.
    #[arg(long = "v4-census", value_name = "ELF_OR_OBJ")]
    v4_census: Option<PathBuf>,

    /// Emit placement-generic Lean 4 lowering certificates targeting `ProofLib.X86.Lowering.Cert`.
    #[arg(long = "emit-certs")]
    emit_certs: bool,

    /// Input `EM_X86_64` ELF executable or `.o` relocatable object (for `--emit-certs`).
    #[arg(long = "elf", value_name = "ELF_OR_OBJ")]
    elf: Option<PathBuf>,

    /// Input extracted `X86.ObjLink` `*Atoms.lean` file (for `--emit-certs`).
    #[arg(long = "atoms-lean", value_name = "ATOMS_LEAN")]
    atoms_lean: Option<PathBuf>,

    /// Optional explicit companion `*Atoms.bin` file for `include_bytes%` slices.
    #[arg(long = "atoms-bin", value_name = "ATOMS_BIN")]
    atoms_bin: Option<PathBuf>,

    /// Lean module path importing the `*Atoms.lean` declarations (e.g. `CaseStudies.Widget.Generated.WidgetMainX86Atoms`).
    #[arg(long = "atoms-module", value_name = "LEAN_MOD")]
    atoms_module: Option<String>,

    /// Optional Lean namespace prefix inside `--atoms-lean` (auto-detected if omitted).
    #[arg(long = "atoms-ns", value_name = "NS")]
    atoms_ns: Option<String>,

    /// Output `.lean` file path (writes to stdout if omitted).
    #[arg(long = "out", value_name = "OUT_LEAN")]
    out: Option<PathBuf>,

    /// Output Lean module / namespace name (defaults to `--out` stem or `Generated.X86Certs`).
    #[arg(long = "module", value_name = "OUT_MOD")]
    module: Option<String>,

    /// Function symbol(s) or atom identifier(s) to emit (repeatable; emits all if omitted).
    #[arg(long = "fn", value_name = "SYM")]
    fns: Vec<String>,

    /// Number of block shards for `checkX86AtomCertShard` (`<= 1` emits monolithic `checkX86AtomCert`).
    #[arg(long = "shards", value_name = "N", default_value_t = 1)]
    shards: usize,

    /// Emit multi-file shard directory (`<Stem>/Defs.lean`, `<Stem>/S0..S<k-1>.lean`, `<Stem>.lean`)
    /// when `--shards > 1` (requires `--out`).
    #[arg(long = "shard-dir", default_value_t = false)]
    shard_dir: bool,

    /// Place `--shard-dir` modules in the non-prefix sibling directory `<Stem>Shards/` so
    /// single-module `leanchecker <TopModule>` does not prefix-match and concurrently replay shards.
    #[arg(long = "shard-dir-sibling", default_value_t = false)]
    shard_dir_sibling: bool,

    /// Entry calling convention in `x86CallConvTable` (`sysv6`, `sysv2`, `sysv-sret`, `sysv-vec1`, ...).
    #[arg(long = "cc", value_name = "CC", default_value = "sysv6")]
    cc: String,

    /// Optional explicit `stackNeed` override in bytes.
    #[arg(long = "stack-need", value_name = "BYTES")]
    stack_need: Option<usize>,

    /// Per-callee calling-convention override `<sym>=<cc>` (repeatable).
    #[arg(long = "callee-cc", value_name = "SYM=CC")]
    callee_ccs: Vec<String>,

    /// Emit machine-readable JSON output (for `--v4-census`).
    #[arg(long)]
    json: bool,

    /// Only include functions whose symbol name contains `<SUBSTR>` (for `--v4-census`).
    #[arg(long, value_name = "SUBSTR")]
    filter: Option<String>,

    /// Leakage model (`erased`, `traced`, or `both`; `both` is for `--emit-certs`).
    #[arg(long = "leak-model", value_enum, default_value_t = CliLeakModel::Erased)]
    leak_model: CliLeakModel,

    /// Maximum number of top unlifted/blocker opcode families to display (for `--v4-census`).
    #[arg(long, default_value_t = 20)]
    top: usize,
}

fn main() -> Result<()> {
    let cli = Cli::parse();

    if let Some(cfg_path) = cli.config.clone() {
        if cli.emit_certs || cli.v4_census.is_some() {
            bail!("`--config` cannot be combined with `--emit-certs` or `--v4-census`");
        }
        return run_config(&cli, &cfg_path);
    }

    if cli.manifest_out.is_some() || cli.base_dir.is_some() {
        bail!("`--manifest-out` and `--base-dir` can only be used with `--config`");
    }

    if cli.emit_certs {
        return run_emit_certs(cli);
    }

    let Some(elf_path) = cli.v4_census else {
        bail!("missing mode: pass `--config <toml>`, `--emit-certs`, or `--v4-census <elf-or-obj>`");
    };
    let leak_model = match cli.leak_model {
        CliLeakModel::Erased => LeakModel::Erased,
        CliLeakModel::Traced => LeakModel::Traced,
        CliLeakModel::Both => {
            bail!("`--leak-model both` is only supported with `--emit-certs` (use `erased` or `traced` for `--v4-census`)")
        }
    };
    let opts = X86CensusOptions {
        filter: cli.filter,
        leak_model,
        top_blockers: cli.top,
    };
    let report = run_x86_v4_census(&elf_path, &opts)?;
    if cli.json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        print!("{}", format_x86_v4_census_text(&report, opts.top_blockers));
    }
    Ok(())
}

fn run_emit_certs(cli: Cli) -> Result<()> {
    let atoms = match (&cli.atoms_lean, &cli.elf) {
        (Some(atoms_path), _) => parse_x86_atoms_lean(
            atoms_path,
            cli.atoms_bin.as_deref(),
            cli.atoms_ns.as_deref(),
        )?,
        (None, Some(elf_path)) => extract_x86_elf_atoms(elf_path)?,
        (None, None) => {
            bail!("`--emit-certs` requires either `--atoms-lean <*Atoms.lean>` or `--elf <elf-or-obj>`")
        }
    };

    let selected = filter_x86_atoms(atoms, &cli.fns)?;
    if selected.is_empty() {
        bail!("no functions matched the input / `--fn` filter");
    }

    let entry_cc = X86CertCc::parse(&cli.cc)?;
    let mut callee_cc_overrides = BTreeMap::new();
    for spec in &cli.callee_ccs {
        let Some((sym, cc_str)) = spec.split_once('=') else {
            bail!("invalid `--callee-cc` value `{spec}` (expected `<sym>=<cc>`)");
        };
        callee_cc_overrides.insert(sym.to_string(), X86CertCc::parse(cc_str)?);
    }

    let module_name = cli.module.unwrap_or_else(|| {
        cli.out
            .as_ref()
            .and_then(|p| p.file_stem())
            .map(|s| sanitize_lean_ident(&s.to_string_lossy()))
            .unwrap_or_else(|| "Generated.X86Certs".to_string())
    });

    if cli.shard_dir && cli.out.is_none() {
        bail!("`--shard-dir` requires `--out <OUT_LEAN>`");
    }

    let cfg = X86CertEmitConfig {
        module_name,
        atoms_module: cli.atoms_module,
        atoms_ns: cli.atoms_ns,
        leak_mode: cli.leak_model.into(),
        shards: cli.shards,
        shard_dir: cli.shard_dir,
        shard_dir_sibling: cli.shard_dir_sibling,
        entry_cc,
        stack_need_override: cli.stack_need,
        callee_cc_overrides,
    };

    let mut built = Vec::with_capacity(selected.len());
    for atom in &selected {
        built.push(build_x86_atom_cert(atom, &cfg)?);
    }

    if let Some(out_path) = cli.out {
        if cfg.shard_dir && cfg.shards > 1 && built.iter().any(|c| c.blocks.len() > 1) {
            let _ = write_sharded_cert_bundle(&out_path, &built, &cfg)?;
        } else {
            let lean_src = emit_x86_atom_certs_lean(&built, &cfg);
            write_if_changed(&out_path, &lean_src)?;
            cleanup_stale_shard_dir(&shard_dir_path(&out_path, false), None)?;
            cleanup_stale_shard_dir(&shard_dir_path(&out_path, true), None)?;
        }
    } else {
        let lean_src = emit_x86_atom_certs_lean(&built, &cfg);
        print!("{lean_src}");
    }
    Ok(())
}

// ============================================================================
// Declarative TOML `--config` Driver (`decompile_x86.toml`)
// ============================================================================

#[derive(Debug, Default)]
struct X86DecompileConfigFile {
    base_dir: Option<PathBuf>,
    atoms: Option<PathBuf>,
    atoms_bin: Option<PathBuf>,
    elf: Option<PathBuf>,
    atoms_module: Option<String>,
    atoms_ns: Option<String>,
    leak_model: Option<String>,
    shards: Option<usize>,
    shard_dir: Option<bool>,
    shard_dir_sibling: Option<bool>,
    cc: Option<String>,
    stack_need: Option<usize>,
    callee_cc: BTreeMap<String, String>,
    targets: Vec<X86TargetSpec>,
}

#[derive(Debug, Default)]
struct X86TargetSpec {
    atoms: Option<PathBuf>,
    atoms_bin: Option<PathBuf>,
    elf: Option<PathBuf>,
    atoms_module: Option<String>,
    atoms_ns: Option<String>,
    module: Option<String>,
    out: Option<PathBuf>,
    fns: Vec<String>,
    leak_model: Option<String>,
    shards: Option<usize>,
    shard_dir: Option<bool>,
    shard_dir_sibling: Option<bool>,
    cc: Option<String>,
    stack_need: Option<usize>,
    callee_cc: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum AtomCacheKey {
    AtomsLean {
        atoms: PathBuf,
        atoms_bin: Option<PathBuf>,
        atoms_ns: Option<String>,
    },
    Elf(PathBuf),
}

fn run_config(cli: &Cli, cfg_path: &Path) -> Result<()> {
    let raw = fs::read_to_string(cfg_path)
        .with_context(|| format!("failed to read x86 decompile config `{}`", cfg_path.display()))?;
    let cfg = parse_x86_decompile_toml(&raw)
        .with_context(|| format!("failed to parse TOML config `{}`", cfg_path.display()))?;

    if cfg.targets.is_empty() {
        bail!(
            "x86 decompile config `{}` defines zero `[[target]]` stanzas",
            cfg_path.display()
        );
    }

    let cfg_dir = cfg_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let resolve_base = match &cfg.base_dir {
        Some(rel) => resolve_rel(cfg_dir, rel),
        None => normalize_path(cfg_dir),
    };
    let manifest_base = match cli.base_dir.as_deref() {
        Some(dir) => normalize_path(dir),
        None => resolve_base.clone(),
    };

    let mut atom_cache: BTreeMap<AtomCacheKey, Vec<X86AtomInput>> = BTreeMap::new();
    let mut emitted_outputs: Vec<PathBuf> = Vec::with_capacity(cfg.targets.len());
    let mut seen_outputs: BTreeSet<PathBuf> = BTreeSet::new();
    let mut written_count = 0usize;

    for (idx, target) in cfg.targets.iter().enumerate() {
        let target_label = target
            .module
            .as_deref()
            .or_else(|| target.out.as_ref().and_then(|p| p.to_str()))
            .unwrap_or("<unnamed>");

        if target.atoms.is_some() && target.elf.is_some() {
            bail!(
                "`[[target]]` #{idx} (`{target_label}`) specifies both `atoms` and `elf` (choose one)"
            );
        }

        let out_rel = target.out.as_ref().ok_or_else(|| {
            anyhow::anyhow!("`[[target]]` #{idx} (`{target_label}`) is missing required field `out`")
        })?;
        let out_path = resolve_rel(&resolve_base, out_rel);
        if !seen_outputs.insert(out_path.clone()) {
            bail!(
                "duplicate output path `{}` across `[[target]]` entries in `{}`",
                out_path.display(),
                cfg_path.display()
            );
        }

        let atoms_ns = target.atoms_ns.clone().or_else(|| cfg.atoms_ns.clone());
        let atoms_module = target
            .atoms_module
            .clone()
            .or_else(|| cfg.atoms_module.clone());

        let selected_source = if let Some(atoms_rel) = target.atoms.as_ref() {
            Ok((Some(atoms_rel), None))
        } else if let Some(elf_rel) = target.elf.as_ref() {
            Ok((None, Some(elf_rel)))
        } else if let Some(atoms_rel) = cfg.atoms.as_ref() {
            Ok((Some(atoms_rel), None))
        } else if let Some(elf_rel) = cfg.elf.as_ref() {
            Ok((None, Some(elf_rel)))
        } else {
            Err(())
        };

        let loaded_atoms = match selected_source {
            Ok((Some(atoms_rel), None)) => {
                let atoms_path = resolve_rel(&resolve_base, atoms_rel);
                let atoms_bin = target
                    .atoms_bin
                    .as_ref()
                    .or(cfg.atoms_bin.as_ref())
                    .map(|p| resolve_rel(&resolve_base, p));
                let key = AtomCacheKey::AtomsLean {
                    atoms: atoms_path.clone(),
                    atoms_bin: atoms_bin.clone(),
                    atoms_ns: atoms_ns.clone(),
                };
                if let Some(cached) = atom_cache.get(&key) {
                    cached.clone()
                } else {
                    let parsed = parse_x86_atoms_lean(
                        &atoms_path,
                        atoms_bin.as_deref(),
                        atoms_ns.as_deref(),
                    )
                    .with_context(|| {
                        format!(
                            "`[[target]]` #{idx} (`{target_label}`): failed to parse atoms `{}`",
                            atoms_path.display()
                        )
                    })?;
                    atom_cache.insert(key, parsed.clone());
                    parsed
                }
            }
            Ok((None, Some(elf_rel))) => {
                let elf_path = resolve_rel(&resolve_base, elf_rel);
                let key = AtomCacheKey::Elf(elf_path.clone());
                if let Some(cached) = atom_cache.get(&key) {
                    cached.clone()
                } else {
                    let extracted = extract_x86_elf_atoms(&elf_path).with_context(|| {
                        format!(
                            "`[[target]]` #{idx} (`{target_label}`): failed to extract ELF atoms `{}`",
                            elf_path.display()
                        )
                    })?;
                    atom_cache.insert(key, extracted.clone());
                    extracted
                }
            }
            _ => {
                bail!(
                    "`[[target]]` #{idx} (`{target_label}`) must specify `atoms` or `elf` (either on the target or as a top-level default)"
                );
            }
        };

        let selected = filter_x86_atoms(loaded_atoms, &target.fns).with_context(|| {
            format!("`[[target]]` #{idx} (`{target_label}`): failed to filter `fns`")
        })?;
        if selected.is_empty() {
            bail!(
                "`[[target]]` #{idx} (`{target_label}`): no functions matched `fns = {:?}`",
                target.fns
            );
        }

        let leak_mode = match target
            .leak_model
            .as_deref()
            .or(cfg.leak_model.as_deref())
        {
            Some(s) => parse_leak_mode(s).with_context(|| {
                format!("`[[target]]` #{idx} (`{target_label}`): invalid `leak_model`")
            })?,
            None => X86CertLeakMode::Erased,
        };
        let shards = target.shards.or(cfg.shards).unwrap_or(1);
        let shard_dir = target.shard_dir.or(cfg.shard_dir).unwrap_or(false);
        let shard_dir_sibling = target
            .shard_dir_sibling
            .or(cfg.shard_dir_sibling)
            .unwrap_or(false);
        let cc_str = target.cc.as_deref().or(cfg.cc.as_deref()).unwrap_or("sysv6");
        let entry_cc = X86CertCc::parse(cc_str).with_context(|| {
            format!("`[[target]]` #{idx} (`{target_label}`): invalid `cc`")
        })?;
        let stack_need_override = target.stack_need.or(cfg.stack_need);

        let mut callee_cc_overrides = BTreeMap::new();
        for (sym, cc_val) in cfg.callee_cc.iter().chain(target.callee_cc.iter()) {
            let parsed_cc = X86CertCc::parse(cc_val).with_context(|| {
                format!(
                    "`[[target]]` #{idx} (`{target_label}`): invalid `callee_cc` for `{sym}`"
                )
            })?;
            callee_cc_overrides.insert(sym.clone(), parsed_cc);
        }

        let module_name = target.module.clone().unwrap_or_else(|| {
            out_path
                .file_stem()
                .map(|s| sanitize_lean_ident(&s.to_string_lossy()))
                .unwrap_or_else(|| "Generated.X86Certs".to_string())
        });

        let emit_cfg = X86CertEmitConfig {
            module_name,
            atoms_module,
            atoms_ns,
            leak_mode,
            shards,
            shard_dir,
            shard_dir_sibling,
            entry_cc,
            stack_need_override,
            callee_cc_overrides,
        };

        let mut built = Vec::with_capacity(selected.len());
        for atom in &selected {
            built.push(build_x86_atom_cert(atom, &emit_cfg).with_context(|| {
                format!(
                    "`[[target]]` #{idx} (`{target_label}`): failed to build cert for `{}`",
                    atom.debug_name
                )
            })?);
        }

        if emit_cfg.shard_dir && emit_cfg.shards > 1 && built.iter().any(|c| c.blocks.len() > 1) {
            let (paths, updated) = write_sharded_cert_bundle(&out_path, &built, &emit_cfg)?;
            written_count += updated;
            for p in paths {
                if p != out_path && !seen_outputs.insert(p.clone()) {
                    bail!(
                        "duplicate output path `{}` across `[[target]]` entries in `{}`",
                        p.display(),
                        cfg_path.display()
                    );
                }
                emitted_outputs.push(p);
            }
        } else {
            let lean_src = emit_x86_atom_certs_lean(&built, &emit_cfg);
            if write_if_changed(&out_path, &lean_src)? {
                written_count += 1;
            }
            cleanup_stale_shard_dir(&shard_dir_path(&out_path, false), None)?;
            cleanup_stale_shard_dir(&shard_dir_path(&out_path, true), None)?;
            emitted_outputs.push(out_path);
        }
    }

    if let Some(manifest_path) = cli.manifest_out.as_deref() {
        write_out_manifest(manifest_path, &manifest_base, &emitted_outputs)?;
    }

    if !cli.quiet {
        eprintln!(
            "x86-decompile: processed {} target(s) from `{}` ({} updated)",
            emitted_outputs.len(),
            cfg_path.display(),
            written_count
        );
    }

    Ok(())
}

// ============================================================================
// Path Normalization, Atomic Write-If-Changed, and Manifest Emission
// ============================================================================

fn normalize_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in path.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                if !matches!(
                    out.components().next_back(),
                    None | Some(Component::ParentDir | Component::RootDir | Component::Prefix(_))
                ) {
                    out.pop();
                } else if !matches!(
                    out.components().next_back(),
                    Some(Component::RootDir | Component::Prefix(_))
                ) {
                    out.push(c);
                }
            }
            other => out.push(other),
        }
    }
    if out.as_os_str().is_empty() {
        PathBuf::from(".")
    } else {
        out
    }
}

fn resolve_rel(base: &Path, p: &Path) -> PathBuf {
    if p.is_absolute() {
        normalize_path(p)
    } else {
        normalize_path(&base.join(p))
    }
}

fn to_normalized_abs(path: &Path) -> Result<PathBuf> {
    if path.is_absolute() {
        Ok(normalize_path(path))
    } else {
        let cwd = std::env::current_dir().context("failed to read current working directory")?;
        Ok(normalize_path(&cwd.join(path)))
    }
}

fn rel_path_from(base_dir: &Path, target: &Path) -> Result<PathBuf> {
    let abs_base = to_normalized_abs(base_dir)?;
    let abs_target = to_normalized_abs(target)?;
    let base_comps: Vec<Component<'_>> = abs_base.components().collect();
    let target_comps: Vec<Component<'_>> = abs_target.components().collect();

    let mut common = 0usize;
    while common < base_comps.len()
        && common < target_comps.len()
        && base_comps[common] == target_comps[common]
    {
        common += 1;
    }

    if common == 0 {
        return Ok(abs_target);
    }

    let mut rel = PathBuf::new();
    for _ in common..base_comps.len() {
        rel.push(Component::ParentDir);
    }
    for comp in &target_comps[common..] {
        rel.push(comp.as_os_str());
    }
    if rel.as_os_str().is_empty() {
        Ok(PathBuf::from("."))
    } else {
        Ok(rel)
    }
}

/// Write `content` to `path` atomically only when the file does not exist or its content differs,
/// preserving mtimes for unchanged generated modules so Lake skips redundant recompilation.
fn write_if_changed(path: &Path, content: &str) -> Result<bool> {
    if let Ok(existing) = fs::read_to_string(path)
        && existing == content
    {
        return Ok(false);
    }
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create directory `{}`", parent.display()))?;
    }
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("x86_decompile");
    let tmp = path.with_file_name(format!(".{file_name}.tmp.{}", std::process::id()));
    fs::write(&tmp, content)
        .with_context(|| format!("failed to write temporary file `{}`", tmp.display()))?;
    if let Err(err) = fs::rename(&tmp, path) {
        let _ = fs::remove_file(&tmp);
        return Err(err)
            .with_context(|| format!("failed to atomically replace `{}`", path.display()));
    }
    Ok(true)
}

fn shard_dir_path(out_path: &Path, sibling: bool) -> PathBuf {
    if sibling {
        let stem = out_path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("Certs");
        out_path
            .parent()
            .unwrap_or_else(|| Path::new("."))
            .join(format!("{stem}Shards"))
    } else {
        out_path.with_extension("")
    }
}

/// Write shard directory (`Defs.lean`, `S0..S<k-1>.lean`) and `<Stem>.lean` atomically (preserving
/// mtimes on unchanged files), remove stale shard files when shard count shrinks, and return
/// `(written_paths, updated_count)`.
fn write_sharded_cert_bundle(
    out_path: &Path,
    built: &[vdec_x86::emit_cert::BuiltX86AtomCert],
    cfg: &X86CertEmitConfig,
) -> Result<(Vec<PathBuf>, usize)> {
    let bundle = emit_x86_atom_certs_lean_sharded(built, cfg);
    let shard_dir = shard_dir_path(out_path, cfg.shard_dir_sibling);
    let mut paths = Vec::with_capacity(bundle.shards.len() + 2);
    let mut updated = 0usize;

    let defs_path = shard_dir.join("Defs.lean");
    if write_if_changed(&defs_path, &bundle.defs)? {
        updated += 1;
    }
    paths.push(defs_path);

    for (si, shard_src) in bundle.shards.iter().enumerate() {
        let shard_path = shard_dir.join(format!("S{si}.lean"));
        if write_if_changed(&shard_path, shard_src)? {
            updated += 1;
        }
        paths.push(shard_path);
    }

    if write_if_changed(out_path, &bundle.top)? {
        updated += 1;
    }
    paths.push(out_path.to_path_buf());

    cleanup_stale_shard_dir(&shard_dir, Some(bundle.shards.len()))?;
    cleanup_stale_shard_dir(&shard_dir_path(out_path, !cfg.shard_dir_sibling), None)?;
    Ok((paths, updated))
}

/// Remove stale `S*.lean` / `Defs.lean` files under `shard_dir` when shard counts shrink
/// (`Some(active_shards)`) or a target switches away from that shard directory (`None`).
fn cleanup_stale_shard_dir(shard_dir: &Path, active_shards: Option<usize>) -> Result<()> {
    if !shard_dir.is_dir() {
        return Ok(());
    }
    for entry in fs::read_dir(&shard_dir)
        .with_context(|| format!("failed to read shard directory `{}`", shard_dir.display()))?
    {
        let entry = entry?;
        let fname = entry.file_name();
        let Some(name) = fname.to_str() else {
            continue;
        };
        let stale = match active_shards {
            None => {
                name == "Defs.lean"
                    || name
                        .strip_prefix('S')
                        .and_then(|s| s.strip_suffix(".lean"))
                        .is_some_and(|rest| {
                            !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())
                        })
            }
            Some(k) => name
                .strip_prefix('S')
                .and_then(|s| s.strip_suffix(".lean"))
                .is_some_and(|rest| rest.parse::<usize>().is_ok_and(|j| j >= k)),
        };
        if stale {
            let _ = fs::remove_file(entry.path());
        }
    }
    if active_shards.is_none() {
        let _ = fs::remove_dir(&shard_dir);
    }
    Ok(())
}

/// Atomically write the sorted unique list of generated output paths (relative to `base_dir`, `/`
/// separators, one per line) for Lake trace tracking and stale-file cleanup.
fn write_out_manifest(manifest_path: &Path, base_dir: &Path, outputs: &[PathBuf]) -> Result<()> {
    let mut rels: BTreeSet<String> = BTreeSet::new();
    for out in outputs {
        let rel = rel_path_from(base_dir, out)?;
        rels.insert(rel.to_string_lossy().replace('\\', "/"));
    }
    let mut body = String::new();
    for r in rels {
        body.push_str(&r);
        body.push('\n');
    }
    write_if_changed(manifest_path, &body)?;
    Ok(())
}

// ============================================================================
// Minimal Zero-Dependency TOML Parser for `decompile_x86.toml`
// ============================================================================

#[derive(Debug, Clone)]
enum TomlVal {
    Str(String),
    Int(u64),
    Bool(bool),
    Array(Vec<TomlVal>),
    Table(BTreeMap<String, TomlVal>),
}

impl TomlVal {
    fn expect_str(self, key: &str, line: usize) -> Result<String> {
        match self {
            TomlVal::Str(s) => Ok(s),
            _ => bail!("line {line}: key `{key}` expects a string"),
        }
    }

    fn expect_usize(self, key: &str, line: usize) -> Result<usize> {
        match self {
            TomlVal::Int(n) => usize::try_from(n)
                .map_err(|_| anyhow::anyhow!("line {line}: key `{key}` integer `{n}` out of range")),
            _ => bail!("line {line}: key `{key}` expects a non-negative integer"),
        }
    }

    fn expect_bool(self, key: &str, line: usize) -> Result<bool> {
        match self {
            TomlVal::Bool(b) => Ok(b),
            _ => bail!("line {line}: key `{key}` expects a boolean (`true` or `false`)"),
        }
    }

    fn expect_str_vec(self, key: &str, line: usize) -> Result<Vec<String>> {
        match self {
            TomlVal::Array(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    match item {
                        TomlVal::Str(s) => out.push(s),
                        _ => bail!("line {line}: key `{key}` array entries must be strings"),
                    }
                }
                Ok(out)
            }
            _ => bail!("line {line}: key `{key}` expects an array of strings"),
        }
    }

    fn expect_str_map(self, key: &str, line: usize) -> Result<BTreeMap<String, String>> {
        match self {
            TomlVal::Table(map) => {
                let mut out = BTreeMap::new();
                for (k, v) in map {
                    match v {
                        TomlVal::Str(s) => {
                            out.insert(k, s);
                        }
                        _ => bail!("line {line}: key `{key}.{k}` expects a string"),
                    }
                }
                Ok(out)
            }
            _ => bail!("line {line}: key `{key}` expects an inline table `{{ sym = \"cc\" }}`"),
        }
    }
}

struct TomlParser<'a> {
    src: &'a [u8],
    pos: usize,
    line: usize,
}

impl<'a> TomlParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            src: input.as_bytes(),
            pos: 0,
            line: 1,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.src.get(self.pos).copied()
    }

    fn peek_at(&self, offset: usize) -> Option<u8> {
        self.src.get(self.pos + offset).copied()
    }

    fn bump(&mut self) -> Option<u8> {
        let b = self.peek()?;
        self.pos += 1;
        if b == b'\n' {
            self.line += 1;
        }
        Some(b)
    }

    fn skip_hws(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r')) {
            self.bump();
        }
    }

    fn skip_comment(&mut self) {
        if self.peek() == Some(b'#') {
            while let Some(b) = self.peek() {
                if b == b'\n' {
                    break;
                }
                self.bump();
            }
        }
    }

    fn skip_ws_and_comments_multiline(&mut self) {
        loop {
            while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
                self.bump();
            }
            if self.peek() == Some(b'#') {
                self.skip_comment();
            } else {
                break;
            }
        }
    }

    fn expect_line_end(&mut self) -> Result<()> {
        self.skip_hws();
        self.skip_comment();
        match self.peek() {
            None => Ok(()),
            Some(b'\n') => {
                self.bump();
                Ok(())
            }
            Some(ch) => bail!(
                "line {}: unexpected trailing character `{}`",
                self.line,
                ch as char
            ),
        }
    }

    fn parse_basic_string(&mut self) -> Result<String> {
        let start_line = self.line;
        if self.bump() != Some(b'"') {
            bail!("line {start_line}: expected `\"`");
        }
        let mut out: Vec<u8> = Vec::new();
        while let Some(b) = self.bump() {
            match b {
                b'"' => {
                    return String::from_utf8(out)
                        .with_context(|| format!("line {start_line}: invalid UTF-8 in string"));
                }
                b'\n' => bail!("line {start_line}: unterminated double-quoted string"),
                b'\\' => {
                    let esc = self.bump().ok_or_else(|| {
                        anyhow::anyhow!("line {start_line}: unterminated escape sequence")
                    })?;
                    match esc {
                        b'"' => out.push(b'"'),
                        b'\\' => out.push(b'\\'),
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        b'b' => out.push(0x08),
                        b'f' => out.push(0x0C),
                        b'u' | b'U' => {
                            let digits = if esc == b'u' { 4 } else { 8 };
                            let mut hex = String::with_capacity(digits);
                            for _ in 0..digits {
                                let d = self.bump().ok_or_else(|| {
                                    anyhow::anyhow!("line {start_line}: truncated unicode escape")
                                })?;
                                hex.push(d as char);
                            }
                            let cp = u32::from_str_radix(&hex, 16).with_context(|| {
                                format!("line {start_line}: invalid unicode escape `\\{}{hex}`", esc as char)
                            })?;
                            let ch = char::from_u32(cp).ok_or_else(|| {
                                anyhow::anyhow!("line {start_line}: invalid unicode scalar `{hex}`")
                            })?;
                            let mut buf = [0u8; 4];
                            out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                        }
                        other => bail!(
                            "line {start_line}: unsupported escape sequence `\\{}`",
                            other as char
                        ),
                    }
                }
                other => out.push(other),
            }
        }
        bail!("line {start_line}: unterminated double-quoted string")
    }

    fn parse_literal_string(&mut self) -> Result<String> {
        let start_line = self.line;
        if self.bump() != Some(b'\'') {
            bail!("line {start_line}: expected `'`");
        }
        let start = self.pos;
        while let Some(b) = self.peek() {
            if b == b'\'' {
                let slice = std::str::from_utf8(&self.src[start..self.pos])
                    .with_context(|| format!("line {start_line}: invalid UTF-8 in string"))?;
                self.bump();
                return Ok(slice.to_string());
            }
            if b == b'\n' {
                bail!("line {start_line}: unterminated single-quoted string");
            }
            self.bump();
        }
        bail!("line {start_line}: unterminated single-quoted string")
    }

    fn parse_key(&mut self) -> Result<String> {
        self.skip_hws();
        match self.peek() {
            Some(b'"') => self.parse_basic_string(),
            Some(b'\'') => self.parse_literal_string(),
            Some(_) => {
                let start = self.pos;
                while let Some(b) = self.peek() {
                    if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' {
                        self.bump();
                    } else {
                        break;
                    }
                }
                if self.pos == start {
                    bail!("line {}: expected key", self.line);
                }
                Ok(std::str::from_utf8(&self.src[start..self.pos])
                    .unwrap()
                    .to_string())
            }
            None => bail!("line {}: unexpected end of input while reading key", self.line),
        }
    }

    fn parse_int(&mut self) -> Result<u64> {
        let start_line = self.line;
        let start = self.pos;
        while let Some(b) = self.peek() {
            if b.is_ascii_alphanumeric() || b == b'_' {
                self.bump();
            } else {
                break;
            }
        }
        let raw = std::str::from_utf8(&self.src[start..self.pos])
            .with_context(|| format!("line {start_line}: invalid UTF-8 in integer"))?;
        let cleaned = raw.replace('_', "");
        if let Some(hex) = cleaned
            .strip_prefix("0x")
            .or_else(|| cleaned.strip_prefix("0X"))
        {
            u64::from_str_radix(hex, 16)
                .with_context(|| format!("line {start_line}: invalid hex integer `{raw}`"))
        } else {
            cleaned
                .parse::<u64>()
                .with_context(|| format!("line {start_line}: invalid integer `{raw}`"))
        }
    }

    fn parse_array(&mut self) -> Result<Vec<TomlVal>> {
        let start_line = self.line;
        if self.bump() != Some(b'[') {
            bail!("line {start_line}: expected `[`");
        }
        let mut items = Vec::new();
        loop {
            self.skip_ws_and_comments_multiline();
            if self.peek() == Some(b']') {
                self.bump();
                return Ok(items);
            }
            items.push(self.parse_value()?);
            self.skip_ws_and_comments_multiline();
            match self.peek() {
                Some(b',') => {
                    self.bump();
                }
                Some(b']') => {
                    self.bump();
                    return Ok(items);
                }
                Some(ch) => bail!(
                    "line {}: expected `,` or `]` in array, found `{}`",
                    self.line,
                    ch as char
                ),
                None => bail!("line {start_line}: unterminated array `[`"),
            }
        }
    }

    fn parse_inline_table(&mut self) -> Result<BTreeMap<String, TomlVal>> {
        let start_line = self.line;
        if self.bump() != Some(b'{') {
            bail!("line {start_line}: expected `{{`");
        }
        let mut map = BTreeMap::new();
        loop {
            self.skip_ws_and_comments_multiline();
            if self.peek() == Some(b'}') {
                self.bump();
                return Ok(map);
            }
            let key = self.parse_key()?;
            self.skip_hws();
            if self.bump() != Some(b'=') {
                bail!("line {}: expected `=` after inline-table key `{key}`", self.line);
            }
            self.skip_hws();
            let val = self.parse_value()?;
            if map.insert(key.clone(), val).is_some() {
                bail!("line {}: duplicate inline-table key `{key}`", self.line);
            }
            self.skip_ws_and_comments_multiline();
            match self.peek() {
                Some(b',') => {
                    self.bump();
                }
                Some(b'}') => {
                    self.bump();
                    return Ok(map);
                }
                Some(ch) => bail!(
                    "line {}: expected `,` or `}}` in inline table, found `{}`",
                    self.line,
                    ch as char
                ),
                None => bail!("line {start_line}: unterminated inline table `{{`"),
            }
        }
    }

    fn parse_bool(&mut self) -> Result<bool> {
        let start_line = self.line;
        let start = self.pos;
        while let Some(b) = self.peek() {
            if b.is_ascii_alphanumeric() || b == b'_' || b == b'-' {
                self.bump();
            } else {
                break;
            }
        }
        let raw = std::str::from_utf8(&self.src[start..self.pos])
            .with_context(|| format!("line {start_line}: invalid UTF-8 in boolean"))?;
        match raw {
            "true" => Ok(true),
            "false" => Ok(false),
            _ => bail!("line {start_line}: unexpected value `{raw}` (expected `true` or `false`)"),
        }
    }

    fn parse_value(&mut self) -> Result<TomlVal> {
        self.skip_hws();
        match self.peek() {
            Some(b'"') => Ok(TomlVal::Str(self.parse_basic_string()?)),
            Some(b'\'') => Ok(TomlVal::Str(self.parse_literal_string()?)),
            Some(b'[') => Ok(TomlVal::Array(self.parse_array()?)),
            Some(b'{') => Ok(TomlVal::Table(self.parse_inline_table()?)),
            Some(b't' | b'f') => Ok(TomlVal::Bool(self.parse_bool()?)),
            Some(b) if b.is_ascii_digit() => Ok(TomlVal::Int(self.parse_int()?)),
            Some(ch) => bail!(
                "line {}: unexpected value starting with `{}`",
                self.line,
                ch as char
            ),
            None => bail!("line {}: expected value", self.line),
        }
    }

    fn parse_header(&mut self) -> Result<(bool, Vec<String>)> {
        let start_line = self.line;
        let is_array_table = self.peek() == Some(b'[') && self.peek_at(1) == Some(b'[');
        self.bump();
        if is_array_table {
            self.bump();
        }
        let mut parts = Vec::new();
        loop {
            parts.push(self.parse_key()?);
            self.skip_hws();
            if self.peek() == Some(b'.') {
                self.bump();
                continue;
            }
            break;
        }
        if is_array_table {
            if self.bump() != Some(b']') || self.bump() != Some(b']') {
                bail!("line {start_line}: expected `]]` to close array-of-tables header");
            }
        } else if self.bump() != Some(b']') {
            bail!("line {start_line}: expected `]` to close table header");
        }
        self.expect_line_end()?;
        Ok((is_array_table, parts))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ConfigSection {
    Top,
    TopCalleeCc,
    Target,
    TargetCalleeCc,
}

fn parse_x86_decompile_toml(input: &str) -> Result<X86DecompileConfigFile> {
    let mut parser = TomlParser::new(input);
    let mut cfg = X86DecompileConfigFile::default();
    let mut section = ConfigSection::Top;

    loop {
        parser.skip_ws_and_comments_multiline();
        let Some(b) = parser.peek() else {
            break;
        };
        let line = parser.line;
        if b == b'[' {
            let (is_array, parts) = parser.parse_header()?;
            let parts_ref: Vec<&str> = parts.iter().map(String::as_str).collect();
            match (is_array, parts_ref.as_slice()) {
                (true, ["target"]) => {
                    cfg.targets.push(X86TargetSpec::default());
                    section = ConfigSection::Target;
                }
                (false, ["callee_cc"]) => {
                    section = ConfigSection::TopCalleeCc;
                }
                (false, ["target", "callee_cc"]) => {
                    if cfg.targets.is_empty() {
                        bail!(
                            "line {line}: `[target.callee_cc]` must appear after a `[[target]]` header"
                        );
                    }
                    section = ConfigSection::TargetCalleeCc;
                }
                _ => {
                    let bracket = if is_array { "[[" } else { "[" };
                    let close = if is_array { "]]" } else { "]" };
                    bail!(
                        "line {line}: unsupported section `{bracket}{}{close}` (expected `[[target]]`, `[callee_cc]`, or `[target.callee_cc]`)",
                        parts.join(".")
                    );
                }
            }
            continue;
        }

        let key = parser.parse_key()?;
        parser.skip_hws();
        if parser.bump() != Some(b'=') {
            bail!("line {line}: expected `=` after key `{key}`");
        }
        let val = parser.parse_value()?;
        parser.expect_line_end()?;

        match section {
            ConfigSection::Top => match key.as_str() {
                "base_dir" => cfg.base_dir = Some(PathBuf::from(val.expect_str(&key, line)?)),
                "atoms" => cfg.atoms = Some(PathBuf::from(val.expect_str(&key, line)?)),
                "atoms_bin" => cfg.atoms_bin = Some(PathBuf::from(val.expect_str(&key, line)?)),
                "elf" => cfg.elf = Some(PathBuf::from(val.expect_str(&key, line)?)),
                "atoms_module" => cfg.atoms_module = Some(val.expect_str(&key, line)?),
                "atoms_ns" => cfg.atoms_ns = Some(val.expect_str(&key, line)?),
                "leak_model" => cfg.leak_model = Some(val.expect_str(&key, line)?),
                "shards" => cfg.shards = Some(val.expect_usize(&key, line)?),
                "shard_dir" => cfg.shard_dir = Some(val.expect_bool(&key, line)?),
                "shard_dir_sibling" => cfg.shard_dir_sibling = Some(val.expect_bool(&key, line)?),
                "cc" => cfg.cc = Some(val.expect_str(&key, line)?),
                "stack_need" => cfg.stack_need = Some(val.expect_usize(&key, line)?),
                "callee_cc" => cfg.callee_cc.extend(val.expect_str_map(&key, line)?),
                other => bail!("line {line}: unknown top-level key `{other}` in decompile_x86.toml"),
            },
            ConfigSection::TopCalleeCc => {
                cfg.callee_cc.insert(key.clone(), val.expect_str(&key, line)?);
            }
            ConfigSection::Target => {
                let target = cfg.targets.last_mut().expect("target exists");
                match key.as_str() {
                    "atoms" => target.atoms = Some(PathBuf::from(val.expect_str(&key, line)?)),
                    "atoms_bin" => {
                        target.atoms_bin = Some(PathBuf::from(val.expect_str(&key, line)?))
                    }
                    "elf" => target.elf = Some(PathBuf::from(val.expect_str(&key, line)?)),
                    "atoms_module" => target.atoms_module = Some(val.expect_str(&key, line)?),
                    "atoms_ns" => target.atoms_ns = Some(val.expect_str(&key, line)?),
                    "module" => target.module = Some(val.expect_str(&key, line)?),
                    "out" => target.out = Some(PathBuf::from(val.expect_str(&key, line)?)),
                    "fns" => target.fns = val.expect_str_vec(&key, line)?,
                    "leak_model" => target.leak_model = Some(val.expect_str(&key, line)?),
                    "shards" => target.shards = Some(val.expect_usize(&key, line)?),
                    "shard_dir" => target.shard_dir = Some(val.expect_bool(&key, line)?),
                    "shard_dir_sibling" => {
                        target.shard_dir_sibling = Some(val.expect_bool(&key, line)?)
                    }
                    "cc" => target.cc = Some(val.expect_str(&key, line)?),
                    "stack_need" => target.stack_need = Some(val.expect_usize(&key, line)?),
                    "callee_cc" => target.callee_cc.extend(val.expect_str_map(&key, line)?),
                    other => {
                        bail!("line {line}: unknown `[[target]]` key `{other}` in decompile_x86.toml")
                    }
                }
            }
            ConfigSection::TargetCalleeCc => {
                let target = cfg.targets.last_mut().expect("target exists");
                target
                    .callee_cc
                    .insert(key.clone(), val.expect_str(&key, line)?);
            }
        }
    }

    Ok(cfg)
}
