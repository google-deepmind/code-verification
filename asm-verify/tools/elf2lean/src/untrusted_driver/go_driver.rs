// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Deterministic Go Binary Build Driver (`[go_binary]` in `translation.toml`) — `[OUTSIDE TCB]`.
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (`[infra]` — locates a pinned Go toolchain, compiles a
//!   deterministic static AArch64 `ET_EXEC` Go binary and optional unstripped symbol companion,
//!   verifies pinned SHA-256 digests, and drives `extract_elf`, `go_data`, `go_placement`, and
//!   `gopclntab` emission).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use anyhow::{Context, Result, anyhow, bail};
use regex::Regex;

use crate::trusted_common::sha256_hex;
use crate::untrusted_atoms::elf_placement::ElfPlacementOptions;
use crate::untrusted_atoms::emit::{EmitAtomsOptions, emit_atoms_module};
use crate::untrusted_atoms::extract_elf::{ExtractElfOptions, extract_atoms_from_elf};
use crate::untrusted_atoms::go_placement::{
    GoPlacementOptions, emit_go_elf_placement_module, place_go_elf,
};
use crate::untrusted_atoms::gopclntab::{
    self, ParseOptions,
    abi::analyze_go_abi_metadata,
    emit::{EmitLeanOptions, emit_lean_module_with_abi},
};
use crate::untrusted_driver::config::{ExportConfig, GoBinaryConfig};
use crate::untrusted_driver::pipeline::GeneratedFile;
use crate::untrusted_driver::relative_display;
use crate::untrusted_dwarf::go_layout::{GoLayoutEmitOptions, emit_go_layouts_lean};

/// Resolved Go compiler binary and optional `GOROOT` override.
#[derive(Clone, Debug)]
pub struct ResolvedGoToolchain {
    pub go_bin: PathBuf,
    pub goroot: Option<PathBuf>,
    pub version_line: String,
}

fn run_go_version(go_bin: &Path, goroot: Option<&Path>) -> Result<String> {
    let mut cmd = Command::new(go_bin);
    cmd.arg("version");
    if let Some(gr) = goroot {
        cmd.env("GOROOT", gr);
    }
    let out = cmd
        .output()
        .with_context(|| format!("failed to run `{} version`", go_bin.display()))?;
    if !out.status.success() {
        bail!(
            "`{} version` failed: {}",
            go_bin.display(),
            String::from_utf8_lossy(&out.stderr).trim()
        );
    }
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_string())
}

fn version_matches(version_line: &str, expected: &str) -> bool {
    let want = expected.trim();
    if want.is_empty() {
        return true;
    }
    let normalized = if want.starts_with("go") {
        want.to_string()
    } else {
        format!("go{want}")
    };
    version_line
        .strip_prefix("go version ")
        .and_then(|rest| rest.split_whitespace().next())
        .is_some_and(|tok| tok == normalized || tok.starts_with(&format!("{normalized}.")))
}

/// Discover a Go toolchain matching `cfg.go_version` (checking explicit `go_bin`, `$GO`,
/// `$HOME/.local/opt/go-<ver>/bin/go`, and `PATH`).
pub fn resolve_go_toolchain(cfg: &GoBinaryConfig) -> Result<ResolvedGoToolchain> {
    let mut candidates: Vec<(PathBuf, Option<PathBuf>)> = Vec::new();
    if let Some(explicit) = &cfg.go_bin {
        let goroot = explicit
            .parent()
            .and_then(Path::parent)
            .filter(|p| p.join("src").is_dir())
            .map(Path::to_path_buf);
        candidates.push((explicit.clone(), goroot));
    }
    if let Ok(env_go) = env::var("GO")
        && !env_go.trim().is_empty()
    {
        let p = PathBuf::from(env_go.trim());
        let goroot = p
            .parent()
            .and_then(Path::parent)
            .filter(|d| d.join("src").is_dir())
            .map(Path::to_path_buf);
        candidates.push((p, goroot));
    }
    if let Some(ver) = &cfg.go_version {
        let bare = ver.trim().strip_prefix("go").unwrap_or(ver.trim());
        if let Ok(home) = env::var("HOME") {
            let opt_dir = PathBuf::from(&home)
                .join(".local/opt")
                .join(format!("go-{bare}"));
            let bin = opt_dir.join("bin/go");
            if bin.is_file() {
                candidates.push((bin, Some(opt_dir)));
            }
        }
    }
    if let Ok(path_go) = which::which("go") {
        candidates.push((path_go, None));
    }

    let mut errors = Vec::new();
    for (bin, goroot) in candidates {
        match run_go_version(&bin, goroot.as_deref()) {
            Ok(vline) => {
                if let Some(want) = &cfg.go_version
                    && !version_matches(&vline, want)
                {
                    errors.push(format!(
                        "`{}` reported `{vline}` (expected `{want}`)",
                        bin.display()
                    ));
                    continue;
                }
                return Ok(ResolvedGoToolchain {
                    go_bin: bin,
                    goroot,
                    version_line: vline,
                });
            }
            Err(e) => errors.push(e.to_string()),
        }
    }

    let want_desc = cfg
        .go_version
        .as_deref()
        .map_or_else(|| "any Go".to_string(), |v| format!("Go `{v}`"));
    bail!(
        "could not locate a working {want_desc} toolchain:\n  {}",
        errors.join("\n  ")
    )
}

/// Remove `-s` and `-w` stripping tokens from a Go `-ldflags` string to produce a symbol+DWARF
/// companion build with identical codegen and `-X` definitions.
pub fn strip_sw_from_ldflags(ldflags: &str) -> String {
    let mut kept = Vec::new();
    let mut skip_next = false;
    for tok in ldflags.split_whitespace() {
        if skip_next {
            kept.push(tok);
            skip_next = false;
            continue;
        }
        if tok == "-X" {
            kept.push(tok);
            skip_next = true;
            continue;
        }
        if tok == "-s" || tok == "-w" {
            continue;
        }
        kept.push(tok);
    }
    kept.join(" ")
}

/// Compiled Go binary payload (main stripped/configured ELF + optional unstripped symbol ELF).
#[derive(Clone, Debug)]
pub struct BuiltGoBinary {
    pub elf_bytes: Vec<u8>,
    pub elf_sha256: String,
    pub sym_elf_bytes: Option<Vec<u8>>,
    pub toolchain_version: String,
}

fn invoke_go_build(
    tc: &ResolvedGoToolchain,
    cfg: &GoBinaryConfig,
    ldflags: Option<&str>,
    out_path: &Path,
) -> Result<Vec<u8>> {
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create `{}`", parent.display()))?;
    }
    let mut cmd = Command::new(&tc.go_bin);
    cmd.current_dir(&cfg.module_dir);
    cmd.env("GOOS", &cfg.goos);
    cmd.env("GOARCH", &cfg.goarch);
    cmd.env("CGO_ENABLED", if cfg.cgo_enabled { "1" } else { "0" });
    cmd.env("LC_ALL", "C");
    if let Some(gr) = &tc.goroot {
        cmd.env("GOROOT", gr);
    }
    cmd.arg("build");
    if cfg.trimpath {
        cmd.arg("-trimpath");
    }
    if !cfg.buildvcs {
        cmd.arg("-buildvcs=false");
    }
    if !cfg.tags.is_empty() {
        cmd.arg(format!("-tags={}", cfg.tags.join(",")));
    }
    if let Some(gcflags) = &cfg.gcflags
        && !gcflags.trim().is_empty()
    {
        cmd.arg(format!("-gcflags={gcflags}"));
    }
    if let Some(ld) = ldflags
        && !ld.trim().is_empty()
    {
        cmd.arg(format!("-ldflags={ld}"));
    }
    cmd.arg("-o").arg(out_path);
    cmd.arg(&cfg.package);

    let out = cmd.output().with_context(|| {
        format!(
            "failed to run `{} build {}` in `{}`",
            tc.go_bin.display(),
            cfg.package,
            cfg.module_dir.display()
        )
    })?;
    if !out.status.success() {
        bail!(
            "`go build {}` failed (exit {:?}):\n{}",
            cfg.package,
            out.status.code(),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    fs::read(out_path).with_context(|| format!("failed to read built Go ELF `{}`", out_path.display()))
}

/// Deterministically build the Go binary configured by `cfg` (plus an optional companion unstripped
/// symbol/DWARF ELF when `need_sym_elf` is `true` or `cfg.sym_elf_out` is configured).
pub fn build_go_binary(cfg: &GoBinaryConfig, need_sym_elf: bool) -> Result<BuiltGoBinary> {
    let tc = resolve_go_toolchain(cfg)?;
    let stage = tempfile::Builder::new()
        .prefix("elf2lean_go_build_")
        .tempdir()
        .context("failed to create Go build staging directory")?;

    let main_tmp = stage.path().join("app.elf");
    let elf_bytes = invoke_go_build(&tc, cfg, cfg.ldflags.as_deref(), &main_tmp)?;
    let actual_sha = sha256_hex(&elf_bytes);
    if let Some(expected_sha) = &cfg.sha256
        && actual_sha != expected_sha.trim().to_ascii_lowercase()
    {
        bail!(
            "built Go binary `{}` SHA-256 mismatch: expected `{expected_sha}`, got `{actual_sha}`",
            cfg.package
        );
    }

    let ldflags_strips = cfg
        .ldflags
        .as_deref()
        .is_some_and(|s| s.split_whitespace().any(|t| t == "-s" || t == "-w"));
    let sym_elf_bytes = if need_sym_elf || cfg.sym_elf_out.is_some() {
        if ldflags_strips {
            let sym_ldflags = cfg
                .ldflags
                .as_deref()
                .map(strip_sw_from_ldflags)
                .filter(|s| !s.is_empty());
            let sym_tmp = stage.path().join("app_sym.elf");
            Some(invoke_go_build(&tc, cfg, sym_ldflags.as_deref(), &sym_tmp)?)
        } else {
            Some(elf_bytes.clone())
        }
    } else {
        None
    };

    Ok(BuiltGoBinary {
        elf_bytes,
        elf_sha256: actual_sha,
        sym_elf_bytes,
        toolchain_version: tc.version_line,
    })
}

/// Execute the complete `[go_binary]` generation pipeline for `cfg`:
/// 1. Deterministically build the Go ELF (and companion sym ELF if needed).
/// 2. Extract placement-generic `CodeAtomIr` + Go `DataAtomIr` bundle (`extract_atoms_from_elf`).
/// 3. Emit `<ObjName>Atoms.lean` (+ optional `.bin` sidecar).
/// 4. Match & emit `<ObjName>Placement.lean` (`place_go_elf` + `StaticElfConfig` + Go metadata).
/// 5. Optionally emit `<ObjName>Pcln.lean` (`gopclntab` + Go `ABIInternal`/`ABI0` metadata).
pub fn generate_go_binary_config(cfg: &ExportConfig) -> Result<Vec<GeneratedFile>> {
    let go_cfg = cfg
        .go_binary
        .as_ref()
        .ok_or_else(|| anyhow!("missing `[go_binary]` configuration"))?;

    let need_sym = go_cfg.sym_elf_out.is_some()
        || cfg.atoms.layout_file.is_some()
        || cfg.atoms.extract_data
        || cfg.atoms.gopclntab_file.is_some();
    let built = build_go_binary(go_cfg, need_sym)?;

    let mut files = Vec::new();
    let elf_disk_path = go_cfg.elf_out.clone().or_else(|| cfg.atoms.elf.clone());
    if let Some(ref p) = elf_disk_path {
        files.push(GeneratedFile {
            path: p.clone(),
            contents: built.elf_bytes.clone(),
            text: false,
        });
    }
    if let Some(ref sym_p) = go_cfg.sym_elf_out
        && let Some(ref sym_bytes) = built.sym_elf_bytes
    {
        files.push(GeneratedFile {
            path: sym_p.clone(),
            contents: sym_bytes.clone(),
            text: false,
        });
    }

    let extract_opts = ExtractElfOptions {
        unit_name: cfg.obj_name.clone(),
        prefixes: cfg.atoms.extract_prefixes.clone(),
        roots: cfg.atoms.extract_roots.clone(),
        cone_only: cfg.atoms.cone_only,
        bind_strong_exports: cfg.atoms.bind_strong_exports,
        extract_data: cfg.atoms.extract_data,
        extra_data_prefixes: cfg.atoms.extra_data_prefixes.clone(),
        sym_elf_bytes: built.sym_elf_bytes.clone(),
    };
    let report = extract_atoms_from_elf(&built.elf_bytes, &extract_opts)?;

    let ns = (!cfg.namespace_prefix.is_empty()).then(|| cfg.namespace_prefix.clone());
    let atoms_stem = cfg
        .atoms
        .atoms_file
        .file_stem()
        .unwrap_or_default()
        .to_string_lossy();
    let bin_file_name = format!("{atoms_stem}.bin");
    let bin_path = cfg.atoms.atoms_file.with_file_name(&bin_file_name);

    let mut prov = vec![
        ("Go toolchain".into(), format!("`{}`", built.toolchain_version)),
        ("Go package".into(), format!("`{}`", go_cfg.package)),
        ("ELF SHA-256".into(), built.elf_sha256.clone()),
    ];
    for sb in &cfg.atoms.shared_bundles {
        prov.push(("Shared bundle".into(), format!("`{}`", sb.display())));
    }

    let atoms_emission = emit_atoms_module(
        &EmitAtomsOptions {
            license_header: cfg.license_header.clone(),
            title: format!("{} — Go AtomSep.ObjLink Atoms", cfg.title),
            provenance: prov.clone(),
            namespace: ns.clone(),
            bin_file_name: Some(bin_file_name),
            inline_bytes_threshold: cfg.atoms.inline_bytes_threshold,
        },
        &report.bundle,
    );
    files.push(GeneratedFile {
        path: cfg.atoms.atoms_file.clone(),
        contents: atoms_emission.lean_src.into_bytes(),
        text: true,
    });
    if let Some(bin_bytes) = atoms_emission.bin_bytes {
        files.push(GeneratedFile {
            path: bin_path,
            contents: bin_bytes,
            text: false,
        });
    }

    // Placement witness (`place_go_elf`).
    let go_place_opts = GoPlacementOptions {
        carve_gopclntab: true,
        carve_gc_bitmaps: true,
        emit_inittask_witness: cfg.atoms.emit_inittask_witness,
        emit_data_split: cfg.atoms.emit_data_split,
        carve_unwind_tables: false,
    };
    let placed = place_go_elf(
        &report.bundle,
        &[],
        &built.elf_bytes,
        built.sym_elf_bytes.as_deref(),
        &cfg.atoms.exports,
        &go_place_opts,
    )?;
    let placement_dir = cfg
        .atoms
        .placement_file
        .parent()
        .unwrap_or_else(|| Path::new("."));
    let elf_rel = elf_disk_path
        .as_deref()
        .map(|p| relative_display(p, placement_dir));
    let mut place_prov = prov.clone();
    if let Some(ref rel) = elf_rel {
        place_prov.push((
            "ELF binary".into(),
            format!("`{rel}` sha256 {}", built.elf_sha256),
        ));
    }
    let place_src = emit_go_elf_placement_module(
        &ElfPlacementOptions {
            license_header: cfg.license_header.clone(),
            title: format!("{} — Go ELF64 Placement Witness", cfg.title),
            provenance: place_prov,
            atoms_imports: vec![cfg.atoms.atoms_module.clone()],
            atom_qualifiers: std::collections::BTreeMap::new(),
            namespace: ns.clone(),
            prefix: cfg.atoms.prefix.clone(),
            elf_rel_path: elf_rel,
        },
        &report.bundle,
        &placed,
        &go_place_opts,
    )?;
    files.push(GeneratedFile {
        path: cfg.atoms.placement_file.clone(),
        contents: place_src.into_bytes(),
        text: true,
    });

    // Optional `.gopclntab` + Go `ABIInternal`/`ABI0` metadata Lean module.
    if let Some(ref pcln_path) = cfg.atoms.gopclntab_file {
        let regex_pat = cfg.atoms.gopclntab_func_regex.clone().or_else(|| {
            if cfg.atoms.extract_prefixes.is_empty() {
                None
            } else {
                let alts: Vec<String> = cfg
                    .atoms
                    .extract_prefixes
                    .iter()
                    .map(|p| format!("^{}", regex::escape(p)))
                    .collect();
                Some(alts.join("|"))
            }
        });
        let regex = regex_pat
            .as_deref()
            .map(|pat| Regex::new(pat).with_context(|| format!("invalid gopclntab regex `{pat}`")))
            .transpose()?;
        let pcln_report = gopclntab::parse_gopclntab(
            &built.elf_bytes,
            &ParseOptions {
                func_filter: regex.as_ref(),
                emit_raw: cfg.atoms.gopclntab_emit_raw,
            },
        )?;
        let abi = if cfg.atoms.gopclntab_emit_abi {
            Some(analyze_go_abi_metadata(
                &pcln_report,
                &built.elf_bytes,
                built.sym_elf_bytes.as_deref(),
            ))
        } else {
            None
        };
        let pcln_ns = ns
            .as_deref()
            .map(|n| format!("{n}.GoPcln"))
            .unwrap_or_else(|| "GoPcln".to_string());
        let pcln_src = emit_lean_module_with_abi(
            &pcln_report,
            &[],
            abi.as_deref(),
            &EmitLeanOptions {
                namespace: pcln_ns,
                emit_raw: cfg.atoms.gopclntab_emit_raw,
                source_label: Some(go_cfg.package.clone()),
            },
        );
        files.push(GeneratedFile {
            path: pcln_path.clone(),
            contents: pcln_src.into_bytes(),
            text: true,
        });
    }

    // Optional Go DWARF struct/slice/string/interface layout Lean module (`layout --go`).
    if let Some(ref layout_path) = cfg.atoms.layout_file {
        let dwarf_elf = built.sym_elf_bytes.as_deref().unwrap_or(&built.elf_bytes);
        let filters: Vec<String> = cfg
            .atoms
            .layout_filter
            .as_deref()
            .filter(|s| !s.trim().is_empty())
            .map(|s| vec![s.to_string()])
            .unwrap_or_default();
        let layout_ns = ns
            .as_deref()
            .map(|n| format!("{n}.GoLayout"))
            .unwrap_or_else(|| "GoLayout".to_string());
        let layout_src = emit_go_layouts_lean(
            dwarf_elf,
            &GoLayoutEmitOptions {
                namespace: Some(layout_ns),
                bitvec: true,
                runtime_core: filters.is_empty(),
                filters,
                check_go_types: true,
                include_abi_headers: true,
            },
        )?;
        files.push(GeneratedFile {
            path: layout_path.clone(),
            contents: layout_src.into_bytes(),
            text: true,
        });
    }

    Ok(files)
}
