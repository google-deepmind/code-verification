// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Go Runtime Layout Extraction & `.go.type` Cross-Checking (`untrusted_dwarf::go_layout`) — `[OUTSIDE TCB]`.
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (untrusted layout advisor and consistency checker for Go
//!   binaries; emitted offset constants are proof helpers and never enter the trusted computing
//!   base).
//! - Provides:
//!   1. Preset core Go runtime/ABI struct selection (`--go-runtime-core`).
//!   2. Canonical Go ABI header layouts (`GoSliceHeader`, `GoStringHeader`, `GoIfaceHeader`,
//!      `GoEfaceHeader`).
//!   3. `.go.type` `abi.Type` / `abi.StructType` descriptor parsing and DWARF cross-checking
//!      (`--check-go-types`).
//!   4. Lean 4 module & offset emission (`Nat` and `--bitvec` `BitVec 64` forms) via
//!      [`render_go_layout_lean`] and [`emit_go_layouts_lean`].

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use anyhow::{Context, Result, bail};
use object::{Object, ObjectSection, ObjectSymbol, SymbolSection};

use super::cli::{lean_ident, select_layouts};
use super::{DwarfMember, DwarfObject, DwarfTypeLayout, GO_KIND_STRUCT, read_elf_dwarf};

/// Core Go runtime and ABI structs selected by `--go-runtime-core`.
///
/// Includes both `runtime.itab` and `internal/abi.ITab` to cover older and newer Go toolchains.
pub const GO_RUNTIME_CORE_TYPES: &[&str] = &[
    "runtime.g",
    "runtime.m",
    "runtime.p",
    "runtime.gobuf",
    "runtime.stack",
    "runtime.hchan",
    "runtime.sudog",
    "runtime.mspan",
    "runtime.mcache",
    "runtime.mcentral",
    "runtime.mheap",
    "runtime.moduledata",
    "runtime.slice",
    "runtime.stringStruct",
    "runtime.iface",
    "runtime.eface",
    "runtime.itab",
    "internal/abi.ITab",
    "runtime.gcControllerState",
    "runtime.workType",
];

/// Names of the four canonical Go 64-bit ABI header layouts.
pub const CANONICAL_GO_ABI_HEADER_NAMES: &[&str] = &[
    "GoSliceHeader",
    "GoStringHeader",
    "GoIfaceHeader",
    "GoEfaceHeader",
];

/// Synthetic `decl_file` tag for canonical Go ABI header layouts.
const CANONICAL_GO_ABI_DECL_FILE: &str = "<go-abi>";

/// Size in bytes of 64-bit `internal/abi.Type`.
const ABI_TYPE_SIZE: usize = 48;

/// Offset in bytes of `Fields` slice header inside 64-bit `internal/abi.StructType`
/// (`Type` 48B + `PkgPath` 8B).
const ABI_STRUCT_FIELDS_OFF: usize = 56;

/// Size in bytes of 64-bit `internal/abi.StructField` (`Name` 8B + `Typ` 8B + `Offset` 8B).
const ABI_STRUCT_FIELD_SIZE: usize = 24;

/// `abi.TFlagExtraStar` bit in `abi.Type.TFlag` (name string has a leading `*`).
const TFLAG_EXTRA_STAR: u8 = 1 << 1;

/// `abi.Name` flag bit indicating an embedded struct field.
const ABI_NAME_EMBEDDED: u8 = 1 << 3;

/// Sanity limit on the number of fields in a single `abi.StructType` descriptor.
const MAX_STRUCT_FIELDS: usize = 4096;

/// Configuration for [`emit_go_layouts_lean`].
#[derive(Clone, Debug, Default)]
pub struct GoLayoutEmitOptions {
    /// Wrap emitted Lean declarations in a `module` with Apache 2.0 header and `namespace <NS>`.
    pub namespace: Option<String>,
    /// Emit `@[expose] def off<Field> : BitVec 64 := 0x...#64` in addition to `Nat` sizes/offsets.
    pub bitvec: bool,
    /// Select the preset core Go runtime/ABI structs ([`GO_RUNTIME_CORE_TYPES`]).
    pub runtime_core: bool,
    /// Optional exact/substring filters (when empty and `!runtime_core`, selects all layouts).
    pub filters: Vec<String>,
    /// Cross-check selected DWARF struct layouts against `.go.type` descriptors; fail on mismatch.
    pub check_go_types: bool,
    /// Include canonical Go ABI header layouts (`GoSliceHeader`, `GoStringHeader`,
    /// `GoIfaceHeader`, `GoEfaceHeader`).
    pub include_abi_headers: bool,
}

/// One field parsed from a Go `.go.type` `abi.StructType` descriptor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoStructFieldDesc {
    pub name: String,
    pub offset: u64,
    pub embedded: bool,
}

/// One runtime type descriptor parsed from a Go `.go.type` section.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoRuntimeTypeDesc {
    pub name: String,
    pub size: u64,
    pub ptr_bytes: u64,
    pub align: u8,
    pub field_align: u8,
    /// Base `abi.Kind` (`Kind_ & 0x1f`).
    pub kind: u8,
    /// Struct fields when `kind == GO_KIND_STRUCT as u8`.
    pub fields: Vec<GoStructFieldDesc>,
}

/// One verified match from DWARF vs `.go.type` cross-checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoTypeCheckMatch {
    pub name: String,
    pub byte_size: u64,
    pub fields_checked: usize,
}

/// Result of cross-checking DWARF layouts against `.go.type` runtime descriptors.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GoTypeCheckReport {
    pub structs_checked: usize,
    pub fields_checked: usize,
    pub skipped_without_runtime_type: usize,
    pub verified: Vec<GoTypeCheckMatch>,
    pub mismatches: Vec<String>,
}

impl GoTypeCheckReport {
    /// Return `Ok(())` when zero mismatches were recorded, else fail with a detailed error.
    pub fn ensure_ok(&self) -> Result<()> {
        if self.mismatches.is_empty() {
            return Ok(());
        }
        let mut msg = format!(
            ".go.type cross-check failed with {} mismatch(es):",
            self.mismatches.len()
        );
        for m in &self.mismatches {
            let _ = write!(msg, "\n  - {m}");
        }
        bail!("{msg}");
    }

    /// Concise one-line summary suitable for stderr diagnostics.
    pub fn summary_line(&self) -> String {
        format!(
            ".go.type cross-check: verified {} type(s) ({} struct field(s)), skipped {} without runtime type descriptor, {} mismatch(es)",
            self.structs_checked,
            self.fields_checked,
            self.skipped_without_runtime_type,
            self.mismatches.len(),
        )
    }
}

/// Return `true` if `elf_bytes` is an ELF containing `.gopclntab` or `.go.type`.
pub fn is_go_elf(elf_bytes: &[u8]) -> bool {
    let Ok(file) = object::File::parse(elf_bytes) else {
        return false;
    };
    file.sections()
        .any(|s| matches!(s.name(), Ok(".gopclntab" | ".go.type")))
}

/// Canonical 64-bit Go ABI header layouts (`GoSliceHeader`, `GoStringHeader`,
/// `GoIfaceHeader`, `GoEfaceHeader`).
pub fn canonical_go_abi_layouts() -> Vec<DwarfTypeLayout> {
    let member = |name: &str, byte_offset: u64, byte_size: u64, c_type: &str| DwarfMember {
        name: name.to_string(),
        byte_offset,
        byte_size,
        bit_offset: None,
        bit_size: None,
        c_type: c_type.to_string(),
        aggregate: None,
        pointee: None,
        array_elem_size: None,
        array_elem_aggregate: None,
    };
    vec![
        DwarfTypeLayout {
            name: "GoSliceHeader".to_string(),
            kind: "struct".to_string(),
            byte_size: 24,
            alignment: 8,
            decl_file: CANONICAL_GO_ABI_DECL_FILE.to_string(),
            decl_line: 0,
            typedefs: Vec::new(),
            members: vec![
                member("data", 0, 8, "*uint8"),
                member("len", 8, 8, "int"),
                member("cap", 16, 8, "int"),
            ],
        },
        DwarfTypeLayout {
            name: "GoStringHeader".to_string(),
            kind: "struct".to_string(),
            byte_size: 16,
            alignment: 8,
            decl_file: CANONICAL_GO_ABI_DECL_FILE.to_string(),
            decl_line: 0,
            typedefs: Vec::new(),
            members: vec![member("data", 0, 8, "*uint8"), member("len", 8, 8, "int")],
        },
        DwarfTypeLayout {
            name: "GoIfaceHeader".to_string(),
            kind: "struct".to_string(),
            byte_size: 16,
            alignment: 8,
            decl_file: CANONICAL_GO_ABI_DECL_FILE.to_string(),
            decl_line: 0,
            typedefs: Vec::new(),
            members: vec![
                member("tab", 0, 8, "*internal/abi.ITab"),
                member("data", 8, 8, "unsafe.Pointer"),
            ],
        },
        DwarfTypeLayout {
            name: "GoEfaceHeader".to_string(),
            kind: "struct".to_string(),
            byte_size: 16,
            alignment: 8,
            decl_file: CANONICAL_GO_ABI_DECL_FILE.to_string(),
            decl_line: 0,
            typedefs: Vec::new(),
            members: vec![
                member("type", 0, 8, "*internal/abi.Type"),
                member("data", 8, 8, "unsafe.Pointer"),
            ],
        },
    ]
}

/// Insert canonical Go ABI header layouts into `layouts` without overwriting existing keys.
pub fn insert_canonical_go_abi_layouts(layouts: &mut BTreeMap<String, DwarfTypeLayout>) {
    for l in canonical_go_abi_layouts() {
        layouts.entry(l.name.clone()).or_insert(l);
    }
}

/// Select Go layouts according to `runtime_core`, `filters`, and `include_abi_headers`.
pub fn select_go_layouts<'a>(
    layouts: &'a BTreeMap<String, DwarfTypeLayout>,
    runtime_core: bool,
    filters: &[String],
    include_abi_headers: bool,
) -> Vec<&'a DwarfTypeLayout> {
    let mut out: Vec<&'a DwarfTypeLayout> = Vec::new();
    let mut seen: BTreeSet<&'a str> = BTreeSet::new();
    let mut push = |l: &'a DwarfTypeLayout| {
        if seen.insert(l.name.as_str()) {
            out.push(l);
        }
    };

    if runtime_core {
        for &core_name in GO_RUNTIME_CORE_TYPES {
            if let Some(l) = layouts.get(core_name) {
                push(l);
            }
        }
        if include_abi_headers {
            for &hdr in CANONICAL_GO_ABI_HEADER_NAMES {
                if let Some(l) = layouts.get(hdr) {
                    push(l);
                }
            }
        }
    }

    if !filters.is_empty() {
        for f in filters {
            for l in select_layouts(layouts, Some(f.as_str())) {
                push(l);
            }
        }
    } else if !runtime_core {
        for l in layouts.values() {
            push(l);
        }
    }

    out
}

fn read_u32(bytes: &[u8], off: usize, le: bool) -> Result<u32> {
    let slice: [u8; 4] = bytes
        .get(off..off + 4)
        .context("unexpected end of .go.type while reading u32")?
        .try_into()
        .unwrap();
    Ok(if le {
        u32::from_le_bytes(slice)
    } else {
        u32::from_be_bytes(slice)
    })
}

fn read_i32(bytes: &[u8], off: usize, le: bool) -> Result<i32> {
    Ok(read_u32(bytes, off, le)? as i32)
}

fn read_u64(bytes: &[u8], off: usize, le: bool) -> Result<u64> {
    let slice: [u8; 8] = bytes
        .get(off..off + 8)
        .context("unexpected end of .go.type while reading u64")?
        .try_into()
        .unwrap();
    Ok(if le {
        u64::from_le_bytes(slice)
    } else {
        u64::from_be_bytes(slice)
    })
}

/// Decode a Go `abi.Name` (`flags: u8`, ULEB128 length, UTF-8 bytes) starting at `buf`.
fn decode_abi_name(buf: &[u8]) -> Option<(String, u8)> {
    let &flags = buf.first()?;
    let mut len: usize = 0;
    let mut shift: u32 = 0;
    let mut pos = 1usize;
    loop {
        let &b = buf.get(pos)?;
        pos += 1;
        len |= usize::from(b & 0x7f) << shift;
        if (b & 0x80) == 0 {
            break;
        }
        shift += 7;
        if shift >= 28 {
            return None;
        }
    }
    let name_bytes = buf.get(pos..pos.checked_add(len)?)?;
    let name = String::from_utf8_lossy(name_bytes).into_owned();
    Some((name, flags))
}

/// Locate a slice starting at `vaddr` inside the `.go.type` buffer or any ELF section.
fn slice_at_vaddr<'a>(
    file: &'a object::File<'a>,
    gotype_vaddr: u64,
    gotype_bytes: &'a [u8],
    vaddr: u64,
) -> Option<&'a [u8]> {
    if vaddr >= gotype_vaddr {
        let rel = (vaddr - gotype_vaddr) as usize;
        if rel < gotype_bytes.len() {
            return Some(&gotype_bytes[rel..]);
        }
    }
    for sec in file.sections() {
        let base = sec.address();
        let size = sec.size();
        if size == 0 || vaddr < base || vaddr >= base.saturating_add(size) {
            continue;
        }
        let Ok(data) = sec.data() else { continue };
        let rel = (vaddr - base) as usize;
        if rel < data.len() {
            return Some(&data[rel..]);
        }
    }
    None
}

/// Locate the `.go.type` region `(base_vaddr, bytes)` in `file` (falling back to `runtime.types`
/// in `.rodata` for older Go toolchains).
pub fn find_go_type_section<'a>(file: &'a object::File<'a>) -> Result<(u64, &'a [u8])> {
    if let Some(sec) = file.section_by_name(".go.type") {
        let data = sec.data().context("failed to read `.go.type` section")?;
        return Ok((sec.address(), data));
    }
    for sym in file.symbols() {
        if sym.name().ok() == Some("runtime.types")
            && let SymbolSection::Section(si) = sym.section()
            && let Ok(sec) = file.section_by_index(si)
            && let Ok(data) = sec.data()
        {
            let base = sym.address();
            let rel = base.saturating_sub(sec.address()) as usize;
            if rel < data.len() {
                return Ok((base, &data[rel..]));
            }
        }
    }
    bail!("ELF has no `.go.type` section or `runtime.types` symbol")
}

/// Parse one Go 64-bit `abi.Type` (and `abi.StructType` fields if `kind == Struct`) at
/// `runtime_type_ref` (either an offset from `gotype_vaddr` or a virtual address in `.go.type`).
pub fn parse_go_type_at(
    file: &object::File<'_>,
    gotype_vaddr: u64,
    gotype_bytes: &[u8],
    runtime_type_ref: u64,
) -> Result<GoRuntimeTypeDesc> {
    let le = file.is_little_endian();
    let off = if runtime_type_ref >= gotype_vaddr
        && runtime_type_ref < gotype_vaddr.saturating_add(gotype_bytes.len() as u64)
    {
        (runtime_type_ref - gotype_vaddr) as usize
    } else if runtime_type_ref < gotype_bytes.len() as u64 {
        runtime_type_ref as usize
    } else {
        bail!(
            "DW_AT_go_runtime_type {runtime_type_ref:#x} is outside `.go.type` \
             (vaddr {gotype_vaddr:#x}, len {:#x})",
            gotype_bytes.len()
        );
    };
    if off + ABI_TYPE_SIZE > gotype_bytes.len() {
        bail!("truncated `abi.Type` at `.go.type`+{off:#x}");
    }

    let size = read_u64(gotype_bytes, off, le)?;
    let ptr_bytes = read_u64(gotype_bytes, off + 8, le)?;
    let tflag = gotype_bytes[off + 20];
    let align = gotype_bytes[off + 21];
    let field_align = gotype_bytes[off + 22];
    let kind_raw = gotype_bytes[off + 23];
    let kind = kind_raw & 0x1f;
    let str_off = read_i32(gotype_bytes, off + 40, le)?;

    let mut name = if str_off > 0 && (str_off as usize) < gotype_bytes.len() {
        decode_abi_name(&gotype_bytes[str_off as usize..])
            .map(|(n, _)| n)
            .unwrap_or_default()
    } else {
        String::new()
    };
    if (tflag & TFLAG_EXTRA_STAR) != 0
        && let Some(stripped) = name.strip_prefix('*')
    {
        name = stripped.to_string();
    }

    let mut fields = Vec::new();
    if u64::from(kind) == GO_KIND_STRUCT && off + ABI_STRUCT_FIELDS_OFF + 24 <= gotype_bytes.len() {
        let fields_ptr = read_u64(gotype_bytes, off + ABI_STRUCT_FIELDS_OFF, le)?;
        let fields_len = read_u64(gotype_bytes, off + ABI_STRUCT_FIELDS_OFF + 8, le)?;
        if fields_len > 0 {
            let n = usize::try_from(fields_len).context("struct field count overflows usize")?;
            if n > MAX_STRUCT_FIELDS {
                bail!("suspicious `.go.type` struct field count {n} for `{name}`");
            }
            if let Some(fslice) = slice_at_vaddr(file, gotype_vaddr, gotype_bytes, fields_ptr)
                && fslice.len() >= n * ABI_STRUCT_FIELD_SIZE
            {
                for i in 0..n {
                    let base = i * ABI_STRUCT_FIELD_SIZE;
                    let name_ptr = read_u64(fslice, base, le)?;
                    let field_off = read_u64(fslice, base + 16, le)?;
                    let (fname, fflags) = slice_at_vaddr(file, gotype_vaddr, gotype_bytes, name_ptr)
                        .and_then(decode_abi_name)
                        .unwrap_or_default();
                    fields.push(GoStructFieldDesc {
                        name: fname,
                        offset: field_off,
                        embedded: (fflags & ABI_NAME_EMBEDDED) != 0,
                    });
                }
            }
        }
    }

    Ok(GoRuntimeTypeDesc {
        name,
        size,
        ptr_bytes,
        align,
        field_align,
        kind,
        fields,
    })
}

/// Cross-check selected DWARF struct layouts against `.go.type` runtime descriptors in `elf_bytes`.
pub fn check_go_types(
    elf_bytes: &[u8],
    dw: &DwarfObject,
    selected: &[&DwarfTypeLayout],
) -> Result<GoTypeCheckReport> {
    let file = object::File::parse(elf_bytes).context("not an ELF file")?;
    let (gotype_vaddr, gotype_bytes) = find_go_type_section(&file)?;
    let mut report = GoTypeCheckReport::default();

    for &layout in selected {
        if layout.decl_file == CANONICAL_GO_ABI_DECL_FILE {
            continue;
        }
        let Some(&rt_ref) = dw.go_runtime_types.get(&layout.name) else {
            report.skipped_without_runtime_type += 1;
            continue;
        };
        if rt_ref == 0 {
            report.skipped_without_runtime_type += 1;
            continue;
        }

        let desc = match parse_go_type_at(&file, gotype_vaddr, gotype_bytes, rt_ref) {
            Ok(d) => d,
            Err(e) => {
                report
                    .mismatches
                    .push(format!("{}: failed to parse `.go.type` descriptor: {e}", layout.name));
                continue;
            }
        };

        report.structs_checked += 1;
        let mut type_ok = true;
        if desc.size != layout.byte_size {
            report.mismatches.push(format!(
                "{}: size mismatch: DWARF={:#x} ({}) vs `.go.type`={:#x} ({})",
                layout.name, layout.byte_size, layout.byte_size, desc.size, desc.size
            ));
            type_ok = false;
        }

        let mut fields_verified = 0usize;
        if u64::from(desc.kind) == GO_KIND_STRUCT && !desc.fields.is_empty() {
            for f in &desc.fields {
                if f.name.is_empty() || f.name == "_" {
                    // Blank padding fields may repeat; verify an offset match if present.
                    if layout.members.iter().any(|m| m.byte_offset == f.offset) {
                        fields_verified += 1;
                    }
                    continue;
                }
                if let Some(m) = layout.members.iter().find(|m| m.name == f.name) {
                    if m.byte_offset != f.offset {
                        report.mismatches.push(format!(
                            "{}.{}: offset mismatch: DWARF={:#x} vs `.go.type`={:#x}",
                            layout.name, f.name, m.byte_offset, f.offset
                        ));
                        type_ok = false;
                    } else {
                        fields_verified += 1;
                    }
                } else {
                    report.mismatches.push(format!(
                        "{}.{}: field present in `.go.type` at offset {:#x} is missing from DWARF",
                        layout.name, f.name, f.offset
                    ));
                    type_ok = false;
                }
            }
        }
        report.fields_checked += fields_verified;
        if type_ok {
            report.verified.push(GoTypeCheckMatch {
                name: layout.name.clone(),
                byte_size: layout.byte_size,
                fields_checked: fields_verified,
            });
        }
    }

    Ok(report)
}

fn go_namespace_for_layout(l: &DwarfTypeLayout) -> String {
    if CANONICAL_GO_ABI_HEADER_NAMES.contains(&l.name.as_str()) {
        return l.name.clone();
    }
    let tag = l.typedefs.first().cloned().unwrap_or_else(|| {
        l.name
            .split_once(' ')
            .map_or(l.name.clone(), |(_, t)| t.to_string())
    });
    format!("{}Layout", lean_ident(&tag))
}

fn emit_go_members(
    layouts: &BTreeMap<String, DwarfTypeLayout>,
    l: &DwarfTypeLayout,
    base: u64,
    prefix: &str,
    depth: usize,
    bitvec: bool,
    seen: &mut BTreeSet<String>,
    out: &mut String,
) {
    for m in &l.members {
        // Go blank fields (`_`) are unaddressable padding.
        if m.name == "_" {
            continue;
        }
        let off = base + m.byte_offset;
        let name = if m.name.is_empty() {
            prefix.to_string()
        } else if prefix.is_empty() {
            lean_ident(&m.name)
        } else {
            format!("{prefix}_{}", lean_ident(&m.name))
        };
        if !m.name.is_empty() && seen.insert(name.clone()) {
            let bits = match (m.bit_offset, m.bit_size) {
                (Some(o), Some(n)) => format!(", bits {o}..{} of the containing bytes", o + n),
                _ => String::new(),
            };
            if bitvec {
                let _ = writeln!(
                    out,
                    "@[expose] def off{name} : BitVec 64 := {off:#x}#64  -- {} ({} B{bits})",
                    m.c_type, m.byte_size
                );
                let _ = writeln!(out, "@[expose] def off{name}Nat : Nat := {off:#x}");
            } else {
                let _ = writeln!(
                    out,
                    "abbrev off{name} : Nat := {off:#x}  -- {} ({} B{bits})",
                    m.c_type, m.byte_size
                );
            }
        }
        if let Some(agg) = m.aggregate.as_ref().and_then(|a| layouts.get(a))
            && depth < 4
        {
            emit_go_members(layouts, agg, off, &name, depth + 1, bitvec, seen, out);
        }
    }
}

/// Render Lean offset definitions of `l` for Go layouts (`Nat` or `--bitvec` `BitVec 64` + `Nat`).
pub fn render_go_layout_lean(
    layouts: &BTreeMap<String, DwarfTypeLayout>,
    l: &DwarfTypeLayout,
    bitvec: bool,
) -> String {
    let ns = go_namespace_for_layout(l);
    let mut s = String::new();
    if l.decl_file == CANONICAL_GO_ABI_DECL_FILE {
        let _ = writeln!(
            s,
            "-- Canonical Go ABI layout of `{}` (size {:#x} = {} B, align {})",
            l.name, l.byte_size, l.byte_size, l.alignment
        );
    } else if l.decl_file.is_empty() {
        let _ = writeln!(
            s,
            "-- DWARF layout of `{}` (size {:#x} = {} B, align {})",
            l.name, l.byte_size, l.byte_size, l.alignment
        );
    } else {
        let _ = writeln!(
            s,
            "-- DWARF layout of `{}` ({}:{}, size {:#x} = {} B, align {})",
            l.name, l.decl_file, l.decl_line, l.byte_size, l.byte_size, l.alignment
        );
    }
    let _ = writeln!(s, "namespace {ns}");
    if bitvec {
        let _ = writeln!(s, "@[expose] def size : Nat := {:#x}", l.byte_size);
        let _ = writeln!(s, "@[expose] def sizeBV : BitVec 64 := {:#x}#64", l.byte_size);
        let _ = writeln!(s, "@[expose] def align : Nat := {:#x}", l.alignment);
    } else {
        let _ = writeln!(s, "abbrev size : Nat := {:#x}", l.byte_size);
        let _ = writeln!(s, "abbrev align : Nat := {:#x}", l.alignment);
    }
    let mut seen = BTreeSet::new();
    emit_go_members(layouts, l, 0, "", 0, bitvec, &mut seen, &mut s);
    let _ = writeln!(s, "end {ns}");
    s
}

/// Wrap rendered Lean layout namespaces in a standalone Lean 4 `module` with Apache 2.0 header
/// and `namespace <ns> ... end <ns>`.
pub fn wrap_lean_module(body: &str, namespace: &str, title: &str) -> String {
    let mut out = String::new();
    out.push_str(
        "/-\n\
Copyright 2026 Google LLC\n\
\n\
All code is licensed under the Apache License, Version 2.0 (the \"Apache 2.0\"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0\n\
\n\
Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an \"AS IS\" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and\n\
limitations under the License.\n\
-/\n\
\n\
module\n\
\n\
/-!\n",
    );
    let _ = writeln!(out, "# {title}");
    out.push_str(
        "-/\n\
\n\
public section\n\
\n\
set_option autoImplicit false\n\n",
    );
    let ns = namespace.trim();
    if !ns.is_empty() {
        let _ = writeln!(out, "namespace {ns}\n");
    }
    out.push_str(body);
    if !body.ends_with('\n') {
        out.push('\n');
    }
    if !ns.is_empty() {
        let _ = writeln!(out, "\nend {ns}");
    }
    out.push_str("\nend\n");
    out
}

/// Extract Go runtime/ABI struct layouts from `elf_bytes` and emit them as Lean 4 definitions
/// (optionally cross-checked against `.go.type` and wrapped in a `module` + `namespace`).
pub fn emit_go_layouts_lean(elf_bytes: &[u8], opts: &GoLayoutEmitOptions) -> Result<String> {
    let dw = read_elf_dwarf(elf_bytes)?;
    let mut layouts = dw.layouts.clone();
    let include_headers = opts.include_abi_headers || opts.runtime_core;
    if include_headers {
        insert_canonical_go_abi_layouts(&mut layouts);
    }
    let sel = select_go_layouts(&layouts, opts.runtime_core, &opts.filters, include_headers);
    if sel.is_empty() {
        bail!(
            "no Go DWARF layout matches (input has {} layouts)",
            layouts.len()
        );
    }
    if opts.check_go_types {
        let report = check_go_types(elf_bytes, &dw, &sel)?;
        report.ensure_ok()?;
    }

    let mut body = String::new();
    for (i, l) in sel.iter().enumerate() {
        if i > 0 {
            body.push('\n');
        }
        body.push_str(&render_go_layout_lean(&layouts, l, opts.bitvec));
    }

    match opts.namespace.as_deref().filter(|s| !s.trim().is_empty()) {
        Some(ns) => Ok(wrap_lean_module(
            &body,
            ns,
            "Go Runtime & ABI Layouts (Generated by `elf2lean layout --go`)",
        )),
        None => Ok(body),
    }
}
