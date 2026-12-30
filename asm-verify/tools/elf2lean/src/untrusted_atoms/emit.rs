// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Fine-grained `AtomSep.ObjLink` Lean 4 atom & export emitter (`[OUTSIDE TCB]`).
//!
//! Emits each [`CodeAtomIr`], [`DataAtomIr`], and [`ExportDefIr`] as its own standalone
//! `@[expose] def` declaration—never monolithic whole-`.o` blobs—so downstream specifications
//! and proofs depend solely on the individual functions, `.rodata` items, and `.bss` globals
//! they actually reference.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::trusted_common::{Arch, lean_string_lit};
use crate::trusted_extractor::doc_safe;
use crate::untrusted_atoms::extract::strip_section_prefix;
use crate::untrusted_atoms::{
    AtomBundle, AtomIdIr, DataKindIr, RelocSiteIr, TargetRefIr, cxx_demangle,
};

/// Default byte threshold above which atom contents use a companion `.bin` file + `include_bytes%`.
pub const DEFAULT_INLINE_BYTES_THRESHOLD: usize = 64;

/// Maximum number of `RelocSite` entries emitted directly inside a single `[...]` literal.
/// Larger relocation lists are split into `<= RELOC_CHUNK_SIZE` `@[expose] def` helper chunks
/// combined via `List.flatten` so Lean's kernel does not hit excessive memory consumption on
/// multi-thousand-relocation data tables.
pub const RELOC_CHUNK_SIZE: usize = 256;

/// Byte length above which an `include_bytes%` declaration emits an explicit `maxHeartbeats`
/// override so compiling many 4 KiB auxiliary chunks in LCNF does not hit the default 200,000 cap.
pub const INCLUDE_BYTES_HEARTBEAT_THRESHOLD: usize = 65_536;

/// Compute an explicit `maxHeartbeats` value for an `include_bytes%` slice of `len` bytes, or
/// `None` when the default heartbeat budget suffices (`len <= 64 KiB`).
pub(crate) fn include_bytes_heartbeats(len: usize) -> Option<u64> {
    if len <= INCLUDE_BYTES_HEARTBEAT_THRESHOLD {
        return None;
    }
    let chunks = (len as u64).div_ceil(4096);
    Some((chunks * 16_384).max(400_000))
}

/// Configuration for [`emit_atoms_module`].
#[derive(Clone, Debug)]
pub struct EmitAtomsOptions {
    /// Leading license header lines (default: Google LLC Apache 2.0 block comment).
    pub license_header: Vec<String>,
    /// Human-readable module title for the `/-! ... -/` module docstring.
    pub title: String,
    /// Provenance `(key, value)` lines recorded in the module docstring.
    pub provenance: Vec<(String, String)>,
    /// Optional Lean namespace wrapping emitted declarations.
    pub namespace: Option<String>,
    /// Optional sibling `.bin` file name (relative to the `.lean` file's directory) for
    /// `include_bytes%` slices on atoms larger than `inline_bytes_threshold`.
    pub bin_file_name: Option<String>,
    /// Maximum atom byte length emitted inline as `[0x..#8, ...]` when `bin_file_name` is set.
    pub inline_bytes_threshold: usize,
}

impl Default for EmitAtomsOptions {
    fn default() -> Self {
        Self {
            license_header: default_apache_header_lines(),
            title: "Extracted AtomSep.ObjLink Atoms".to_string(),
            provenance: Vec::new(),
            namespace: None,
            bin_file_name: None,
            inline_bytes_threshold: DEFAULT_INLINE_BYTES_THRESHOLD,
        }
    }
}

/// Generated Lean module source and optional companion `.bin` payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AtomsEmission {
    pub lean_src: String,
    /// `Some(bytes)` when at least one atom used `include_bytes%` against `bin_file_name`.
    pub bin_bytes: Option<Vec<u8>>,
}

/// Emit standalone `AtomSep.ObjLink` `AtomId`, `CodeAtom`, `ObjDataAtom`, and `ExportDef`
/// declarations for `bundle`.
pub fn emit_atoms_module(opts: &EmitAtomsOptions, bundle: &AtomBundle) -> AtomsEmission {
    let mut id_expr_map: BTreeMap<AtomIdIr, String> = BTreeMap::new();
    for c in &bundle.code {
        id_expr_map.insert(c.id.clone(), format!("{}AtomId", c.ident));
    }
    for d in &bundle.data {
        id_expr_map.insert(d.id.clone(), format!("{}AtomId", d.ident));
    }

    let mut primary_export_by_atom: BTreeMap<&AtomIdIr, (u64, &str)> = BTreeMap::new();
    for e in &bundle.exports {
        primary_export_by_atom
            .entry(&e.atom)
            .and_modify(|cur| {
                if e.offset < cur.0 {
                    *cur = (e.offset, e.name.as_str());
                }
            })
            .or_insert((e.offset, e.name.as_str()));
    }

    let arch = bundle.arch;
    let obj_link_ns = match arch {
        Arch::AArch64 => "AtomSep.ObjLink",
        Arch::X86_64 => "X86.ObjLink",
    };
    let obj_unit_import = match arch {
        Arch::AArch64 => "ProofLib.Arm64.Core.ObjUnit",
        Arch::X86_64 => "ProofLib.X86.Object.Atoms",
    };

    let mut body = String::new();
    let mut bin_buf: Vec<u8> = Vec::new();
    let mut used_include_bytes = false;

    for c in &bundle.code {
        let _ = writeln!(
            body,
            "@[expose] def {}AtomId : {obj_link_ns}.AtomId := {}",
            c.ident,
            render_raw_atom_id(&c.id)
        );
    }
    for d in &bundle.data {
        let _ = writeln!(
            body,
            "@[expose] def {}AtomId : {obj_link_ns}.AtomId := {}",
            d.ident,
            render_raw_atom_id(&d.id)
        );
    }
    if !bundle.code.is_empty() || !bundle.data.is_empty() {
        body.push('\n');
    }

    for c in &bundle.code {
        let reloc_chunks =
            emit_reloc_chunks(&mut body, arch, obj_link_ns, &c.ident, &c.relocs, &id_expr_map);
        let bytes_expr = render_atom_bytes(
            &c.bytes,
            opts.bin_file_name.as_deref(),
            opts.inline_bytes_threshold,
            &mut bin_buf,
            &mut used_include_bytes,
        );
        if opts.bin_file_name.is_some()
            && let Some(hb) = include_bytes_heartbeats(c.bytes.len())
        {
            let _ = writeln!(body, "set_option maxHeartbeats {hb} in");
        }
        if let Some(sig) = cpp_signature_for_atom(
            &c.debug_name,
            primary_export_by_atom.get(&c.id).map(|(_, name)| *name),
        ) {
            let _ = writeln!(body, "{}", render_cpp_doc_comment(&sig));
        }
        let _ = writeln!(body, "@[expose] def {}Atom : {obj_link_ns}.CodeAtom :=", c.ident);
        let _ = writeln!(body, "  {{ id := {}AtomId", c.ident);
        let _ = writeln!(body, "    debugName := {}", lean_string_lit(&c.debug_name));
        let _ = writeln!(body, "    align := {}", c.align);
        let _ = writeln!(body, "    bytes := {bytes_expr}");
        render_reloc_field(&mut body, arch, &c.relocs, &reloc_chunks, &id_expr_map);
        let _ = writeln!(body, "  }}\n");
    }

    for d in &bundle.data {
        let reloc_chunks =
            emit_reloc_chunks(&mut body, arch, obj_link_ns, &d.ident, &d.relocs, &id_expr_map);
        let bytes_expr = if d.kind == DataKindIr::Bss || d.bytes.is_empty() {
            "[]".to_string()
        } else {
            render_atom_bytes(
                &d.bytes,
                opts.bin_file_name.as_deref(),
                opts.inline_bytes_threshold,
                &mut bin_buf,
                &mut used_include_bytes,
            )
        };
        if d.kind != DataKindIr::Bss
            && opts.bin_file_name.is_some()
            && let Some(hb) = include_bytes_heartbeats(d.bytes.len())
        {
            let _ = writeln!(body, "set_option maxHeartbeats {hb} in");
        }
        if let Some(sig) = cpp_signature_for_atom(
            &d.debug_name,
            primary_export_by_atom.get(&d.id).map(|(_, name)| *name),
        ) {
            let _ = writeln!(body, "{}", render_cpp_doc_comment(&sig));
        }
        let _ = writeln!(
            body,
            "@[expose] def {}Atom : {obj_link_ns}.ObjDataAtom :=",
            d.ident
        );
        let _ = writeln!(body, "  {{ id := {}AtomId", d.ident);
        let _ = writeln!(body, "    debugName := {}", lean_string_lit(&d.debug_name));
        let _ = writeln!(body, "    kind := {}", d.kind.lean_name());
        let _ = writeln!(body, "    align := {}", d.align);
        let _ = writeln!(body, "    size := {}", d.size);
        let _ = writeln!(body, "    bytes := {bytes_expr}");
        render_reloc_field(&mut body, arch, &d.relocs, &reloc_chunks, &id_expr_map);
        let _ = writeln!(body, "  }}\n");
    }

    for e in &bundle.exports {
        let atom_ref = id_expr_map
            .get(&e.atom)
            .cloned()
            .unwrap_or_else(|| render_raw_atom_id(&e.atom));
        if let Some(sig) = cxx_demangle::demangle_cpp_full(&e.name) {
            let _ = writeln!(body, "{}", render_cpp_doc_comment(&sig));
        }
        let _ = writeln!(
            body,
            "@[expose] def {}Export : {obj_link_ns}.ExportDef :=",
            e.ident
        );
        let _ = writeln!(
            body,
            "  {{ name := {}, atom := {atom_ref}, offset := {}, weak := {} }}\n",
            lean_string_lit(&e.name),
            e.offset,
            e.weak
        );
    }

    let title = if arch == Arch::X86_64 && (opts.title == "Extracted AtomSep.ObjLink Atoms" || opts.title == "Extracted Carbon.ObjLink Atoms") {
        "Extracted X86.ObjLink Atoms"
    } else {
        opts.title.as_str()
    };
    let mut out = String::with_capacity(body.len() + 512);
    render_module_preamble_for_arch(
        &mut out,
        arch,
        &opts.license_header,
        title,
        &opts.provenance,
        &[obj_unit_import],
        used_include_bytes,
        opts.namespace.as_deref(),
    );
    out.push_str(&body);
    if let Some(ns) = opts.namespace.as_deref().filter(|s| !s.is_empty()) {
        let _ = writeln!(out, "end {ns}");
    }
    out.push_str("end\n");

    AtomsEmission {
        lean_src: out,
        bin_bytes: used_include_bytes.then_some(bin_buf),
    }
}

pub(crate) fn default_apache_header_lines() -> Vec<String> {
    vec![
        "Copyright 2026 Google LLC".into(),
        String::new(),
        "All code is licensed under the Apache License, Version 2.0 (the \"Apache 2.0\"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0".into(),
        String::new(),
        "Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an \"AS IS\" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and".into(),
        "limitations under the License.".into(),
    ]
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn render_module_preamble_for_arch(
    out: &mut String,
    arch: Arch,
    license_header: &[String],
    title: &str,
    provenance: &[(String, String)],
    imports: &[&str],
    include_bytes_import: bool,
    namespace: Option<&str>,
) {
    let hdr = if license_header.is_empty() {
        default_apache_header_lines()
    } else {
        license_header.to_vec()
    };
    out.push_str("/-\n");
    for line in &hdr {
        if line.is_empty() {
            out.push('\n');
        } else {
            let _ = writeln!(out, "{}", doc_safe(line));
        }
    }
    out.push_str("-/\n\nmodule\n\n");
    for imp in imports {
        let _ = writeln!(out, "public import {imp}");
    }
    if include_bytes_import {
        let inc_mod = match arch {
            Arch::AArch64 => "Arm64.Trusted.Surface.IncludeBytes",
            Arch::X86_64 => "AsmCore.Surface.IncludeBytes",
        };
        let _ = writeln!(out, "public import {inc_mod}");
    }
    out.push_str("\n/-!\n");
    let _ = writeln!(out, "# {}", doc_safe(title));
    if !provenance.is_empty() {
        out.push('\n');
        for (k, v) in provenance {
            let _ = writeln!(out, "- **{}**: {}", doc_safe(k), doc_safe(v));
        }
    }
    // Disable LCNF closed-term extraction on generated atom/placement modules: these files define
    // large proof-only constant tables (`CodeAtom`, `ObjDataAtom`, placement tries) that are not
    // executed at runtime, and closed-term hoisting creates tens of thousands of `_closed_*` C
    // initializers while increasing LCNF compile time, generated `.c` size, and peak RSS.
    out.push_str(
        "-/\n\npublic section\n\nset_option autoImplicit false\nset_option maxRecDepth 200000\nset_option compiler.extract_closed false\n\n",
    );
    if let Some(ns) = namespace.filter(|s| !s.is_empty()) {
        let _ = writeln!(out, "namespace {ns}\n");
    }
}

pub(crate) fn render_raw_atom_id(id: &AtomIdIr) -> String {
    format!("⟨{}, {}⟩", lean_string_lit(&id.unit), id.idx)
}

pub(crate) fn render_atom_id_ref(
    id: &AtomIdIr,
    id_expr_map: &BTreeMap<AtomIdIr, String>,
) -> String {
    id_expr_map
        .get(id)
        .cloned()
        .unwrap_or_else(|| render_raw_atom_id(id))
}

pub(crate) fn render_target_ref(
    target: &TargetRefIr,
    id_expr_map: &BTreeMap<AtomIdIr, String>,
) -> String {
    match target {
        TargetRefIr::Atom { id, sec_off } => {
            format!(".atom {} {sec_off}", render_atom_id_ref(id, id_expr_map))
        }
        TargetRefIr::Sym { name, weak } => {
            format!(".sym {} {weak}", lean_string_lit(name))
        }
    }
}

pub(crate) fn render_int_lit(z: i64) -> String {
    if z >= 0 {
        z.to_string()
    } else {
        format!("({z})")
    }
}

pub(crate) fn render_inline_bytes(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "[]".to_string();
    }
    let mut out = String::from("[");
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            if i % 16 == 0 {
                out.push_str(",\n      ");
            } else {
                out.push_str(", ");
            }
        }
        let _ = write!(out, "0x{b:02x}#8");
    }
    out.push(']');
    out
}

fn render_atom_bytes(
    bytes: &[u8],
    bin_file_name: Option<&str>,
    inline_threshold: usize,
    bin_buf: &mut Vec<u8>,
    used_include_bytes: &mut bool,
) -> String {
    if bytes.is_empty() {
        return "[]".to_string();
    }
    if let Some(bin_name) = bin_file_name
        && bytes.len() > inline_threshold
    {
        let off = bin_buf.len();
        bin_buf.extend_from_slice(bytes);
        *used_include_bytes = true;
        return format!("include_bytes% {} {off} {}", lean_string_lit(bin_name), bytes.len());
    }
    render_inline_bytes(bytes)
}

/// Render a `List.flatten [...]` expression combining `chunk_names`, recursively grouping into
/// batches of at most `max_group` items so no single `[...]` literal exceeds `max_group` entries.
pub(crate) fn render_list_flatten_expr(
    chunk_names: &[String],
    max_group: usize,
    indent: &str,
) -> String {
    assert!(!chunk_names.is_empty());
    let mut cur: Vec<String> = chunk_names.to_vec();
    while cur.len() > max_group {
        let mut next = Vec::with_capacity(cur.len().div_ceil(max_group));
        for group in cur.chunks(max_group) {
            next.push(format!("List.flatten [{}]", group.join(", ")));
        }
        cur = next;
    }
    let mut out = String::from("List.flatten [\n");
    for (i, item) in cur.iter().enumerate() {
        let comma = if i + 1 < cur.len() { "," } else { "" };
        let _ = writeln!(out, "{indent}  {item}{comma}");
    }
    let _ = write!(out, "{indent}]");
    out
}

fn render_reloc_entries(
    out: &mut String,
    arch: Arch,
    relocs: &[RelocSiteIr],
    id_expr_map: &BTreeMap<AtomIdIr, String>,
    entry_indent: &str,
) {
    for (i, r) in relocs.iter().enumerate() {
        let comma = if i + 1 < relocs.len() { "," } else { "" };
        let kind_expr = match arch {
            Arch::AArch64 => r.kind.lean_name().to_string(),
            Arch::X86_64 => format!("X86.Obj.RelocKind{}", r.kind.lean_name()),
        };
        let _ = writeln!(
            out,
            "{entry_indent}{{ offset := 0x{:x}, kind := {kind_expr}, target := {}, addend := {} }}{comma}",
            r.offset,
            render_target_ref(&r.target, id_expr_map),
            render_int_lit(r.addend)
        );
    }
}

fn emit_reloc_chunks(
    out: &mut String,
    arch: Arch,
    obj_link_ns: &str,
    ident: &str,
    relocs: &[RelocSiteIr],
    id_expr_map: &BTreeMap<AtomIdIr, String>,
) -> Vec<String> {
    if relocs.len() <= RELOC_CHUNK_SIZE {
        return Vec::new();
    }
    let mut names = Vec::with_capacity(relocs.len().div_ceil(RELOC_CHUNK_SIZE));
    for (chunk_idx, chunk) in relocs.chunks(RELOC_CHUNK_SIZE).enumerate() {
        let chunk_name = format!("_{ident}_relocs_chunk_{chunk_idx}");
        let _ = writeln!(
            out,
            "@[expose] def {chunk_name} : List {obj_link_ns}.RelocSite := ["
        );
        render_reloc_entries(out, arch, chunk, id_expr_map, "  ");
        out.push_str("]\n\n");
        names.push(chunk_name);
    }
    names
}

fn render_reloc_field(
    out: &mut String,
    arch: Arch,
    relocs: &[RelocSiteIr],
    chunk_names: &[String],
    id_expr_map: &BTreeMap<AtomIdIr, String>,
) {
    if !chunk_names.is_empty() {
        let expr = render_list_flatten_expr(chunk_names, RELOC_CHUNK_SIZE, "    ");
        let _ = writeln!(out, "    relocs := {expr}");
        return;
    }
    render_reloc_list(out, arch, relocs, id_expr_map);
}

fn render_reloc_list(
    out: &mut String,
    arch: Arch,
    relocs: &[RelocSiteIr],
    id_expr_map: &BTreeMap<AtomIdIr, String>,
) {
    if relocs.is_empty() {
        out.push_str("    relocs := []");
        return;
    }
    out.push_str("    relocs := [\n");
    render_reloc_entries(out, arch, relocs, id_expr_map, "      ");
    out.push_str("    ]");
}

fn cpp_signature_for_atom(debug_name: &str, primary_export: Option<&str>) -> Option<String> {
    if let Some(exp_name) = primary_export
        && let Some(sig) = cxx_demangle::demangle_cpp_full(exp_name)
    {
        return Some(sig);
    }
    if let Some(rest) = strip_section_prefix(debug_name)
        && let Some(sig) = cxx_demangle::demangle_cpp_full(rest)
    {
        return Some(sig);
    }
    if let Some(rest) = debug_name.strip_prefix("COMMON.")
        && let Some(sig) = cxx_demangle::demangle_cpp_full(rest)
    {
        return Some(sig);
    }
    cxx_demangle::demangle_cpp_full(debug_name)
}

pub(crate) fn render_cpp_doc_comment(sig: &str) -> String {
    let safe = doc_safe(&sig.replace(['\n', '\r'], " "));
    if safe.contains('`') {
        format!("/-- C++: {safe} -/")
    } else {
        format!("/-- C++: `{safe}` -/")
    }
}
