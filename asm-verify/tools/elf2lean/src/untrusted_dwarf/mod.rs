// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! DWARF Reader for Relocatable AArch64 Objects (`untrusted_dwarf`) — `[OUTSIDE TCB]`.
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (read-only advisor: DWARF never reaches a trusted `Obj`
//!   definition; it only serves the `layout` subcommand. A bug here can only produce a wrong
//!   *hint*).
//! - **Purpose:** Reads `.debug_info` / `.debug_line` / `.debug_loc(lists)` / `.debug_ranges`
//!   of one relocatable ELF object with `gimli`, applying its `.rela.debug_*` relocations
//!   (addresses in an allocated section `S` become the synthetic address `(S << 32) + offset`, so
//!   every function's PCs stay section-relative), and extracts:
//!   1. function signatures (`DW_TAG_subprogram` + `DW_TAG_formal_parameter`: names, types,
//!      sizes, entry locations, optimized-out parameters),
//!   2. struct/union layouts (`DW_TAG_member`: byte/bit offsets and sizes, nested aggregates),
//!   3. function-relative line tables with inlined-call chains (`DW_TAG_inlined_subroutine`),
//!   4. variable location lists (`DW_AT_location`, `.debug_loc` / `.debug_loclists`).
//!
//! # Key Types & Functions
//! - [`read_elf_dwarf`] → [`DwarfObject`] ([`FoundFunction`]s + layouts keyed by name).
//! - [`reachable_layouts`]: layouts referenced by a set of functions.
//! - Submodules: [`cli`] (`layout` subcommand), [`go_layout`] (Go runtime/ABI layouts &
//!   `.go.type` cross-checking), [`zlib`] (self-contained RFC 1950/1951 section decompressor).
//!
//! # When to Read This File
//! - Read this file when a DWARF construct is rendered wrongly (types, locations, bitfields).

pub mod cli;
pub mod go_layout;
#[cfg(test)]
mod tests;
pub mod zlib;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use anyhow::{Context, Result, anyhow};
use gimli::{AttributeValue, DwAt, DwTag, Reader, constants as dw};
use object::{Object, ObjectSection, ObjectSymbol, RelocationTarget, SectionIndex, SymbolSection};

pub use crate::untrusted_index::{
    DwarfFunctionInfo, DwarfLineEntry, DwarfMember, DwarfParam, DwarfTypeLayout, DwarfVarLocation,
    DwarfVariable,
};

/// Go-specific DWARF attribute: `abi.Kind` / `reflect.Kind` byte (`DW_FORM_data1`).
pub const DW_AT_GO_KIND: DwAt = DwAt(0x2900);
/// Go-specific DWARF attribute: map key type DIE reference (`DW_FORM_ref_addr`).
pub const DW_AT_GO_KEY: DwAt = DwAt(0x2901);
/// Go-specific DWARF attribute: slice/channel/map element type DIE reference (`DW_FORM_ref_addr`).
pub const DW_AT_GO_ELEM: DwAt = DwAt(0x2902);
/// Go-specific DWARF attribute: embedded struct field flag (`DW_FORM_flag`).
pub const DW_AT_GO_EMBEDDED_FIELD: DwAt = DwAt(0x2903);
/// Go-specific DWARF attribute: `.go.type` runtime type descriptor offset/address (`DW_FORM_addr`).
pub const DW_AT_GO_RUNTIME_TYPE: DwAt = DwAt(0x2904);

/// Go `abi.Kind` values used for type recognition and fallback sizing.
pub const GO_KIND_CHAN: u64 = 18;
pub const GO_KIND_FUNC: u64 = 19;
pub const GO_KIND_INTERFACE: u64 = 20;
pub const GO_KIND_MAP: u64 = 21;
pub const GO_KIND_PTR: u64 = 22;
pub const GO_KIND_SLICE: u64 = 23;
pub const GO_KIND_STRING: u64 = 24;
pub const GO_KIND_STRUCT: u64 = 25;
pub const GO_KIND_UNSAFE_POINTER: u64 = 26;

/// Synthetic address of `offset` in allocated ELF section `sec` (`sec >= 1`, so never 0).
fn synth(sec: usize, offset: u64) -> u64 {
    ((sec as u64) << 32) | (offset & 0xffff_ffff)
}

fn synth_section(addr: u64) -> usize {
    (addr >> 32) as usize
}

/// Relocated values of one debug section, keyed by the offset of the relocated field.
#[derive(Clone, Debug, Default)]
struct RelocMap(Rc<HashMap<usize, u64>>);

impl gimli::read::Relocate<usize> for RelocMap {
    fn relocate_address(&self, offset: usize, value: u64) -> gimli::Result<u64> {
        Ok(self.0.get(&offset).copied().unwrap_or(value))
    }

    fn relocate_offset(&self, offset: usize, value: usize) -> gimli::Result<usize> {
        Ok(self.0.get(&offset).map_or(value, |v| *v as usize))
    }
}

type Slice<'a> = gimli::EndianSlice<'a, gimli::RunTimeEndian>;
type R<'a> = gimli::RelocateReader<Slice<'a>, RelocMap>;

/// A function found in DWARF, located by its ELF section and offset.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoundFunction {
    /// Name of the ELF section holding the function (e.g. `.text.sum_list`).
    pub section: String,
    /// Offset of the function's entry in `section`.
    pub section_offset: u64,
    /// Size of the function's first range in bytes.
    pub size: u64,
    /// Raw (mangled) name of the `STT_FUNC` symbol at that address or the DWARF
    /// `DW_AT_linkage_name` / `DW_AT_MIPS_linkage_name`, if any.
    pub symbol: Option<String>,
    pub info: DwarfFunctionInfo,
}

/// Everything extracted from one object's DWARF.
#[derive(Clone, Debug, Default)]
pub struct DwarfObject {
    pub functions: Vec<FoundFunction>,
    /// Struct/union/class layouts keyed by [`DwarfTypeLayout::name`].
    pub layouts: BTreeMap<String, DwarfTypeLayout>,
    /// Every source file named by a line table (headers included), deduplicated.
    pub files: BTreeSet<String>,
    /// Non-zero `DW_AT_go_runtime_type` offsets/addresses keyed by [`DwarfTypeLayout::name`].
    pub go_runtime_types: BTreeMap<String, u64>,
}

impl DwarfObject {
    /// Merge `other` into `self` (first definition of a layout key wins).
    pub fn merge(&mut self, other: DwarfObject) {
        self.functions.extend(other.functions);
        for (k, v) in other.layouts {
            self.layouts.entry(k).or_insert(v);
        }
        self.files.extend(other.files);
        for (k, v) in other.go_runtime_types {
            self.go_runtime_types.entry(k).or_insert(v);
        }
    }

    /// Find a function by its qualified DWARF name (e.g. `Derived::get`) or its linkage / ELF
    /// symbol name (e.g. `_ZNK7Derived3getEv`).
    pub fn find_function(&self, name: &str) -> Option<&FoundFunction> {
        self.functions
            .iter()
            .find(|f| f.info.name == name || f.symbol.as_deref() == Some(name))
    }
}

fn is_alloc(sec: &object::Section<'_, '_>) -> bool {
    match sec.flags() {
        object::SectionFlags::Elf { sh_flags, .. } => (sh_flags.0 & object::elf::SHF_ALLOC.0) != 0,
        _ => false,
    }
}

/// Read the DWARF of the ELF object or binary `elf` (empty result if it has none).
pub fn read_elf_dwarf(elf: &[u8]) -> Result<DwarfObject> {
    let file = object::File::parse(elf).context("not an object file")?;
    let endian = if file.is_little_endian() {
        gimli::RunTimeEndian::Little
    } else {
        gimli::RunTimeEndian::Big
    };
    // Section data (decompressed if `SHF_COMPRESSED` or `.zdebug_*`) and relocations of every
    // `.debug_*` / `.zdebug_*` section.
    let mut data: HashMap<String, (Cow<'_, [u8]>, RelocMap)> = HashMap::new();
    for sec in file.sections() {
        let Ok(raw_name) = sec.name() else { continue };
        let canonical_name: Cow<'_, str> = if raw_name.starts_with(".debug_") {
            Cow::Borrowed(raw_name)
        } else if let Some(rest) = raw_name.strip_prefix(".zdebug_") {
            Cow::Owned(format!(".debug_{rest}"))
        } else {
            continue;
        };
        if raw_name.starts_with(".zdebug_") && data.contains_key(canonical_name.as_ref()) {
            continue;
        }
        let bytes = zlib::decompress_elf_section(&sec)
            .with_context(|| format!("failed to read/decompress DWARF section `{raw_name}`"))?;
        let mut relocs = HashMap::new();
        for (off, rel) in sec.relocations() {
            let (target_sec, sym_value) = match rel.target() {
                RelocationTarget::Symbol(si) => {
                    let Ok(sym) = file.symbol_by_index(si) else {
                        continue;
                    };
                    match sym.section() {
                        SymbolSection::Section(s) => (Some(s), sym.address()),
                        _ => (None, sym.address()),
                    }
                }
                RelocationTarget::Section(s) => (Some(s), 0),
                _ => continue,
            };
            let base = match target_sec.and_then(|s| file.section_by_index(s).ok()) {
                Some(t) if is_alloc(&t) => synth(t.index().0, sym_value),
                _ => sym_value,
            };
            let mut value = base.wrapping_add(rel.addend() as u64);
            if rel.has_implicit_addend() {
                let o = off as usize;
                let n = (rel.size() / 8) as usize;
                if let Some(b) = bytes.get(o..o + n) {
                    let mut buf = [0u8; 8];
                    buf[..n].copy_from_slice(b);
                    value = value.wrapping_add(u64::from_le_bytes(buf));
                }
            }
            relocs.insert(off as usize, value);
        }
        data.insert(canonical_name.into_owned(), (bytes, RelocMap(Rc::new(relocs))));
    }
    if !data.contains_key(".debug_info") {
        return Ok(DwarfObject::default());
    }
    let dwarf = gimli::Dwarf::load(|id| -> gimli::Result<R<'_>> {
        let (bytes, rel) = data
            .get(id.name())
            .map(|(b, r)| (b.as_ref(), r.clone()))
            .unwrap_or((&[][..], RelocMap::default()));
        Ok(gimli::RelocateReader::new(
            gimli::EndianSlice::new(bytes, endian),
            rel,
        ))
    })
    .map_err(|e| anyhow!("cannot load DWARF: {e}"))?;

    // Function symbols by (section index, offset).
    let mut func_syms: HashMap<(usize, u64), String> = HashMap::new();
    for sym in file.symbols() {
        if sym.kind() != object::SymbolKind::Text {
            continue;
        }
        if let (SymbolSection::Section(s), Ok(name)) = (sym.section(), sym.name()) {
            func_syms
                .entry((s.0, sym.address()))
                .or_insert_with(|| name.to_string());
        }
    }
    let section_name = |idx: usize| -> String {
        file.section_by_index(SectionIndex(idx))
            .ok()
            .and_then(|s| s.name().ok().map(str::to_string))
            .unwrap_or_default()
    };

    // Parse all compilation units upfront so cross-CU `DW_FORM_ref_addr` (`DebugInfoRef`)
    // attributes resolve cleanly before extracting layouts and functions.
    let ctx = DwarfCtx::new(&dwarf)?;
    let mut out = DwarfObject::default();
    for u in &ctx.units {
        out.files.extend(u.files.values().cloned());
    }
    ctx.collect_layouts(&mut out.layouts, &mut out.go_runtime_types);
    for cu_idx in 0..ctx.units.len() {
        for f in ctx.collect_functions(cu_idx) {
            let sec = synth_section(f.low);
            let sec_off = f.low & 0xffff_ffff;
            let elf_sym = func_syms.get(&(sec, sec_off)).cloned();
            let symbol = if f.is_clone {
                elf_sym.or(f.linkage_name)
            } else {
                f.linkage_name.or(elf_sym)
            };
            out.functions.push(FoundFunction {
                section: section_name(sec),
                section_offset: sec_off,
                size: f.high.saturating_sub(f.low),
                symbol,
                info: f.info,
            });
        }
    }
    Ok(out)
}

/// One DIE of a unit, flattened (attributes cloned, tree as parent/children indices).
struct Die<Rd: Reader> {
    tag: DwTag,
    parent: Option<usize>,
    children: Vec<usize>,
    attrs: Vec<(DwAt, AttributeValue<Rd>)>,
}

/// A subprogram with code: synthetic `[low, high)` (first range) and its DWARF view.
struct FnFound {
    low: u64,
    high: u64,
    linkage_name: Option<String>,
    is_clone: bool,
    info: DwarfFunctionInfo,
}

/// Inlined subroutine instance within a function (for line-row chains).
struct Inlined {
    ranges: Vec<(u64, u64)>,
    depth: usize,
    text: String,
}

/// Cross-CU handle to a DIE (`(unit_index, die_index)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct DieRef {
    cu: usize,
    die: usize,
}

/// One parsed compilation unit, ready for intra- and cross-CU DIE lookups.
struct ParsedUnit<Rd: Reader<Offset = usize>> {
    unit: gimli::Unit<Rd>,
    dies: Vec<Die<Rd>>,
    by_off: HashMap<usize, usize>,
    language: String,
    is_c: bool,
    is_go: bool,
    /// File index → path (as numbered by `DW_AT_decl_file` / line rows).
    files: BTreeMap<u64, String>,
    /// Line rows `(synthetic address, file index, line)`, sorted by address.
    rows: Vec<(u64, u64, u64)>,
}

/// Multi-CU DWARF context supporting both unit-local (`UnitRef`) and cross-CU
/// (`DebugInfoRef` / `DW_FORM_ref_addr`) DIE references.
struct DwarfCtx<'d, Rd: Reader<Offset = usize>> {
    dwarf: &'d gimli::Dwarf<Rd>,
    units: Vec<ParsedUnit<Rd>>,
    /// Global `.debug_info` byte offset (`cu_header_offset + unit_offset`) → [`DieRef`].
    by_debug_info_off: HashMap<usize, DieRef>,
}

const MAX_DEPTH: usize = 12;

impl<'d, Rd: Reader<Offset = usize>> DwarfCtx<'d, Rd> {
    fn new(dwarf: &'d gimli::Dwarf<Rd>) -> Result<Self> {
        let mut units_vec: Vec<ParsedUnit<Rd>> = Vec::new();
        let mut by_debug_info_off: HashMap<usize, DieRef> = HashMap::new();
        let mut iter = dwarf.units();
        while let Some(header) = iter
            .next()
            .map_err(|e| anyhow!("DWARF unit header: {e}"))?
        {
            let header_off = header.offset().to_debug_info_offset(&header).map(|o| o.0);
            let unit = dwarf.unit(header).map_err(|e| anyhow!("DWARF unit: {e}"))?;
            let cu_idx = units_vec.len();
            let mut dies: Vec<Die<Rd>> = Vec::new();
            let mut by_off = HashMap::new();
            let mut stack: Vec<usize> = Vec::new();
            let mut cursor = unit.entries();
            while let Some(entry) = cursor
                .next_dfs()
                .map_err(|e| anyhow!("DWARF DIEs: {e}"))?
            {
                let depth = entry.depth();
                stack.truncate(depth.max(0) as usize);
                let parent = stack.last().copied();
                let idx = dies.len();
                let attrs = entry
                    .attrs()
                    .iter()
                    .map(|a| (a.name(), a.value()))
                    .collect();
                dies.push(Die {
                    tag: entry.tag(),
                    parent,
                    children: Vec::new(),
                    attrs,
                });
                if let Some(p) = parent {
                    dies[p].children.push(idx);
                }
                let unit_off = entry.offset().0;
                by_off.insert(unit_off, idx);
                if let Some(base) = header_off {
                    by_debug_info_off.insert(
                        base + unit_off,
                        DieRef {
                            cu: cu_idx,
                            die: idx,
                        },
                    );
                }
                stack.push(idx);
            }

            let mut language = String::new();
            let mut is_go = false;
            let mut is_c = true;
            if let Some(AttributeValue::Language(l)) = dies
                .first()
                .and_then(|d| d.attrs.iter().find(|(n, _)| *n == dw::DW_AT_language))
                .map(|(_, v)| v.clone())
            {
                let s = l.static_string().unwrap_or("DW_LANG_unknown");
                language = s.trim_start_matches("DW_LANG_").to_string();
                is_go = matches!(l, dw::DW_LANG_Go);
                is_c = !is_go
                    && !matches!(l, dw::DW_LANG_Rust)
                    && !language.starts_with("C_plus_plus");
            }

            let mut files = BTreeMap::new();
            let mut rows_vec = Vec::new();
            if let Some(program) = unit.line_program.clone() {
                let header = program.header().clone();
                let n = header.file_names().len() as u64;
                let first = if header.version() >= 5 { 0 } else { 1 };
                for i in first..first + n {
                    if let Some(f) = header.file(i) {
                        files.insert(i, render_unit_file(dwarf, &unit, &header, f));
                    }
                }
                let mut rows = program.rows();
                while let Some((_, row)) = rows
                    .next_row()
                    .map_err(|e| anyhow!("DWARF line rows: {e}"))?
                {
                    if row.end_sequence() {
                        continue;
                    }
                    if let Some(line) = row.line() {
                        rows_vec.push((row.address(), row.file_index(), line.get()));
                    }
                }
                rows_vec.sort_by_key(|r| r.0);
            }

            units_vec.push(ParsedUnit {
                unit,
                dies,
                by_off,
                language,
                is_c,
                is_go,
                files,
                rows: rows_vec,
            });
        }

        Ok(Self {
            dwarf,
            units: units_vec,
            by_debug_info_off,
        })
    }

    fn die(&self, r: DieRef) -> &Die<Rd> {
        &self.units[r.cu].dies[r.die]
    }

    fn string(&self, cu: usize, v: AttributeValue<Rd>) -> Option<String> {
        let r = self.dwarf.attr_string(&self.units[cu].unit, v).ok()?;
        r.to_string_lossy().ok().map(|s| s.into_owned())
    }

    fn attr(&self, r: DieRef, at: DwAt) -> Option<AttributeValue<Rd>> {
        self.die(r)
            .attrs
            .iter()
            .find(|(n, _)| *n == at)
            .map(|(_, v)| v.clone())
    }

    /// Resolve a `UnitRef` (relative to `cu`) or `DebugInfoRef` (cross-CU `.debug_info` offset).
    fn resolve_ref(&self, cu: usize, v: AttributeValue<Rd>) -> Option<DieRef> {
        match v {
            AttributeValue::UnitRef(o) => self.units[cu]
                .by_off
                .get(&o.0)
                .map(|&die| DieRef { cu, die }),
            AttributeValue::DebugInfoRef(o) => self.by_debug_info_off.get(&o.0).copied(),
            _ => None,
        }
    }

    /// Target DIE of a reference attribute (intra-CU or cross-CU `DW_FORM_ref_addr`).
    fn ref_attr(&self, r: DieRef, at: DwAt) -> Option<DieRef> {
        self.resolve_ref(r.cu, self.attr(r, at)?)
    }

    /// `at` on `r`, else on its `DW_AT_abstract_origin` / `DW_AT_specification` chain.
    /// Returns `(owning_cu, attr_value)` so unit-relative values resolve in the owning CU.
    fn attr_follow(&self, r: DieRef, at: DwAt) -> Option<(usize, AttributeValue<Rd>)> {
        let mut cur = r;
        for _ in 0..4 {
            if let Some(v) = self.attr(cur, at) {
                return Some((cur.cu, v));
            }
            cur = self
                .ref_attr(cur, dw::DW_AT_abstract_origin)
                .or_else(|| self.ref_attr(cur, dw::DW_AT_specification))?;
        }
        None
    }

    /// Follow `DW_AT_abstract_origin` / `DW_AT_specification` to the originating declaration DIE
    /// (needed for out-of-line C++ member definitions whose lexical scope is the enclosing class).
    fn decl_die(&self, mut r: DieRef) -> DieRef {
        for _ in 0..4 {
            match self
                .ref_attr(r, dw::DW_AT_abstract_origin)
                .or_else(|| self.ref_attr(r, dw::DW_AT_specification))
            {
                Some(next) => r = next,
                None => break,
            }
        }
        r
    }

    fn name(&self, r: DieRef) -> Option<String> {
        let (cu, v) = self.attr_follow(r, dw::DW_AT_name)?;
        self.string(cu, v)
    }

    fn linkage_name(&self, r: DieRef) -> Option<String> {
        let (cu, v) = self
            .attr_follow(r, dw::DW_AT_linkage_name)
            .or_else(|| self.attr_follow(r, dw::DW_AT_MIPS_linkage_name))?;
        self.string(cu, v).filter(|s| !s.is_empty())
    }

    fn udata(&self, r: DieRef, at: DwAt) -> Option<u64> {
        self.attr_follow(r, at).and_then(|(_, v)| v.udata_value())
    }

    fn go_kind(&self, r: DieRef) -> Option<u64> {
        self.udata(r, DW_AT_GO_KIND)
    }

    /// Non-zero `DW_AT_go_runtime_type` offset/address if present on `r`.
    fn go_runtime_type(&self, r: DieRef) -> Option<u64> {
        let (_, v) = self.attr_follow(r, DW_AT_GO_RUNTIME_TYPE)?;
        let addr = match v {
            AttributeValue::Addr(a) => Some(a),
            other => other.udata_value(),
        }?;
        (addr != 0).then_some(addr)
    }

    fn decl(&self, r: DieRef) -> (String, u64) {
        let file = match self.attr_follow(r, dw::DW_AT_decl_file) {
            Some((cu, AttributeValue::FileIndex(i))) => {
                self.units[cu].files.get(&i).cloned().unwrap_or_default()
            }
            Some((cu, v)) => v
                .udata_value()
                .and_then(|i| self.units[cu].files.get(&i).cloned())
                .unwrap_or_default(),
            None => String::new(),
        };
        (file, self.udata(r, dw::DW_AT_decl_line).unwrap_or(0))
    }

    fn type_of(&self, r: DieRef) -> Option<DieRef> {
        let (cu, v) = self.attr_follow(r, dw::DW_AT_type)?;
        self.resolve_ref(cu, v)
    }

    fn ref_attr_follow(&self, r: DieRef, at: DwAt) -> Option<DieRef> {
        let (cu, v) = self.attr_follow(r, at)?;
        self.resolve_ref(cu, v)
    }

    /// C++ / Rust: `a::b::Name` from enclosing namespace/struct/class/union DIEs.
    /// C and Go keep names verbatim (Go names already include their package prefix).
    fn qualified(&self, r: DieRef, name: &str) -> String {
        if self.units[r.cu].is_c || self.units[r.cu].is_go {
            return name.to_string();
        }
        let mut parts = vec![name.to_string()];
        let mut cur = self.die(r).parent;
        while let Some(p) = cur {
            let pr = DieRef { cu: r.cu, die: p };
            let tag = self.die(pr).tag;
            if (tag == dw::DW_TAG_namespace
                || tag == dw::DW_TAG_structure_type
                || tag == dw::DW_TAG_class_type
                || tag == dw::DW_TAG_union_type)
                && let Some(n) = self.name(pr)
            {
                parts.push(n);
            }
            cur = self.die(pr).parent;
        }
        parts.reverse();
        parts.join("::")
    }

    /// Layout key of an aggregate DIE (`struct foo`, `union <anon@f.c:3>`, Rust/Go path).
    fn aggregate_key(&self, r: DieRef) -> String {
        let kind = match self.die(r).tag {
            dw::DW_TAG_union_type => "union",
            dw::DW_TAG_class_type => "class",
            dw::DW_TAG_enumeration_type => "enum",
            _ => "struct",
        };
        match self.name(r) {
            Some(n) if self.units[r.cu].is_c => format!("{kind} {n}"),
            Some(n) => self.qualified(r, &n),
            None => {
                if self.go_kind(r) == Some(GO_KIND_SLICE)
                    && let Some(elem) = self.ref_attr_follow(r, DW_AT_GO_ELEM)
                {
                    return format!("[]{}", self.type_name(Some(elem), 1));
                }
                if self.go_kind(r) == Some(GO_KIND_STRING) {
                    return "string".into();
                }
                let (f, l) = self.decl(r);
                let base = f.rsplit('/').next().unwrap_or(&f).to_string();
                format!("{kind} <anon@{base}:{l}>")
            }
        }
    }

    fn is_aggregate(tag: DwTag) -> bool {
        matches!(
            tag,
            dw::DW_TAG_structure_type | dw::DW_TAG_union_type | dw::DW_TAG_class_type
        )
    }

    /// Strip typedefs and cv-qualifiers.
    fn strip(&self, mut r: DieRef) -> DieRef {
        for _ in 0..MAX_DEPTH {
            match self.die(r).tag {
                dw::DW_TAG_typedef
                | dw::DW_TAG_const_type
                | dw::DW_TAG_volatile_type
                | dw::DW_TAG_restrict_type
                | dw::DW_TAG_atomic_type => match self.type_of(r) {
                    Some(t) => r = t,
                    None => return r,
                },
                _ => return r,
            }
        }
        r
    }

    /// Layout key of the aggregate type `ty` resolves to (through typedefs / cv).
    fn aggregate_of(&self, ty: DieRef) -> Option<String> {
        let s = self.strip(ty);
        Self::is_aggregate(self.die(s).tag).then(|| self.aggregate_key(s))
    }

    /// Layout key of the aggregate a pointer type `ty` points to.
    fn pointee_of(&self, ty: DieRef) -> Option<String> {
        let s = self.strip(ty);
        if !matches!(
            self.die(s).tag,
            dw::DW_TAG_pointer_type | dw::DW_TAG_reference_type | dw::DW_TAG_rvalue_reference_type
        ) {
            return None;
        }
        self.aggregate_of(self.type_of(s)?)
    }

    /// Render a type as C, Rust, or Go (from its DWARF names and Go-specific attributes).
    fn type_name(&self, ty: Option<DieRef>, depth: usize) -> String {
        let Some(r) = ty else {
            return "void".into();
        };
        if depth > MAX_DEPTH {
            return "...".into();
        }
        let die = self.die(r);
        let inner = || self.type_name(self.type_of(r), depth + 1);
        match die.tag {
            dw::DW_TAG_base_type | dw::DW_TAG_unspecified_type => {
                self.name(r).unwrap_or_else(|| "?".into())
            }
            dw::DW_TAG_typedef => {
                if let Some(n) = self.name(r) {
                    return n;
                }
                match self.go_kind(r) {
                    Some(GO_KIND_CHAN) => {
                        let elem = self.ref_attr_follow(r, DW_AT_GO_ELEM);
                        format!("chan {}", self.type_name(elem, depth + 1))
                    }
                    Some(GO_KIND_MAP) => {
                        let key = self.ref_attr_follow(r, DW_AT_GO_KEY);
                        let elem = self.ref_attr_follow(r, DW_AT_GO_ELEM);
                        format!(
                            "map[{}]{}",
                            self.type_name(key, depth + 1),
                            self.type_name(elem, depth + 1)
                        )
                    }
                    Some(GO_KIND_INTERFACE) => "interface {}".into(),
                    _ => "?".into(),
                }
            }
            t if Self::is_aggregate(t) || t == dw::DW_TAG_enumeration_type => {
                self.aggregate_key(r)
            }
            dw::DW_TAG_const_type => format!("const {}", inner()),
            dw::DW_TAG_volatile_type => format!("volatile {}", inner()),
            dw::DW_TAG_atomic_type => format!("_Atomic {}", inner()),
            dw::DW_TAG_restrict_type => format!("{} restrict", inner()),
            dw::DW_TAG_pointer_type
            | dw::DW_TAG_reference_type
            | dw::DW_TAG_rvalue_reference_type => {
                if let Some(n) = self.name(r) {
                    return n;
                }
                let sigil = match die.tag {
                    dw::DW_TAG_reference_type => "&",
                    dw::DW_TAG_rvalue_reference_type => "&&",
                    _ => "*",
                };
                match self.type_of(r) {
                    Some(t)
                        if die.tag == dw::DW_TAG_pointer_type
                            && self.die(t).tag == dw::DW_TAG_subroutine_type =>
                    {
                        self.fn_type_name(t, depth + 1, "(*)")
                    }
                    t => format!("{} {sigil}", self.type_name(t, depth + 1)),
                }
            }
            dw::DW_TAG_array_type => {
                let mut dims = String::new();
                for &c in &die.children {
                    let cr = DieRef { cu: r.cu, die: c };
                    if self.die(cr).tag != dw::DW_TAG_subrange_type {
                        continue;
                    }
                    match self.array_count(cr) {
                        Some(n) => dims.push_str(&format!("[{n}]")),
                        None => dims.push_str("[]"),
                    }
                }
                format!("{}{dims}", inner())
            }
            dw::DW_TAG_subroutine_type => self.fn_type_name(r, depth, ""),
            _ => self.name(r).unwrap_or_else(|| format!("<{}>", die.tag)),
        }
    }

    fn fn_type_name(&self, r: DieRef, depth: usize, declarator: &str) -> String {
        let args: Vec<String> = self
            .die(r)
            .children
            .iter()
            .filter_map(|&c| {
                let cr = DieRef { cu: r.cu, die: c };
                (self.die(cr).tag == dw::DW_TAG_formal_parameter)
                    .then(|| self.type_name(self.type_of(cr), depth + 1))
            })
            .collect();
        format!(
            "{} {declarator}({})",
            self.type_name(self.type_of(r), depth + 1),
            args.join(", ")
        )
    }

    fn array_count(&self, subrange: DieRef) -> Option<u64> {
        if let Some(n) = self.udata(subrange, dw::DW_AT_count) {
            return Some(n);
        }
        let ub = self.attr(subrange, dw::DW_AT_upper_bound)?;
        let ub = ub
            .udata_value()
            .or_else(|| ub.sdata_value().map(|s| s as u64))?;
        // An upper bound of -1 encodes a flexible array member.
        (ub != u64::MAX)
            .then(|| ub + 1 - self.udata(subrange, dw::DW_AT_lower_bound).unwrap_or(0))
    }

    fn type_size(&self, ty: Option<DieRef>, depth: usize) -> Option<u64> {
        let r = ty?;
        if depth > MAX_DEPTH {
            return None;
        }
        if let Some(n) = self.udata(r, dw::DW_AT_byte_size) {
            return Some(n);
        }
        let by_tag = match self.die(r).tag {
            dw::DW_TAG_pointer_type
            | dw::DW_TAG_reference_type
            | dw::DW_TAG_rvalue_reference_type => Some(8),
            dw::DW_TAG_array_type => {
                let mut n = self.type_size(self.type_of(r), depth + 1)?;
                for &c in &self.die(r).children {
                    let cr = DieRef { cu: r.cu, die: c };
                    if self.die(cr).tag == dw::DW_TAG_subrange_type {
                        n = n.saturating_mul(self.array_count(cr).unwrap_or(0));
                    }
                }
                Some(n)
            }
            dw::DW_TAG_typedef
            | dw::DW_TAG_const_type
            | dw::DW_TAG_volatile_type
            | dw::DW_TAG_restrict_type
            | dw::DW_TAG_atomic_type => self.type_size(self.type_of(r), depth + 1),
            _ => None,
        };
        if by_tag.is_some() {
            return by_tag;
        }
        match self.go_kind(r) {
            Some(GO_KIND_SLICE) => Some(24),
            Some(GO_KIND_STRING | GO_KIND_INTERFACE) => Some(16),
            Some(GO_KIND_CHAN | GO_KIND_MAP | GO_KIND_PTR | GO_KIND_FUNC | GO_KIND_UNSAFE_POINTER) => {
                Some(8)
            }
            _ => None,
        }
    }

    fn type_align(&self, ty: Option<DieRef>, depth: usize) -> u64 {
        let Some(r) = ty else { return 1 };
        if depth > MAX_DEPTH {
            return 1;
        }
        if let Some(a) = self.udata(r, dw::DW_AT_alignment) {
            return a.max(1);
        }
        let s = self.strip(r);
        if s != r {
            return self.type_align(Some(s), depth + 1);
        }
        match self.die(s).tag {
            t if Self::is_aggregate(t) => self
                .die(s)
                .children
                .iter()
                .filter_map(|&c| {
                    let cr = DieRef { cu: s.cu, die: c };
                    matches!(
                        self.die(cr).tag,
                        dw::DW_TAG_member | dw::DW_TAG_inheritance
                    )
                    .then(|| self.type_align(self.type_of(cr), depth + 1))
                })
                .max()
                .unwrap_or(1),
            dw::DW_TAG_array_type => self.type_align(self.type_of(s), depth + 1),
            _ => self.type_size(Some(s), depth + 1).unwrap_or(1).clamp(1, 16),
        }
    }

    fn collect_layouts(
        &self,
        out: &mut BTreeMap<String, DwarfTypeLayout>,
        go_runtime_types: &mut BTreeMap<String, u64>,
    ) {
        let mut typedefs: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (cu_idx, u) in self.units.iter().enumerate() {
            for (i, d) in u.dies.iter().enumerate() {
                let r = DieRef { cu: cu_idx, die: i };
                if d.tag == dw::DW_TAG_typedef
                    && let (Some(n), Some(t)) = (self.name(r), self.type_of(r))
                    && let Some(k) = self.aggregate_of(t)
                {
                    let q = self.qualified(r, &n);
                    if q != k {
                        typedefs.entry(k.clone()).or_default().push(q);
                    }
                    if let Some(rt) = self.go_runtime_type(r) {
                        go_runtime_types.entry(k).or_insert(rt);
                    }
                }
            }
        }
        for (cu_idx, u) in self.units.iter().enumerate() {
            for (i, d) in u.dies.iter().enumerate() {
                let r = DieRef { cu: cu_idx, die: i };
                if !Self::is_aggregate(d.tag) || self.attr(r, dw::DW_AT_declaration).is_some() {
                    continue;
                }
                let Some(byte_size) = self.udata(r, dw::DW_AT_byte_size) else {
                    continue;
                };
                let key = self.aggregate_key(r);
                if let Some(rt) = self.go_runtime_type(r) {
                    go_runtime_types.insert(key.clone(), rt);
                }
                if out.contains_key(&key) {
                    continue;
                }
                let (decl_file, decl_line) = self.decl(r);
                let mut tds = typedefs.get(&key).cloned().unwrap_or_default();
                tds.sort();
                tds.dedup();
                out.insert(
                    key.clone(),
                    DwarfTypeLayout {
                        name: key,
                        kind: match d.tag {
                            dw::DW_TAG_union_type => "union".into(),
                            dw::DW_TAG_class_type => "class".into(),
                            _ => "struct".into(),
                        },
                        byte_size,
                        alignment: self.type_align(Some(r), 0),
                        decl_file,
                        decl_line,
                        typedefs: tds,
                        members: self.members(r),
                    },
                );
            }
        }
    }

    fn members(&self, agg: DieRef) -> Vec<DwarfMember> {
        let mut out = Vec::new();
        let enc = self.units[agg.cu].unit.encoding();
        for &c in &self.die(agg).children {
            let cr = DieRef { cu: agg.cu, die: c };
            if self.die(cr).tag == dw::DW_TAG_inheritance {
                // Virtual base offsets are resolved at runtime through the vtable; skip them
                // cleanly rather than fabricating a static byte offset.
                let is_virtual = match self.attr(cr, dw::DW_AT_virtuality) {
                    Some(AttributeValue::Virtuality(v)) => v != dw::DW_VIRTUALITY_none,
                    Some(v) => v
                        .udata_value()
                        .is_some_and(|n| n != u64::from(dw::DW_VIRTUALITY_none.0)),
                    None => false,
                };
                if is_virtual {
                    continue;
                }
                let byte_offset = match self.attr(cr, dw::DW_AT_data_member_location) {
                    None => 0,
                    Some(AttributeValue::Exprloc(e)) => {
                        let Some(off) = plus_uconst(e, enc) else {
                            continue;
                        };
                        off
                    }
                    Some(v) => {
                        let Some(off) = v.udata_value() else {
                            continue;
                        };
                        off
                    }
                };
                let ty = self.type_of(cr);
                let base_type = self.type_name(ty, 0);
                out.push(DwarfMember {
                    name: format!("base::{base_type}"),
                    byte_offset,
                    byte_size: self.type_size(ty, 0).unwrap_or(0),
                    bit_offset: None,
                    bit_size: None,
                    c_type: base_type,
                    aggregate: ty.and_then(|t| self.aggregate_of(t)),
                    pointee: None,
                    array_elem_size: None,
                    array_elem_aggregate: None,
                });
                continue;
            }
            if self.die(cr).tag != dw::DW_TAG_member || self.attr(cr, dw::DW_AT_external).is_some()
            {
                continue;
            }
            let ty = self.type_of(cr);
            let type_size = self.type_size(ty, 0).unwrap_or(0);
            let loc = match self.attr(cr, dw::DW_AT_data_member_location) {
                Some(AttributeValue::Exprloc(e)) => plus_uconst(e, enc),
                Some(v) => v.udata_value(),
                None => None,
            };
            let bit_size = self.udata(cr, dw::DW_AT_bit_size);
            let (byte_offset, byte_size, bit_offset) = match bit_size {
                Some(bits) => {
                    // DWARF 4+: `DW_AT_data_bit_offset` from the start of the aggregate;
                    // DWARF 2/3: `DW_AT_bit_offset` counted from the MSB of the storage unit.
                    let abs = if let Some(dbo) = self.udata(cr, dw::DW_AT_data_bit_offset) {
                        dbo
                    } else {
                        let storage = self.udata(cr, dw::DW_AT_byte_size).unwrap_or(type_size);
                        let msb = self.udata(cr, dw::DW_AT_bit_offset).unwrap_or(0);
                        loc.unwrap_or(0) * 8 + (storage * 8).saturating_sub(msb + bits)
                    };
                    let bo = abs % 8;
                    (abs / 8, (bo + bits).div_ceil(8), Some(bo))
                }
                None => (loc.unwrap_or(0), type_size, None),
            };
            let stripped = ty.map(|t| self.strip(t));
            let (array_elem_size, array_elem_aggregate) = match stripped {
                Some(s) if self.die(s).tag == dw::DW_TAG_array_type => {
                    let elem = self.type_of(s);
                    (
                        self.type_size(elem, 0),
                        elem.and_then(|e| self.aggregate_of(e)),
                    )
                }
                Some(s) if self.go_kind(s) == Some(GO_KIND_SLICE) => {
                    let elem = self.ref_attr_follow(s, DW_AT_GO_ELEM);
                    (
                        self.type_size(elem, 0),
                        elem.and_then(|e| self.aggregate_of(e)),
                    )
                }
                _ => (None, None),
            };
            out.push(DwarfMember {
                name: self.name(cr).unwrap_or_default(),
                byte_offset,
                byte_size,
                bit_offset,
                bit_size,
                c_type: self.type_name(ty, 0),
                aggregate: ty.and_then(|t| self.aggregate_of(t)),
                pointee: ty.and_then(|t| self.pointee_of(t)),
                array_elem_size,
                array_elem_aggregate,
            });
        }
        out
    }

    /// Synthetic `[low, high)` ranges of a DIE with code.
    fn ranges(&self, r: DieRef) -> Vec<(u64, u64)> {
        let unit = &self.units[r.cu].unit;
        let mut out = Vec::new();
        if let Some(lo) = self.attr(r, dw::DW_AT_low_pc)
            && let Ok(Some(low)) = self.dwarf.attr_address(unit, lo)
        {
            let high = match self.attr(r, dw::DW_AT_high_pc) {
                Some(AttributeValue::Udata(n)) => Some(low + n),
                Some(v) => self.dwarf.attr_address(unit, v).ok().flatten(),
                None => None,
            };
            if let Some(h) = high {
                out.push((low, h));
            }
        }
        if let Some(rv) = self.attr(r, dw::DW_AT_ranges)
            && let Ok(Some(mut it)) = self.dwarf.attr_ranges(unit, rv)
        {
            while let Ok(Some(range)) = it.next() {
                if range.end > range.begin {
                    out.push((range.begin, range.end));
                }
            }
        }
        out
    }

    /// Location list of a variable as function-relative ranges within `[low, high)`.
    fn locations(
        &self,
        r: DieRef,
        low: u64,
        high: u64,
        frame_base: &str,
    ) -> Option<Vec<DwarfVarLocation>> {
        let v = self.attr(r, dw::DW_AT_location)?;
        let unit = &self.units[r.cu].unit;
        let enc = unit.encoding();
        let mut out = Vec::new();
        if let AttributeValue::Exprloc(e) = &v {
            out.push(DwarfVarLocation {
                start: 0,
                end: high - low,
                location: render_expr(e.clone(), enc, frame_base),
            });
            return Some(out);
        }
        let mut it = self.dwarf.attr_locations(unit, v).ok()??;
        while let Ok(Some(entry)) = it.next() {
            let (b, e) = (entry.range.begin, entry.range.end);
            if synth_section(b) != synth_section(low) || e <= low || b >= high {
                continue;
            }
            out.push(DwarfVarLocation {
                start: b.max(low) - low,
                end: e.min(high) - low,
                location: render_expr(entry.data, enc, frame_base),
            });
        }
        Some(out)
    }

    fn collect_functions(&self, cu_idx: usize) -> Vec<FnFound> {
        let mut out = Vec::new();
        for (i, d) in self.units[cu_idx].dies.iter().enumerate() {
            if d.tag != dw::DW_TAG_subprogram {
                continue;
            }
            let r = DieRef { cu: cu_idx, die: i };
            let ranges = self.ranges(r);
            let Some(&(low, high)) = ranges.iter().min_by_key(|r| r.0) else {
                continue;
            };
            out.push(FnFound {
                low,
                high,
                linkage_name: self.linkage_name(r),
                is_clone: self.attr(r, dw::DW_AT_abstract_origin).is_some(),
                info: self.function_info(r, low, high),
            });
        }
        out
    }

    fn frame_base(&self, r: DieRef) -> String {
        match self.attr(r, dw::DW_AT_frame_base) {
            Some(AttributeValue::Exprloc(e)) => {
                render_expr(e, self.units[r.cu].unit.encoding(), "fb")
            }
            _ => "fb".into(),
        }
    }

    fn function_info(&self, f: DieRef, low: u64, high: u64) -> DwarfFunctionInfo {
        let (decl_file, decl_line) = self.decl(f);
        let fb = self.frame_base(f);
        let mut params = Vec::new();
        let mut variables = Vec::new();
        let mut inlined: Vec<Inlined> = Vec::new();
        for &c in &self.die(f).children {
            let cr = DieRef { cu: f.cu, die: c };
            if self.die(cr).tag != dw::DW_TAG_formal_parameter {
                continue;
            }
            let ty = self.type_of(cr);
            let locs = self.locations(cr, low, high, &fb);
            let entry_location = locs.as_ref().and_then(|ls| {
                ls.iter()
                    .find(|l| l.start == 0 && l.end > 0)
                    .map(|l| l.location.clone())
            });
            params.push(DwarfParam {
                name: self.name(cr).unwrap_or_default(),
                c_type: self.type_name(ty, 0),
                byte_size: self.type_size(ty, 0),
                entry_location,
                optimized_out: locs.as_ref().is_none_or(Vec::is_empty),
                pointee: ty.and_then(|t| self.pointee_of(t)),
            });
        }
        self.walk_scope(f, low, high, &fb, "", 0, &mut variables, &mut inlined);
        let name = self
            .name(f)
            .map(|n| self.qualified(self.decl_die(f), &n))
            .unwrap_or_default();
        DwarfFunctionInfo {
            name,
            decl_file,
            decl_line,
            return_type: self.type_name(self.type_of(f), 0),
            params,
            external: self.attr_follow(f, dw::DW_AT_external).is_some(),
            language: self.units[f.cu].language.clone(),
            lines: self.line_rows(f.cu, low, high, &inlined),
            variables,
            exact: false,
        }
    }

    /// Collect variables of a scope (function, lexical block, inlined subroutine).
    #[allow(clippy::too_many_arguments)]
    fn walk_scope(
        &self,
        scope: DieRef,
        low: u64,
        high: u64,
        fb: &str,
        inlined_from: &str,
        depth: usize,
        vars: &mut Vec<DwarfVariable>,
        inlined: &mut Vec<Inlined>,
    ) {
        if depth > MAX_DEPTH {
            return;
        }
        for &c in &self.die(scope).children {
            let cr = DieRef {
                cu: scope.cu,
                die: c,
            };
            match self.die(cr).tag {
                dw::DW_TAG_formal_parameter | dw::DW_TAG_variable => {
                    let Some(locations) = self.locations(cr, low, high, fb) else {
                        continue;
                    };
                    if locations.is_empty() {
                        continue;
                    }
                    let kind = if self.die(cr).tag == dw::DW_TAG_formal_parameter {
                        "param"
                    } else {
                        "local"
                    };
                    vars.push(DwarfVariable {
                        name: self.name(cr).unwrap_or_default(),
                        c_type: self.type_name(self.type_of(cr), 0),
                        kind: kind.into(),
                        inlined_from: inlined_from.to_string(),
                        locations,
                    });
                }
                dw::DW_TAG_lexical_block => {
                    self.walk_scope(cr, low, high, fb, inlined_from, depth + 1, vars, inlined);
                }
                dw::DW_TAG_inlined_subroutine => {
                    let callee = self
                        .name(cr)
                        .map(|n| self.qualified(self.decl_die(cr), &n))
                        .unwrap_or_else(|| "?".into());
                    let files = &self.units[cr.cu].files;
                    let call_file = match self.attr(cr, dw::DW_AT_call_file) {
                        Some(AttributeValue::FileIndex(i)) => files.get(&i).cloned(),
                        Some(v) => v.udata_value().and_then(|i| files.get(&i).cloned()),
                        None => None,
                    }
                    .unwrap_or_default();
                    let call_line = self.udata(cr, dw::DW_AT_call_line).unwrap_or(0);
                    inlined.push(Inlined {
                        ranges: self.ranges(cr),
                        depth,
                        text: format!("{callee} ({call_file}:{call_line})"),
                    });
                    self.walk_scope(cr, low, high, fb, &callee, depth + 1, vars, inlined);
                }
                _ => {}
            }
        }
    }

    fn line_rows(
        &self,
        cu: usize,
        low: u64,
        high: u64,
        inlined: &[Inlined],
    ) -> Vec<DwarfLineEntry> {
        let u = &self.units[cu];
        let start = u.rows.partition_point(|r| r.0 < low);
        let mut out: Vec<DwarfLineEntry> = Vec::new();
        for &(addr, file, line) in u.rows[start..].iter().take_while(|r| r.0 < high) {
            let offset = addr - low;
            let mut chain: Vec<&Inlined> = inlined
                .iter()
                .filter(|i| i.ranges.iter().any(|&(b, e)| b <= addr && addr < e))
                .collect();
            chain.sort_by_key(|i| std::cmp::Reverse(i.depth));
            let entry = DwarfLineEntry {
                offset,
                file: u.files.get(&file).cloned().unwrap_or_default(),
                line,
                inlined: chain.iter().map(|i| i.text.clone()).collect(),
            };
            // Keep the last row at an address (the one that applies to the instruction).
            match out.last_mut() {
                Some(last) if last.offset == offset => *last = entry,
                Some(last)
                    if last.file == entry.file
                        && last.line == entry.line
                        && last.inlined == entry.inlined => {}
                _ => out.push(entry),
            }
        }
        out
    }
}

fn render_unit_file<Rd: Reader<Offset = usize>>(
    dwarf: &gimli::Dwarf<Rd>,
    unit: &gimli::Unit<Rd>,
    header: &gimli::LineProgramHeader<Rd>,
    file: &gimli::FileEntry<Rd>,
) -> String {
    let attr_str = |v: AttributeValue<Rd>| -> Option<String> {
        dwarf
            .attr_string(unit, v)
            .ok()?
            .to_string_lossy()
            .ok()
            .map(|s| s.into_owned())
    };
    let name = attr_str(file.path_name()).unwrap_or_default();
    if name.starts_with('/') {
        return name;
    }
    let mut dir = file
        .directory(header)
        .and_then(attr_str)
        .unwrap_or_default();
    if !dir.starts_with('/')
        && let Some(cd) = unit
            .comp_dir
            .as_ref()
            .and_then(|c| c.to_string_lossy().ok())
    {
        dir = join_path(&cd, &dir);
    }
    join_path(&dir, &name)
}

/// Join `dir` and `name` (absolute `name` wins) and lexically drop `.` / resolve `..`.
fn join_path(dir: &str, name: &str) -> String {
    let joined = if name.starts_with('/') || dir.is_empty() {
        name.to_string()
    } else if name.is_empty() {
        dir.to_string()
    } else {
        format!("{dir}/{name}")
    };
    let mut parts: Vec<&str> = Vec::new();
    for c in joined.split('/') {
        match c {
            "" | "." => {}
            ".." if parts.last().is_some_and(|p| *p != "..") => {
                parts.pop();
            }
            _ => parts.push(c),
        }
    }
    let body = parts.join("/");
    if joined.starts_with('/') {
        format!("/{body}")
    } else {
        body
    }
}

/// `DW_OP_plus_uconst N` (old-style `DW_AT_data_member_location`) → `N`.
fn plus_uconst<Rd: Reader>(e: gimli::Expression<Rd>, enc: gimli::Encoding) -> Option<u64> {
    let mut ops = e.operations(enc);
    let val = match ops.next().ok()?? {
        gimli::Operation::PlusConstant { value } => value,
        gimli::Operation::UnsignedConstant { value } => value,
        _ => return None,
    };
    match ops.next() {
        Ok(None) => Some(val),
        _ => None,
    }
}

/// AArch64 DWARF register name (`x0`..`x30`, `sp`, `v0`..`v31`).
pub fn dwarf_reg_name(r: u16) -> String {
    match r {
        0..=30 => format!("x{r}"),
        31 => "sp".into(),
        64..=95 => format!("v{}", r - 64),
        _ => format!("r{r}"),
    }
}

fn fmt_off(base: &str, off: i64) -> String {
    match off {
        0 => base.to_string(),
        o if o < 0 => format!("{base}-{:#x}", o.unsigned_abs()),
        o => format!("{base}+{o:#x}"),
    }
}

/// Render a DWARF location expression compactly:
/// `x19` (in register), `[sp+0x4]` (in memory), `= sp+0x8` / `= 0x0` (value),
/// `x0@entry` (entry value), pieces joined with ` | `.
pub fn render_expr<Rd: Reader>(e: gimli::Expression<Rd>, enc: gimli::Encoding, fb: &str) -> String {
    let mut pieces: Vec<String> = Vec::new();
    let mut stack: Vec<String> = Vec::new();
    let mut is_value = false;
    let mut reg_loc: Option<String> = None;
    let mut ops = e.operations(enc);
    let flush = |stack: &mut Vec<String>, reg: &mut Option<String>, val: &mut bool| {
        let s = if let Some(r) = reg.take() {
            r
        } else if let Some(top) = stack.pop() {
            if *val {
                format!("= {top}")
            } else {
                format!("[{top}]")
            }
        } else {
            "?".into()
        };
        stack.clear();
        *val = false;
        s
    };
    loop {
        let op = match ops.next() {
            Ok(Some(op)) => op,
            Ok(None) => break,
            Err(_) => return "<bad expr>".into(),
        };
        use gimli::Operation as Op;
        match op {
            Op::Register { register } => reg_loc = Some(dwarf_reg_name(register.0)),
            Op::RegisterOffset {
                register, offset, ..
            } => {
                stack.push(fmt_off(&dwarf_reg_name(register.0), offset));
            }
            Op::FrameOffset { offset } => stack.push(fmt_off(fb, offset)),
            Op::CallFrameCFA => stack.push("cfa".into()),
            Op::UnsignedConstant { value } => stack.push(format!("{value:#x}")),
            Op::SignedConstant { value } => stack.push(format!("{value}")),
            Op::PlusConstant { value } => {
                if let Some(t) = stack.pop() {
                    stack.push(format!("{t}+{value:#x}"));
                }
            }
            Op::Plus | Op::Minus | Op::Mul | Op::And | Op::Or | Op::Shl | Op::Shr => {
                let sym = match op {
                    Op::Plus => "+",
                    Op::Minus => "-",
                    Op::Mul => "*",
                    Op::And => "&",
                    Op::Or => "|",
                    Op::Shl => "<<",
                    _ => ">>",
                };
                if let (Some(b), Some(a)) = (stack.pop(), stack.pop()) {
                    stack.push(format!("({a}{sym}{b})"));
                }
            }
            Op::Deref { .. } => {
                if let Some(t) = stack.pop() {
                    stack.push(format!("*({t})"));
                }
            }
            Op::StackValue => is_value = true,
            Op::EntryValue { expression } => {
                let inner = render_expr(gimli::Expression(expression), enc, fb);
                stack.push(format!("{inner}@entry"));
            }
            Op::ImplicitValue { .. } => stack.push("<implicit>".into()),
            Op::ImplicitPointer { .. } => stack.push("<implicit-ptr>".into()),
            Op::Address { address } => stack.push(format!("{address:#x}")),
            Op::Piece { size_in_bits, .. } => {
                let s = flush(&mut stack, &mut reg_loc, &mut is_value);
                pieces.push(format!("{s}:{}B", size_in_bits / 8));
            }
            _ => stack.push("<expr>".into()),
        }
    }
    if !pieces.is_empty() {
        if reg_loc.is_some() || !stack.is_empty() {
            pieces.push(flush(&mut stack, &mut reg_loc, &mut is_value));
        }
        return pieces.join(" | ");
    }
    if let Some(r) = reg_loc {
        return r;
    }
    match stack.pop() {
        // `DW_OP_entry_value(DW_OP_regN), DW_OP_stack_value` is the entry value itself.
        Some(t) if t.ends_with("@entry") => t,
        Some(t) if is_value => format!("= {t}"),
        Some(t) => format!("[{t}]"),
        None => "<empty>".into(),
    }
}

/// Layouts reachable from `functions`: parameter/variable aggregates and pointees, their nested
/// member aggregates (transitively) and member pointees up to `pointer_depth` hops.
pub fn reachable_layouts<'a>(
    functions: impl IntoIterator<Item = &'a DwarfFunctionInfo>,
    layouts: &BTreeMap<String, DwarfTypeLayout>,
    pointer_depth: usize,
) -> Vec<DwarfTypeLayout> {
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    let mut work: Vec<(String, usize)> = Vec::new();
    for f in functions {
        for p in &f.params {
            if let Some(k) = &p.pointee {
                work.push((k.clone(), 0));
            } else if layouts.contains_key(&p.c_type) {
                work.push((p.c_type.clone(), 0));
            }
        }
    }
    while let Some((k, d)) = work.pop() {
        if seen.get(&k).is_some_and(|&old| old <= d) {
            continue;
        }
        seen.insert(k.clone(), d);
        let Some(l) = layouts.get(&k) else { continue };
        for m in &l.members {
            for agg in m.aggregate.iter().chain(&m.array_elem_aggregate) {
                work.push((agg.clone(), d));
            }
            if let Some(p) = &m.pointee
                && d < pointer_depth
            {
                work.push((p.clone(), d + 1));
            }
        }
    }
    seen.keys()
        .filter_map(|k| layouts.get(k).cloned())
        .collect()
}
