// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Parser for `AtomSep.ObjLink` `*Atoms.lean` + companion `*Atoms.bin` files.

use anyhow::{Context, Result, anyhow, bail};
use regex::Regex;
use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::Path;
use std::sync::LazyLock;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetRef {
    Sym { name: String, weak: bool },
    Atom { id_expr: String, sec_off: u64 },
}

impl TargetRef {
    /// Emit Lean `AtomSep.ObjLink.TargetRef` syntax:
    /// `.sym "<name>" <bool>` or `.atom <id_expr> <sec_off>`.
    pub fn to_lean(&self) -> String {
        match self {
            TargetRef::Sym { name, weak } => format!(".sym \"{}\" {}", name, weak),
            TargetRef::Atom { id_expr, sec_off } => format!(".atom {} {}", id_expr, sec_off),
        }
    }
}

impl fmt::Display for TargetRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TargetRef::Sym { name, weak } => {
                if *weak {
                    write!(f, "sym:{}(weak)", name)
                } else {
                    write!(f, "{}", name)
                }
            }
            TargetRef::Atom { id_expr, sec_off } => {
                if *sec_off == 0 {
                    write!(f, "atom:{}", id_expr)
                } else {
                    write!(f, "atom:{}:{}", id_expr, sec_off)
                }
            }
        }
    }
}

#[derive(Debug, Clone)]
pub enum AtomBytesSource {
    Inline(Vec<u8>),
    BinSlice {
        bin_file: String,
        offset: usize,
        len: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RelocKind {
    Call26,
    Jump26,
    AdrpHi21,
    AddLo12,
    Ldst8Lo12,
    Ldst16Lo12,
    Ldst32Lo12,
    Ldst64Lo12,
    Ldst128Lo12,
    AdrGotPage,
    Ld64GotLo12Nc,
    Other(String),
}

impl RelocKind {
    /// Lean `Arm64.Obj.RelocKind` constructor syntax for supported relocations.
    pub fn to_lean(&self) -> Option<&'static str> {
        match self {
            RelocKind::Call26 => Some(".call26"),
            RelocKind::Jump26 => Some(".jump26"),
            RelocKind::AdrpHi21 => Some(".adrpHi21"),
            RelocKind::AddLo12 => Some(".addLo12"),
            RelocKind::Ldst8Lo12 => Some(".ldst8Lo12"),
            RelocKind::Ldst16Lo12 => Some(".ldst16Lo12"),
            RelocKind::Ldst32Lo12 => Some(".ldst32Lo12"),
            RelocKind::Ldst64Lo12 => Some(".ldst64Lo12"),
            RelocKind::Ldst128Lo12 => Some(".ldst128Lo12"),
            RelocKind::AdrGotPage => Some(".adrGotPage"),
            RelocKind::Ld64GotLo12Nc => Some(".ld64GotLo12Nc"),
            RelocKind::Other(_) => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedReloc {
    pub offset: usize,
    pub kind: RelocKind,
    pub target: Option<TargetRef>,
    pub addend: i64,
}

#[derive(Debug, Clone)]
pub struct ParsedCodeAtom {
    pub ident: String,
    pub debug_name: String,
    pub namespace: Option<String>,
    pub bytes: AtomBytesSource,
    pub relocs: Vec<ParsedReloc>,
    pub has_relocs: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DataAtomKind {
    Rodata,
    Data,
    Bss,
    Other(String),
}

#[derive(Debug, Clone)]
#[allow(dead_code)]
pub struct ParsedDataAtom {
    pub ident: String,
    pub debug_name: String,
    pub namespace: Option<String>,
    pub kind: DataAtomKind,
    pub size: usize,
    pub bytes: AtomBytesSource,
    pub relocs: Vec<ParsedReloc>,
}

fn load_atom_bytes(src: &AtomBytesSource, lean_dir: &Path) -> Result<Vec<u8>> {
    match src {
        AtomBytesSource::Inline(bs) => Ok(bs.clone()),
        AtomBytesSource::BinSlice {
            bin_file,
            offset,
            len,
        } => {
            let p = lean_dir.join(bin_file);
            let data = fs::read(&p)
                .with_context(|| format!("failed to read companion binary `{}`", p.display()))?;
            let end = offset.saturating_add(*len);
            if end > data.len() {
                bail!(
                    "slice {}..{} out of bounds for `{}` ({} bytes)",
                    offset,
                    end,
                    p.display(),
                    data.len()
                );
            }
            Ok(data[*offset..end].to_vec())
        }
    }
}

impl ParsedCodeAtom {
    pub fn load_bytes(&self, lean_dir: &Path) -> Result<Vec<u8>> {
        load_atom_bytes(&self.bytes, lean_dir)
    }
}

impl ParsedDataAtom {
    #[allow(dead_code)]
    pub fn load_bytes(&self, lean_dir: &Path) -> Result<Vec<u8>> {
        load_atom_bytes(&self.bytes, lean_dir)
    }
}

/// Read-only `.rodata` byte table indexed by atom identifier and exported symbol name,
/// used for automatic AArch64 jump-table recovery without extra CLI flags.
#[derive(Debug, Clone, Default)]
pub struct RodataStore {
    by_ident: BTreeMap<String, Vec<u8>>,
    by_sym: BTreeMap<String, (String, u64)>,
}

impl RodataStore {
    /// Build a `RodataStore` from parsed `ObjDataAtom` definitions and `ExportDef`s
    /// (mapping symbol name → `(atom_ident, byte_offset)`), caching companion `.bin` reads
    /// so each sidecar binary is read at most once.
    pub fn from_parsed(
        data_atoms: &[ParsedDataAtom],
        exports: &BTreeMap<String, (String, u64)>,
        lean_dir: &Path,
    ) -> Self {
        let mut store = Self::default();
        let mut bin_cache: BTreeMap<String, Vec<u8>> = BTreeMap::new();
        for d in data_atoms {
            if d.kind != DataAtomKind::Rodata || !d.relocs.is_empty() {
                continue;
            }
            let bytes_opt = match &d.bytes {
                AtomBytesSource::Inline(bs) => Some(bs.clone()),
                AtomBytesSource::BinSlice {
                    bin_file,
                    offset,
                    len,
                } => {
                    if !bin_cache.contains_key(bin_file) {
                        if let Ok(raw) = fs::read(lean_dir.join(bin_file)) {
                            bin_cache.insert(bin_file.clone(), raw);
                        }
                    }
                    bin_cache.get(bin_file).and_then(|raw| {
                        let end = offset.saturating_add(*len);
                        raw.get(*offset..end).map(|s| s.to_vec())
                    })
                }
            };
            if let Some(bs) = bytes_opt {
                if !bs.is_empty() {
                    store.by_ident.insert(d.ident.clone(), bs);
                }
            }
        }
        for (sym, (ident, off)) in exports {
            if store.by_ident.contains_key(ident) {
                store.by_sym.insert(sym.clone(), (ident.clone(), *off));
            }
        }
        store
    }

    /// Insert an in-memory `.rodata` table atom directly (convenient in unit tests).
    pub fn insert_rodata(&mut self, ident: impl Into<String>, bytes: Vec<u8>) {
        self.by_ident.insert(ident.into(), bytes);
    }

    #[allow(dead_code)]
    pub fn is_empty(&self) -> bool {
        self.by_ident.is_empty()
    }

    /// Resolve a relocation target + addend to `(atom_ident, effective_byte_offset)`
    /// within a known `.rodata` atom.
    pub fn resolve_offset<'a>(
        &'a self,
        target: &'a TargetRef,
        addend: i64,
    ) -> Option<(&'a str, usize)> {
        let (ident, base_off): (&str, u64) = match target {
            TargetRef::Atom { id_expr, sec_off } => {
                let short = id_expr.rsplit('.').next().unwrap_or(id_expr);
                let ident = short.strip_suffix("AtomId").unwrap_or(short);
                (ident, *sec_off)
            }
            TargetRef::Sym { name, .. } => {
                if let Some((ident, off)) = self.by_sym.get(name) {
                    (ident.as_str(), *off)
                } else {
                    (name.as_str(), 0)
                }
            }
        };
        let bytes = self.by_ident.get(ident)?;
        let eff = (base_off as i64).checked_add(addend)?;
        if eff < 0 {
            return None;
        }
        let eff_u = eff as usize;
        if eff_u <= bytes.len() {
            Some((ident, eff_u))
        } else {
            None
        }
    }

    /// Resolve a relocation target + addend to the remaining `.rodata` byte slice.
    pub fn lookup(&self, target: &TargetRef, addend: i64) -> Option<&[u8]> {
        let (ident, eff_u) = self.resolve_offset(target, addend)?;
        Some(&self.by_ident.get(ident)?[eff_u..])
    }
}

static CODE_HDR_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"^(?:(?:@\[expose\]|public|private)\s+)*def\s+([A-Za-z0-9_']+)Atom\s*:\s*(?:(?:AtomSep|Carbon)\.ObjLink\.)?CodeAtom\s*:=",
    )
    .unwrap()
});
static DATA_HDR_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r"^(?:(?:@\[expose\]|public|private)\s+)*def\s+([A-Za-z0-9_']+)Atom\s*:\s*(?:(?:AtomSep|Carbon)\.ObjLink\.)?ObjDataAtom\s*:=",
    )
    .unwrap()
});
static DATA_KIND_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"kind\s*:=\s*\.([A-Za-z0-9_]+)").unwrap());
static DATA_SIZE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"size\s*:=\s*(0x[0-9a-fA-F]+|\d+)").unwrap());
static NAMESPACE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^namespace\s+([A-Za-z0-9_.']+)\s*$").unwrap());
static END_NAMESPACE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"^end\s+([A-Za-z0-9_.']+)\s*$").unwrap());
static INC_BYTES_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"include_bytes%\s+"([^"]+)"\s+(\d+)\s+(\d+)"#).unwrap());
static HEX_BYTE_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r"0x([0-9a-fA-F]{2})#8").unwrap());
static DEBUG_NAME_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"debugName\s*:=\s*"([^"]*)""#).unwrap());
static RELOC_ENTRY_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r#"^\{\s*offset\s*:=\s*(0x[0-9a-fA-F]+|\d+)\s*,\s*kind\s*:=\s*(?:[A-Za-z0-9_.']*\.)([A-Za-z0-9_]+)\s*,\s*target\s*:=\s*(.+?)(?:\s*,\s*addend\s*:=\s*\(?\s*(-?\d+)\s*\)?)?\s*\}$"#,
    )
    .unwrap()
});
static SYM_TARGET_RE: LazyLock<Regex> =
    LazyLock::new(|| Regex::new(r#"^\.sym\s+"([^"]+)"\s+(true|false)$"#).unwrap());
static ATOM_TARGET_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r#"^\.atom\s+([A-Za-z0-9_.']+)\s+(0x[0-9a-fA-F]+|\d+)$"#).unwrap()
});

const MAX_RELOC_FLATTEN_DEPTH: usize = 64;

fn snippet(s: &str) -> String {
    let trimmed = s.trim();
    let mut end = trimmed.len();
    for (idx, _) in trimmed.char_indices().take(48) {
        end = idx;
    }
    if trimmed.chars().count() > 48 {
        format!("{}...", &trimmed[..end])
    } else {
        trimmed.to_string()
    }
}

fn is_lean_ident_start(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_'
}

fn is_lean_ident_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_' || ch == '\''
}

fn is_lean_path_char(ch: char) -> bool {
    is_lean_ident_char(ch) || ch == '.'
}

fn skip_lean_ws_and_comments(src: &str, mut pos: usize) -> usize {
    let bytes = src.as_bytes();
    while pos < bytes.len() {
        let rest = &src[pos..];
        if let Some(ch) = rest.chars().next()
            && ch.is_whitespace()
        {
            pos += ch.len_utf8();
            continue;
        }
        if rest.starts_with("--") {
            match rest.find('\n') {
                Some(nl) => pos += nl + 1,
                None => pos = bytes.len(),
            }
            continue;
        }
        if rest.starts_with("/-") {
            let mut depth = 1usize;
            pos += 2;
            while pos < bytes.len() && depth > 0 {
                let r = &src[pos..];
                if r.starts_with("/-") {
                    depth += 1;
                    pos += 2;
                } else if r.starts_with("-/") {
                    depth -= 1;
                    pos += 2;
                } else if let Some(ch) = r.chars().next() {
                    pos += ch.len_utf8();
                } else {
                    break;
                }
            }
            continue;
        }
        break;
    }
    pos
}

fn skip_lean_string(src: &str, quote_pos: usize) -> Option<usize> {
    if src.as_bytes().get(quote_pos) != Some(&b'"') {
        return None;
    }
    let mut pos = quote_pos + 1;
    while pos < src.len() {
        let ch = src[pos..].chars().next()?;
        if ch == '\\' {
            pos += 1;
            if pos < src.len() {
                pos += src[pos..].chars().next()?.len_utf8();
            }
        } else if ch == '"' {
            return Some(pos + 1);
        } else {
            pos += ch.len_utf8();
        }
    }
    None
}

fn scan_balanced(src: &str, open_pos: usize, open: u8, close: u8) -> Option<usize> {
    if src.as_bytes().get(open_pos) != Some(&open) {
        return None;
    }
    let mut pos = open_pos + 1;
    let mut depth = 1usize;
    while pos < src.len() {
        let rest = &src[pos..];
        let b = rest.as_bytes()[0];
        if b == b'"' {
            pos = skip_lean_string(src, pos)?;
            continue;
        }
        if rest.starts_with("--") {
            pos += rest.find('\n')? + 1;
            continue;
        }
        if rest.starts_with("/-") {
            pos = skip_lean_ws_and_comments(src, pos);
            continue;
        }
        if b == open {
            depth += 1;
            pos += 1;
        } else if b == close {
            depth -= 1;
            if depth == 0 {
                return Some(pos);
            }
            pos += 1;
        } else {
            pos += rest.chars().next()?.len_utf8();
        }
    }
    None
}

fn scan_lean_path_end(src: &str, pos: usize) -> Option<usize> {
    let rest = &src[pos..];
    let first = rest.chars().next()?;
    if !is_lean_ident_start(first) {
        return None;
    }
    let mut end = pos + first.len_utf8();
    while end < src.len() {
        let ch = src[end..].chars().next()?;
        if is_lean_path_char(ch) {
            end += ch.len_utf8();
        } else {
            break;
        }
    }
    while end > pos && src.as_bytes()[end - 1] == b'.' {
        end -= 1;
    }
    (end > pos).then_some(end)
}

fn match_list_flatten_kw(rest: &str) -> Option<usize> {
    for kw in ["List.flatten", "_root_.List.flatten"] {
        if let Some(after) = rest.strip_prefix(kw) {
            let boundary = after
                .chars()
                .next()
                .is_none_or(|c| !is_lean_ident_char(c) && c != '.');
            if boundary {
                return Some(kw.len());
            }
        }
    }
    None
}

fn strip_def_prefix(trimmed: &str) -> Option<&str> {
    let mut s = trimmed;
    loop {
        if let Some(rest) = s.strip_prefix("@[expose]") {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("public")
            && rest.chars().next().is_some_and(char::is_whitespace)
        {
            s = rest.trim_start();
        } else if let Some(rest) = s.strip_prefix("private")
            && rest.chars().next().is_some_and(char::is_whitespace)
        {
            s = rest.trim_start();
        } else {
            break;
        }
    }
    let rest = s.strip_prefix("def")?;
    if rest.chars().next().is_some_and(char::is_whitespace) {
        Some(rest.trim_start())
    } else {
        None
    }
}

fn is_reloc_site_list_type(ty: &str) -> bool {
    let Some(after_list) = ty.trim().strip_prefix("List") else {
        return false;
    };
    if !after_list
        .chars()
        .next()
        .is_some_and(|c| c.is_whitespace() || c == '(')
    {
        return false;
    }
    let mut elem = after_list.trim();
    while let Some(inner) = elem.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        elem = inner.trim();
    }
    (elem == "RelocSite" || elem.ends_with(".RelocSite"))
        && elem.chars().all(is_lean_path_char)
}

fn scan_reloc_expr_end(src: &str, start: usize) -> Result<usize> {
    let p = skip_lean_ws_and_comments(src, start);
    let rest = &src[p..];
    if rest.starts_with('(') {
        let close = scan_balanced(src, p, b'(', b')')
            .ok_or_else(|| anyhow!("unterminated `(` in relocation expression"))?;
        return Ok(close + 1);
    }
    if let Some(kw_len) = match_list_flatten_kw(rest) {
        let arg = skip_lean_ws_and_comments(src, p + kw_len);
        let arg_rest = &src[arg..];
        if arg_rest.starts_with('[') {
            let close = scan_balanced(src, arg, b'[', b']')
                .ok_or_else(|| anyhow!("unterminated `List.flatten [...]`"))?;
            return Ok(close + 1);
        }
        if arg_rest.starts_with('(') {
            let close = scan_balanced(src, arg, b'(', b')')
                .ok_or_else(|| anyhow!("unterminated `List.flatten (...)`"))?;
            return Ok(close + 1);
        }
        bail!(
            "expected `[` or `(` after `List.flatten`, found `{}`",
            snippet(arg_rest)
        );
    }
    if rest.starts_with('[') {
        let close = scan_balanced(src, p, b'[', b']')
            .ok_or_else(|| anyhow!("unterminated `[...]` relocation list"))?;
        return Ok(close + 1);
    }
    if let Some(end) = scan_lean_path_end(src, p) {
        return Ok(end);
    }
    bail!(
        "unrecognized relocation expression starting at `{}`",
        snippet(rest)
    )
}

/// Index of `def <name> : List <ns>.RelocSite := ...` helper chunk definitions in a Lean module.
struct RelocChunkIndex<'a> {
    scoped: BTreeMap<String, &'a str>,
    bare: BTreeMap<String, &'a str>,
}

impl<'a> RelocChunkIndex<'a> {
    fn get(&self, ident: &str, current_ns: Option<&str>) -> Option<&'a str> {
        if let Some(ns) = current_ns {
            let key = format!("{ns}.{ident}");
            if let Some(&rhs) = self.scoped.get(&key) {
                return Some(rhs);
            }
        }
        self.scoped
            .get(ident)
            .copied()
            .or_else(|| self.bare.get(ident).copied())
    }
}

fn index_reloc_chunks(src: &str) -> Result<RelocChunkIndex<'_>> {
    let mut scoped = BTreeMap::new();
    let mut bare = BTreeMap::new();
    let mut current_ns: Option<String> = None;
    let mut pos = 0usize;

    while pos < src.len() {
        let line_end = match src[pos..].find('\n') {
            Some(nl) => pos + nl + 1,
            None => src.len(),
        };
        let trimmed = src[pos..line_end].trim();

        if let Some(nc) = NAMESPACE_RE.captures(trimmed) {
            current_ns = Some(nc[1].to_string());
            pos = line_end;
            continue;
        }
        if let Some(ec) = END_NAMESPACE_RE.captures(trimmed) {
            if current_ns.as_deref() == Some(&ec[1]) {
                current_ns = None;
            }
            pos = line_end;
            continue;
        }

        if !trimmed.contains("RelocSite") || !trimmed.contains("def") {
            pos = line_end;
            continue;
        }
        let Some(rest) = strip_def_prefix(trimmed) else {
            pos = line_end;
            continue;
        };

        let (lhs, rhs_start) = if let Some((l, rhs_tail)) = rest.split_once(":=") {
            let rhs_off = rhs_tail.as_ptr() as usize - src.as_ptr() as usize;
            (l, rhs_off)
        } else {
            let next_pos = skip_lean_ws_and_comments(src, line_end);
            if !src[next_pos..].starts_with(":=") {
                pos = line_end;
                continue;
            }
            (rest, next_pos + 2)
        };

        let Some((name_part, ty_part)) = lhs.split_once(':') else {
            pos = line_end;
            continue;
        };
        let chunk_name = name_part.trim();
        let valid_name = !chunk_name.is_empty()
            && chunk_name.chars().next().is_some_and(is_lean_ident_start)
            && chunk_name.chars().all(is_lean_ident_char);
        if !valid_name || !is_reloc_site_list_type(ty_part) {
            pos = line_end;
            continue;
        }

        let rhs_end = scan_reloc_expr_end(src, rhs_start)
            .with_context(|| format!("failed to scan relocation chunk `{chunk_name}`"))?;
        let rhs_slice = &src[rhs_start..rhs_end];
        if let Some(ref ns) = current_ns {
            scoped.insert(format!("{ns}.{chunk_name}"), rhs_slice);
        }
        bare.insert(chunk_name.to_string(), rhs_slice);

        pos = match src[rhs_end..].find('\n') {
            Some(nl) => rhs_end + nl + 1,
            None => src.len(),
        };
    }

    Ok(RelocChunkIndex { scoped, bare })
}

fn find_relocs_field_rhs(block: &str) -> Option<usize> {
    let mut pos = 0usize;
    let mut prev_ident = false;
    while pos < block.len() {
        let rest = &block[pos..];
        let b = rest.as_bytes()[0];
        if b == b'"' {
            pos = skip_lean_string(block, pos)?;
            prev_ident = false;
            continue;
        }
        if rest.starts_with("--") {
            pos += rest.find('\n')? + 1;
            prev_ident = false;
            continue;
        }
        if rest.starts_with("/-") {
            pos = skip_lean_ws_and_comments(block, pos);
            prev_ident = false;
            continue;
        }
        if !prev_ident
            && let Some(after) = rest.strip_prefix("relocs")
            && after.chars().next().is_none_or(|c| !is_lean_ident_char(c))
        {
            let eq_pos = skip_lean_ws_and_comments(block, pos + "relocs".len());
            if block[eq_pos..].starts_with(":=") {
                return Some(eq_pos + 2);
            }
        }
        let ch = rest.chars().next()?;
        prev_ident = is_lean_ident_char(ch);
        pos += ch.len_utf8();
    }
    None
}

fn check_reloc_expr_trailer(block: &str, pos: usize) -> Result<()> {
    let next = skip_lean_ws_and_comments(block, pos);
    if next >= block.len() {
        return Ok(());
    }
    let rest = &block[next..];
    if rest.starts_with('}') || rest.starts_with(',') {
        return Ok(());
    }
    if let Some(ident_end) = scan_lean_path_end(block, next) {
        let after_ident = skip_lean_ws_and_comments(block, ident_end);
        if block[after_ident..].starts_with(":=") {
            return Ok(());
        }
    }
    bail!(
        "unexpected trailing tokens after `relocs :=` expression: `{}`",
        snippet(rest)
    )
}

fn collect_record_block(lines: &[&str], header_idx: usize) -> (String, usize) {
    let mut block = String::new();
    let mut depth = 0i32;
    let mut saw_open = false;

    let update_braces = |s: &str, depth: &mut i32, saw_open: &mut bool| {
        let mut pos = 0usize;
        while pos < s.len() {
            let rest = &s[pos..];
            let b = rest.as_bytes()[0];
            if b == b'"' {
                if let Some(next) = skip_lean_string(s, pos) {
                    pos = next;
                    continue;
                }
                break;
            }
            if rest.starts_with("--") {
                break;
            }
            if b == b'{' {
                *depth += 1;
                *saw_open = true;
                pos += 1;
            } else if b == b'}' {
                *depth -= 1;
                pos += 1;
            } else if let Some(ch) = rest.chars().next() {
                pos += ch.len_utf8();
            } else {
                break;
            }
        }
    };

    if let Some(pos) = lines[header_idx].find(":=") {
        let tail = lines[header_idx][pos + 2..].trim();
        if !tail.is_empty() {
            block.push_str(tail);
            block.push('\n');
            update_braces(tail, &mut depth, &mut saw_open);
        }
    }

    let mut i = header_idx + 1;
    if !(saw_open && depth <= 0) {
        while i < lines.len() {
            let l = lines[i];
            block.push_str(l);
            block.push('\n');
            update_braces(l, &mut depth, &mut saw_open);
            i += 1;
            if saw_open && depth <= 0 {
                break;
            }
        }
    }

    (block, i)
}

fn parse_nat_or_hex(s: &str) -> Result<usize> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        Ok(usize::from_str_radix(hex, 16)?)
    } else {
        Ok(s.parse()?)
    }
}

fn parse_u64_or_hex(s: &str) -> Result<u64> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        Ok(u64::from_str_radix(hex, 16)?)
    } else {
        Ok(s.parse()?)
    }
}

fn parse_target_ref(raw: &str) -> Result<Option<TargetRef>> {
    let trimmed = raw
        .trim()
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(raw.trim())
        .trim();
    if let Some(c) = SYM_TARGET_RE.captures(trimmed) {
        Ok(Some(TargetRef::Sym {
            name: c[1].to_string(),
            weak: &c[2] == "true",
        }))
    } else if let Some(c) = ATOM_TARGET_RE.captures(trimmed) {
        let sec_off = parse_u64_or_hex(&c[2])?;
        Ok(Some(TargetRef::Atom {
            id_expr: c[1].to_string(),
            sec_off,
        }))
    } else {
        Ok(None)
    }
}

fn parse_inline_reloc_list(inner: &str) -> Result<Vec<ParsedReloc>> {
    let mut relocs = Vec::new();
    let mut pos = skip_lean_ws_and_comments(inner, 0);
    while pos < inner.len() {
        if inner.as_bytes()[pos] != b'{' {
            bail!(
                "expected `{{ ... }}` relocation entry inside `[...]`, found `{}`",
                snippet(&inner[pos..])
            );
        }
        let close = scan_balanced(inner, pos, b'{', b'}')
            .ok_or_else(|| anyhow!("unterminated `{{ ... }}` relocation entry"))?;
        let entry = &inner[pos..=close];
        let Some(caps) = RELOC_ENTRY_RE.captures(entry) else {
            bail!("malformed relocation entry `{}`", snippet(entry));
        };
        let offset = parse_nat_or_hex(&caps[1])?;
        let kind = match &caps[2] {
            "call26" => RelocKind::Call26,
            "jump26" => RelocKind::Jump26,
            "adrpHi21" => RelocKind::AdrpHi21,
            "addLo12" => RelocKind::AddLo12,
            "ldst8Lo12" => RelocKind::Ldst8Lo12,
            "ldst16Lo12" => RelocKind::Ldst16Lo12,
            "ldst32Lo12" => RelocKind::Ldst32Lo12,
            "ldst64Lo12" => RelocKind::Ldst64Lo12,
            "ldst128Lo12" => RelocKind::Ldst128Lo12,
            "adrGotPage" => RelocKind::AdrGotPage,
            "ld64GotLo12Nc" => RelocKind::Ld64GotLo12Nc,
            other => RelocKind::Other(other.to_string()),
        };
        let target = parse_target_ref(&caps[3])?;
        let addend: i64 = match caps.get(4) {
            Some(m) => m.as_str().parse()?,
            None => 0,
        };
        relocs.push(ParsedReloc {
            offset,
            kind,
            target,
            addend,
        });
        pos = skip_lean_ws_and_comments(inner, close + 1);
        if pos < inner.len() {
            if inner.as_bytes()[pos] == b',' {
                pos = skip_lean_ws_and_comments(inner, pos + 1);
            } else {
                bail!(
                    "expected `,` between relocation entries, found `{}`",
                    snippet(&inner[pos..])
                );
            }
        }
    }
    Ok(relocs)
}

fn resolve_reloc_expr(
    src: &str,
    mut pos: usize,
    chunks: &RelocChunkIndex<'_>,
    current_ns: Option<&str>,
    out: &mut Vec<ParsedReloc>,
    depth: usize,
) -> Result<usize> {
    if depth > MAX_RELOC_FLATTEN_DEPTH {
        bail!(
            "relocation `List.flatten` nesting exceeds maximum depth ({MAX_RELOC_FLATTEN_DEPTH})"
        );
    }
    pos = skip_lean_ws_and_comments(src, pos);
    let rest = &src[pos..];

    if rest.starts_with('(') {
        let close = scan_balanced(src, pos, b'(', b')')
            .ok_or_else(|| anyhow!("unterminated `(` in `relocs` expression"))?;
        let inner = &src[pos + 1..close];
        let end_in_inner = resolve_reloc_expr(inner, 0, chunks, current_ns, out, depth + 1)?;
        let trailing = skip_lean_ws_and_comments(inner, end_in_inner);
        if trailing < inner.len() {
            bail!(
                "unexpected trailing tokens in parenthesized `relocs` expression: `{}`",
                snippet(&inner[trailing..])
            );
        }
        return Ok(close + 1);
    }

    if let Some(kw_len) = match_list_flatten_kw(rest) {
        let arg_pos = skip_lean_ws_and_comments(src, pos + kw_len);
        return resolve_flatten_arg(src, arg_pos, chunks, current_ns, out, depth + 1);
    }

    if rest.starts_with('[') {
        let close = scan_balanced(src, pos, b'[', b']')
            .ok_or_else(|| anyhow!("unterminated `[...]` in `relocs` expression"))?;
        let inner = &src[pos + 1..close];
        out.extend(parse_inline_reloc_list(inner)?);
        return Ok(close + 1);
    }

    if let Some(end) = scan_lean_path_end(src, pos) {
        let ident = &src[pos..end];
        let Some(chunk_rhs) = chunks.get(ident, current_ns) else {
            bail!("missing relocation chunk definition `{ident}` referenced in `relocs`");
        };
        let end_in_chunk = resolve_reloc_expr(chunk_rhs, 0, chunks, current_ns, out, depth + 1)
            .with_context(|| format!("failed to parse relocation chunk `{ident}`"))?;
        let trailing = skip_lean_ws_and_comments(chunk_rhs, end_in_chunk);
        if trailing < chunk_rhs.len() {
            bail!(
                "unexpected trailing tokens in relocation chunk `{ident}`: `{}`",
                snippet(&chunk_rhs[trailing..])
            );
        }
        return Ok(end);
    }

    bail!(
        "unrecognized `relocs :=` expression starting at `{}`",
        snippet(rest)
    )
}

fn resolve_flatten_arg(
    src: &str,
    mut pos: usize,
    chunks: &RelocChunkIndex<'_>,
    current_ns: Option<&str>,
    out: &mut Vec<ParsedReloc>,
    depth: usize,
) -> Result<usize> {
    if depth > MAX_RELOC_FLATTEN_DEPTH {
        bail!(
            "relocation `List.flatten` nesting exceeds maximum depth ({MAX_RELOC_FLATTEN_DEPTH})"
        );
    }
    pos = skip_lean_ws_and_comments(src, pos);
    let rest = &src[pos..];
    if rest.starts_with('(') {
        let close = scan_balanced(src, pos, b'(', b')')
            .ok_or_else(|| anyhow!("unterminated `(` in `List.flatten` argument"))?;
        let inner = &src[pos + 1..close];
        let end_in_inner = resolve_flatten_arg(inner, 0, chunks, current_ns, out, depth + 1)?;
        let trailing = skip_lean_ws_and_comments(inner, end_in_inner);
        if trailing < inner.len() {
            bail!(
                "unexpected trailing tokens in `List.flatten` argument: `{}`",
                snippet(&inner[trailing..])
            );
        }
        return Ok(close + 1);
    }
    if !rest.starts_with('[') {
        bail!("expected `[` after `List.flatten`, found `{}`", snippet(rest));
    }
    let close = scan_balanced(src, pos, b'[', b']')
        .ok_or_else(|| anyhow!("unterminated `List.flatten [...]` list"))?;
    let mut cur = skip_lean_ws_and_comments(src, pos + 1);
    while cur < close {
        cur = resolve_reloc_expr(src, cur, chunks, current_ns, out, depth + 1)?;
        cur = skip_lean_ws_and_comments(src, cur);
        if cur >= close {
            break;
        }
        if src.as_bytes()[cur] == b',' {
            cur = skip_lean_ws_and_comments(src, cur + 1);
        } else {
            bail!(
                "expected `,` or `]` inside `List.flatten [...]`, found `{}`",
                snippet(&src[cur..close])
            );
        }
    }
    Ok(close + 1)
}

fn parse_relocs_field(
    block: &str,
    chunks: &RelocChunkIndex<'_>,
    current_ns: Option<&str>,
) -> Result<Vec<ParsedReloc>> {
    let Some(rhs_pos) = find_relocs_field_rhs(block) else {
        return Ok(Vec::new());
    };
    let mut relocs = Vec::new();
    let end = resolve_reloc_expr(block, rhs_pos, chunks, current_ns, &mut relocs, 0)?;
    check_reloc_expr_trailer(block, end)?;
    Ok(relocs)
}

pub fn parse_atoms_str(src: &str) -> Result<Vec<ParsedCodeAtom>> {
    let reloc_chunks = index_reloc_chunks(src)?;
    let mut out = Vec::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut current_ns: Option<String> = None;
    let mut i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if let Some(nc) = NAMESPACE_RE.captures(trimmed) {
            current_ns = Some(nc[1].to_string());
            i += 1;
            continue;
        }
        if let Some(ec) = END_NAMESPACE_RE.captures(trimmed) {
            if current_ns.as_deref() == Some(&ec[1]) {
                current_ns = None;
            }
            i += 1;
            continue;
        }
        if let Some(caps) = CODE_HDR_RE.captures(trimmed) {
            let ident = caps[1].to_string();
            let (block, next_i) = collect_record_block(&lines, i);
            i = next_i;
            let debug_name = DEBUG_NAME_RE
                .captures(&block)
                .map(|c| c[1].to_string())
                .unwrap_or_default();
            let bytes = if let Some(c) = INC_BYTES_RE.captures(&block) {
                AtomBytesSource::BinSlice {
                    bin_file: c[1].to_string(),
                    offset: c[2].parse()?,
                    len: c[3].parse()?,
                }
            } else {
                let mut bs = Vec::new();
                for c in HEX_BYTE_RE.captures_iter(&block) {
                    bs.push(u8::from_str_radix(&c[1], 16)?);
                }
                AtomBytesSource::Inline(bs)
            };
            let relocs = parse_relocs_field(&block, &reloc_chunks, current_ns.as_deref())
                .with_context(|| format!("failed to parse relocs for CodeAtom `{ident}Atom`"))?;
            let has_relocs = !relocs.is_empty() || block.contains("offset :=");
            out.push(ParsedCodeAtom {
                ident,
                debug_name,
                namespace: current_ns.clone(),
                bytes,
                relocs,
                has_relocs,
            });
        } else {
            i += 1;
        }
    }
    Ok(out)
}

/// Parse all `AtomSep.ObjLink.ObjDataAtom` definitions from an `*Atoms.lean` source string.
pub fn parse_data_atoms_str(src: &str) -> Result<Vec<ParsedDataAtom>> {
    let reloc_chunks = index_reloc_chunks(src)?;
    let mut out = Vec::new();
    let lines: Vec<&str> = src.lines().collect();
    let mut current_ns: Option<String> = None;
    let mut i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if let Some(nc) = NAMESPACE_RE.captures(trimmed) {
            current_ns = Some(nc[1].to_string());
            i += 1;
            continue;
        }
        if let Some(ec) = END_NAMESPACE_RE.captures(trimmed) {
            if current_ns.as_deref() == Some(&ec[1]) {
                current_ns = None;
            }
            i += 1;
            continue;
        }
        if let Some(caps) = DATA_HDR_RE.captures(trimmed) {
            let ident = caps[1].to_string();
            let (block, next_i) = collect_record_block(&lines, i);
            i = next_i;
            let debug_name = DEBUG_NAME_RE
                .captures(&block)
                .map(|c| c[1].to_string())
                .unwrap_or_default();
            let kind = match DATA_KIND_RE.captures(&block).map(|c| c[1].to_string()) {
                Some(k) if k == "rodata" => DataAtomKind::Rodata,
                Some(k) if k == "data" => DataAtomKind::Data,
                Some(k) if k == "bss" => DataAtomKind::Bss,
                Some(other) => DataAtomKind::Other(other),
                None => DataAtomKind::Rodata,
            };
            let bytes = if let Some(c) = INC_BYTES_RE.captures(&block) {
                AtomBytesSource::BinSlice {
                    bin_file: c[1].to_string(),
                    offset: c[2].parse()?,
                    len: c[3].parse()?,
                }
            } else {
                let mut bs = Vec::new();
                for c in HEX_BYTE_RE.captures_iter(&block) {
                    bs.push(u8::from_str_radix(&c[1], 16)?);
                }
                AtomBytesSource::Inline(bs)
            };
            let size = DATA_SIZE_RE
                .captures(&block)
                .and_then(|c| parse_nat_or_hex(&c[1]).ok())
                .unwrap_or_else(|| match &bytes {
                    AtomBytesSource::Inline(bs) => bs.len(),
                    AtomBytesSource::BinSlice { len, .. } => *len,
                });
            let relocs = parse_relocs_field(&block, &reloc_chunks, current_ns.as_deref())
                .with_context(|| format!("failed to parse relocs for ObjDataAtom `{ident}Atom`"))?;
            out.push(ParsedDataAtom {
                ident,
                debug_name,
                namespace: current_ns.clone(),
                kind,
                size,
                bytes,
                relocs,
            });
        } else {
            i += 1;
        }
    }
    Ok(out)
}

static EXPORT_DEF_RE: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(
        r#"\{\s*name\s*:=\s*"([^"]+)"\s*,\s*atom\s*:=\s*([A-Za-z0-9_.']+)\s*,\s*offset\s*:=\s*(0x[0-9a-fA-F]+|\d+)"#,
    )
    .unwrap()
});

/// Parse `ExportDef` entries (`{ name := "...", atom := fooAtomId, offset := ..., ... }`)
/// mapping exported symbol names to `(atom_ident, byte_offset)`.
pub fn parse_export_offsets(src: &str) -> BTreeMap<String, (String, u64)> {
    let mut map = BTreeMap::new();
    for caps in EXPORT_DEF_RE.captures_iter(src) {
        let Ok(off) = parse_u64_or_hex(&caps[3]) else {
            continue;
        };
        let sym = caps[1].to_string();
        let raw_id = &caps[2];
        let short = raw_id.rsplit('.').next().unwrap_or(raw_id);
        let ident = short.strip_suffix("AtomId").unwrap_or(short).to_string();
        map.entry(sym).or_insert((ident, off));
    }
    map
}

/// Resolve the entry byte offset for `atom_ident` (queried as `query`) from parsed `ExportDef`
/// entries when `--entry-offset` was not overridden. Prefers an exact symbol match on `query`,
/// then falls back to the unique `ExportDef` targeting `atom_ident` (e.g. `+4` behind a KCFI
/// prefix word); returns `0` if none matches.
pub fn resolve_export_entry_offset(
    export_offsets: &BTreeMap<String, (String, u64)>,
    atom_ident: &str,
    query: &str,
) -> usize {
    if let Some((ident, off)) = export_offsets.get(query) {
        if ident == atom_ident {
            return usize::try_from(*off).unwrap_or(0);
        }
    }
    let stripped = query.strip_suffix("Atom").unwrap_or(query);
    if let Some((ident, off)) = export_offsets.get(stripped) {
        if ident == atom_ident {
            return usize::try_from(*off).unwrap_or(0);
        }
    }
    let mut matched: Option<u64> = None;
    for (ident, off) in export_offsets.values() {
        if ident == atom_ident {
            match matched {
                None => matched = Some(*off),
                Some(prev) if prev == *off => {}
                Some(_) => return 0,
            }
        }
    }
    matched.and_then(|o| usize::try_from(o).ok()).unwrap_or(0)
}

/// Parse `ExportDef` entries (`{ name := "...", atom := fooAtomId, offset := ..., ... }`) from an
/// `*Atoms.lean` source string, mapping exported symbol names to atom identifiers (without `AtomId`).
pub fn parse_export_sym_map(src: &str) -> BTreeMap<String, String> {
    parse_export_offsets(src)
        .into_iter()
        .map(|(sym, (ident, _))| (sym, ident))
        .collect()
}

/// Find a code atom by exact identifier (with or without `Atom` suffix), exported symbol name,
/// or `debugName` suffix; on failure, suggest close matches from the file.
pub fn find_atom_with_exports<'a>(
    atoms: &'a [ParsedCodeAtom],
    exports: &BTreeMap<String, String>,
    query: &str,
) -> Result<&'a ParsedCodeAtom> {
    let stripped = query.strip_suffix("Atom").unwrap_or(query);
    if let Some(a) = atoms.iter().find(|a| a.ident == stripped) {
        return Ok(a);
    }
    if let Some(ident) = exports.get(query).or_else(|| exports.get(stripped)) {
        if let Some(a) = atoms.iter().find(|a| a.ident == *ident) {
            return Ok(a);
        }
    }
    let matches: Vec<&ParsedCodeAtom> = atoms
        .iter()
        .filter(|a| a.debug_name == query || a.debug_name.ends_with(&format!(".{}", query)))
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => {
            let q_lower = stripped.to_ascii_lowercase();
            let mut suggestions: Vec<String> = atoms
                .iter()
                .filter(|a| {
                    a.ident.to_ascii_lowercase().contains(&q_lower)
                        || a.debug_name.to_ascii_lowercase().contains(&q_lower)
                })
                .take(8)
                .map(|a| {
                    if a.debug_name.is_empty() {
                        format!("{}Atom", a.ident)
                    } else {
                        format!("{}Atom ({})", a.ident, a.debug_name)
                    }
                })
                .collect();
            if suggestions.is_empty() {
                suggestions = atoms
                    .iter()
                    .take(8)
                    .map(|a| format!("{}Atom", a.ident))
                    .collect();
                bail!(
                    "no CodeAtom matching `{}` (file defines {} code atoms; examples: {})",
                    query,
                    atoms.len(),
                    suggestions.join(", ")
                );
            }
            bail!(
                "no CodeAtom matching `{}`; did you mean: {}?",
                query,
                suggestions.join(", ")
            )
        }
        n => bail!(
            "ambiguous atom query `{}` ({} matches: {})",
            query,
            n,
            matches
                .iter()
                .map(|a| format!("{}Atom ({})", a.ident, a.debug_name))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

/// Find a code atom by exact identifier (with or without `Atom` suffix) or debugName substring.
pub fn find_atom<'a>(atoms: &'a [ParsedCodeAtom], query: &str) -> Result<&'a ParsedCodeAtom> {
    find_atom_with_exports(atoms, &BTreeMap::new(), query)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_atomsep_headers() {
        let src = r#"
@[expose] def new_fnAtom : AtomSep.ObjLink.CodeAtom := {
  id := { unit := "u.o", idx := 0 }
  debugName := ".text.new_fn"
  align := 4
  bytes := [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}
@[expose] def bare_fnAtom : CodeAtom := {
  id := { unit := "u.o", idx := 1 }
  debugName := ".text.bare_fn"
  align := 4
  bytes := [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}
@[expose] def new_roAtom : AtomSep.ObjLink.ObjDataAtom := {
  id := { unit := "u.o", idx := 2 }
  debugName := ".rodata.new_ro"
  kind := .rodata
  align := 4
  size := 4
  initBytes := [0x01#8, 0x02#8, 0x03#8, 0x04#8]
  relocs := []
}
"#;
        let code = parse_atoms_str(src).unwrap();
        let code_names: Vec<&str> = code.iter().map(|a| a.ident.as_str()).collect();
        assert_eq!(code_names, vec!["new_fn", "bare_fn"]);

        let data = parse_data_atoms_str(src).unwrap();
        let data_names: Vec<&str> = data.iter().map(|a| a.ident.as_str()).collect();
        assert_eq!(data_names, vec!["new_ro"]);
    }

    #[test]
    fn resolves_nonzero_export_entry_offset() {
        let src = r#"
@[expose] def alphaAtom : AtomSep.ObjLink.CodeAtom := {
  id := { unit := "u", idx := 1 }
  debugName := ".text.alpha"
  align := 4
  bytes := [0xec#8, 0x61#8, 0xb0#8, 0x82#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
  relocs := []
}
@[expose] def uExports : List ExportDef := [
  { name := "alpha", atom := alphaAtomId, offset := 4, weak := false }
]
"#;
        let atoms = parse_atoms_str(src).unwrap();
        let sym_map = parse_export_sym_map(src);
        assert_eq!(sym_map.get("alpha").map(String::as_str), Some("alpha"));
        let off_map = parse_export_offsets(src);
        assert_eq!(off_map.get("alpha"), Some(&("alpha".to_string(), 4u64)));
        assert_eq!(
            resolve_export_entry_offset(&off_map, &atoms[0].ident, "alpha"),
            4
        );
        assert_eq!(
            resolve_export_entry_offset(&off_map, &atoms[0].ident, "alphaAtom"),
            4
        );
        let found = find_atom_with_exports(&atoms, &sym_map, "alpha").unwrap();
        assert_eq!(found.ident, "alpha");
    }

    #[test]
    fn parses_single_level_chunked_relocs_for_code_and_data() {
        let src = r#"
namespace Alpha.Generated.WidgetAtoms

@[expose] def _widget_fn_relocs_chunk_0 : List AtomSep.ObjLink.RelocSite := [
  { offset := 0x0, kind := .call26, target := .sym "helper_a" false, addend := 0 },
  { offset := 0x4, kind := .adrpHi21, target := .atom widget_tblAtomId 0, addend := 8 }
]

private def _widget_fn_relocs_chunk_1 : List RelocSite := [
  { offset := 0x8, kind := .addLo12, target := .atom widget_tblAtomId 0, addend := (-4) }
]

@[expose] def widget_fnAtom : AtomSep.ObjLink.CodeAtom :=
  { id := widget_fnAtomId
    debugName := ".text.widget_fn"
    align := 4
    bytes := [0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := List.flatten [
      _widget_fn_relocs_chunk_0,
      _widget_fn_relocs_chunk_1
    ]
  }

def _widget_tbl_relocs_chunk_0 : List AtomSep.ObjLink.RelocSite := [
  { offset := 0x0, kind := .abs64, target := .atom widget_fnAtomId 0, addend := 0 }
]

@[expose] public def _widget_tbl_relocs_chunk_1 : List AtomSep.ObjLink.RelocSite := [
  { offset := 0x8, kind := .abs64, target := .sym "ext_cb" true, addend := 16 }
]

@[expose] def widget_tblAtom : AtomSep.ObjLink.ObjDataAtom :=
  { id := widget_tblAtomId
    debugName := ".rodata.widget_tbl"
    kind := .rodata
    align := 8
    size := 16
    bytes := [0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8]
    relocs := List.flatten [
      _widget_tbl_relocs_chunk_0,
      _widget_tbl_relocs_chunk_1
    ]
  }

end Alpha.Generated.WidgetAtoms
"#;
        let code = parse_atoms_str(src).unwrap();
        assert_eq!(code.len(), 1);
        assert_eq!(code[0].ident, "widget_fn");
        assert!(code[0].has_relocs);
        assert_eq!(
            code[0].relocs,
            vec![
                ParsedReloc {
                    offset: 0x0,
                    kind: RelocKind::Call26,
                    target: Some(TargetRef::Sym {
                        name: "helper_a".into(),
                        weak: false,
                    }),
                    addend: 0,
                },
                ParsedReloc {
                    offset: 0x4,
                    kind: RelocKind::AdrpHi21,
                    target: Some(TargetRef::Atom {
                        id_expr: "widget_tblAtomId".into(),
                        sec_off: 0,
                    }),
                    addend: 8,
                },
                ParsedReloc {
                    offset: 0x8,
                    kind: RelocKind::AddLo12,
                    target: Some(TargetRef::Atom {
                        id_expr: "widget_tblAtomId".into(),
                        sec_off: 0,
                    }),
                    addend: -4,
                },
            ]
        );

        let data = parse_data_atoms_str(src).unwrap();
        assert_eq!(data.len(), 1);
        assert_eq!(data[0].ident, "widget_tbl");
        assert_eq!(data[0].relocs.len(), 2);
        assert_eq!(data[0].relocs[0].offset, 0x0);
        assert_eq!(data[0].relocs[1].offset, 0x8);
        assert_eq!(data[0].relocs[1].addend, 16);
    }

    #[test]
    fn parses_recursively_nested_list_flatten_relocs() {
        let src = r#"
@[expose] def _alpha_relocs_chunk_0 : List AtomSep.ObjLink.RelocSite := [
  { offset := 0x0, kind := .call26, target := .sym "fn_0" false, addend := 0 }
]
@[expose] def _alpha_relocs_chunk_1 : List AtomSep.ObjLink.RelocSite := [
  { offset := 0x4, kind := .call26, target := .sym "fn_1" false, addend := 0 }
]
@[expose] def _alpha_relocs_chunk_2 : List AtomSep.ObjLink.RelocSite := [
  { offset := 0x8, kind := .call26, target := .sym "fn_2" false, addend := 0 }
]
@[expose] def _alpha_relocs_chunk_3 : List AtomSep.ObjLink.RelocSite := [
  { offset := 0xc, kind := .call26, target := .sym "fn_3" false, addend := 0 }
]
@[expose] def _alpha_relocs_chunk_4 : List AtomSep.ObjLink.RelocSite := [
  { offset := 0x10, kind := .jump26, target := .sym "fn_4" false, addend := 0 }
]

@[expose] def alphaAtom : AtomSep.ObjLink.CodeAtom :=
  { id := alphaAtomId
    debugName := ".text.alpha"
    align := 4
    bytes := [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := List.flatten [
      List.flatten [List.flatten [_alpha_relocs_chunk_0, _alpha_relocs_chunk_1], List.flatten [_alpha_relocs_chunk_2, _alpha_relocs_chunk_3]],
      List.flatten [_alpha_relocs_chunk_4]
    ]
  }
"#;
        let code = parse_atoms_str(src).unwrap();
        assert_eq!(code.len(), 1);
        assert!(code[0].has_relocs);
        let offsets: Vec<usize> = code[0].relocs.iter().map(|r| r.offset).collect();
        assert_eq!(offsets, vec![0x0, 0x4, 0x8, 0xc, 0x10]);
        assert_eq!(code[0].relocs[4].kind, RelocKind::Jump26);
    }

    #[test]
    fn errors_on_missing_reloc_chunk_reference() {
        let src = r#"
@[expose] def _alpha_relocs_chunk_0 : List AtomSep.ObjLink.RelocSite := [
  { offset := 0x0, kind := .call26, target := .sym "fn_0" false, addend := 0 }
]

@[expose] def alphaAtom : AtomSep.ObjLink.CodeAtom :=
  { id := alphaAtomId
    debugName := ".text.alpha"
    align := 4
    bytes := [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := List.flatten [
      _alpha_relocs_chunk_0,
      _alpha_relocs_chunk_missing
    ]
  }
"#;
        let err = parse_atoms_str(src).unwrap_err();
        let msg = format!("{err:#}");
        assert!(
            msg.contains("_alpha_relocs_chunk_missing"),
            "expected missing chunk name in error, got: {msg}"
        );
    }

    #[test]
    fn roundtrips_elf2lean_chunked_reloc_emission() {
        use elf2lean::trusted_common::{Arch, RelocKind as ElfRelocKind};
        use elf2lean::untrusted_atoms::{
            AtomBundle, AtomIdIr, CodeAtomIr, DataAtomIr, DataKindIr, EmitAtomsOptions,
            RELOC_CHUNK_SIZE, RelocSiteIr, TargetRefIr, emit_atoms_module,
        };

        let mk_code_relocs = |n: usize| -> Vec<RelocSiteIr> {
            (0..n)
                .map(|i| RelocSiteIr {
                    offset: (i * 4) as u64,
                    kind: if i % 2 == 0 {
                        ElfRelocKind::Call26
                    } else {
                        ElfRelocKind::Jump26
                    },
                    target: TargetRefIr::Sym {
                        name: format!("callee_{i}"),
                        weak: false,
                    },
                    addend: 0,
                })
                .collect()
        };
        let mk_data_relocs = |n: usize| -> Vec<RelocSiteIr> {
            (0..n)
                .map(|i| RelocSiteIr {
                    offset: (i * 8) as u64,
                    kind: ElfRelocKind::Abs64,
                    target: TargetRefIr::Sym {
                        name: format!("entry_{i}"),
                        weak: i % 7 == 0,
                    },
                    addend: (i as i64) - 10,
                })
                .collect()
        };

        let boundary_n = RELOC_CHUNK_SIZE;
        let code_chunked_n = RELOC_CHUNK_SIZE + 24;
        let data_chunked_n = RELOC_CHUNK_SIZE * 2 + 19;

        let bundle = AtomBundle {
            arch: Arch::AArch64,
            code: vec![
                CodeAtomIr {
                    id: AtomIdIr {
                        unit: "widget.o".into(),
                        idx: 0,
                    },
                    ident: "boundary_fn".into(),
                    debug_name: ".text.boundary_fn".into(),
                    align: 4,
                    bytes: vec![0u8; boundary_n * 4],
                    relocs: mk_code_relocs(boundary_n),
                },
                CodeAtomIr {
                    id: AtomIdIr {
                        unit: "widget.o".into(),
                        idx: 1,
                    },
                    ident: "chunked_fn".into(),
                    debug_name: ".text.chunked_fn".into(),
                    align: 4,
                    bytes: vec![0u8; code_chunked_n * 4],
                    relocs: mk_code_relocs(code_chunked_n),
                },
            ],
            data: vec![DataAtomIr {
                id: AtomIdIr {
                    unit: "widget.o".into(),
                    idx: 2,
                },
                ident: "chunked_tbl".into(),
                debug_name: ".rodata.chunked_tbl".into(),
                kind: DataKindIr::Rodata,
                align: 8,
                size: (data_chunked_n * 8) as u64,
                bytes: vec![0u8; data_chunked_n * 8],
                relocs: mk_data_relocs(data_chunked_n),
            }],
            exports: vec![],
            skipped_tls: vec![],
        };

        let opts = EmitAtomsOptions {
            namespace: Some("Alpha.Generated.WidgetAtoms".into()),
            ..Default::default()
        };
        let emitted = emit_atoms_module(&opts, &bundle);
        assert!(emitted.lean_src.contains("List.flatten ["));

        let parsed_code = parse_atoms_str(&emitted.lean_src).unwrap();
        assert_eq!(parsed_code.len(), 2);
        assert_eq!(parsed_code[0].ident, "boundary_fn");
        assert_eq!(parsed_code[0].relocs.len(), boundary_n);
        assert_eq!(parsed_code[1].ident, "chunked_fn");
        assert!(parsed_code[1].has_relocs);
        assert_eq!(parsed_code[1].relocs.len(), code_chunked_n);
        for (i, r) in parsed_code[1].relocs.iter().enumerate() {
            assert_eq!(r.offset, i * 4);
            assert_eq!(
                r.kind,
                if i % 2 == 0 {
                    RelocKind::Call26
                } else {
                    RelocKind::Jump26
                }
            );
            assert_eq!(
                r.target,
                Some(TargetRef::Sym {
                    name: format!("callee_{i}"),
                    weak: false,
                })
            );
        }

        let parsed_data = parse_data_atoms_str(&emitted.lean_src).unwrap();
        assert_eq!(parsed_data.len(), 1);
        assert_eq!(parsed_data[0].ident, "chunked_tbl");
        assert_eq!(parsed_data[0].relocs.len(), data_chunked_n);
        assert_eq!(parsed_data[0].relocs[0].addend, -10);
        assert_eq!(
            parsed_data[0].relocs[data_chunked_n - 1].offset,
            (data_chunked_n - 1) * 8
        );
    }
}
