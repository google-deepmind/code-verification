// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Go `.gopclntab`, `moduledata`, and stack-map metadata parser (`[OUTSIDE TCB]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (`[proof]` — parses linked 64-bit little-endian Go ELF64
//!   binaries and emits untrusted JSON reports or Lean 4 `ProofLib.Arm64.Go` declarations whose
//!   raw byte slices can be independently checked in Lean).
//! - **Purpose:**
//!   1. Parses the Go 1.18–1.28 `pcHeader` (`0xfffffff0` / `0xfffffff1`) in `.gopclntab` and
//!      resolves `runtime.firstmoduledata` (via `.symtab`, `.go.module`, writable-section scan, or
//!      symbol fallback for minimal synthetic ELFs), including `textsectmap` multi-section text
//!      address translation.
//!   2. Decodes `ftab`, `_func`, `pctab` ULEB128 zigzag-delta tables (`pcsp`, `PCDATA_UnsafePoint`,
//!      `PCDATA_StackMapIndex`), and `FUNCDATA` entries (`ArgsPointerMaps`, `LocalsPointerMaps`,
//!      `StackObjects` with `rodata`-relative `gcbits`), retaining exact consumed raw byte slices.
//!   3. Extracts AArch64 instruction words, resolves direct `BL` call targets against `ftab`
//!      (working on `-s -w` stripped binaries), computes reachable instruction offsets from entry,
//!      and identifies `runtime.morestack*` prologue-slow-path entry offsets.
//!   4. Parses optional compiler `-verifyhints` JSON sidecars ([`GoVerifyHint`]) and merges them
//!      during Lean emission ([`emit`]).
//!
//! # When to Read This File
//! - Read this file when inspecting or extending Go runtime metadata decoding or AArch64
//!   call/reachability discovery. Lean formatting lives in [`emit`]; CLI dispatch and filesystem
//!   I/O live in [`cli`].

pub mod abi;
pub mod cli;
pub mod emit;

#[cfg(test)]
mod tests;

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use anyhow::{Context, Result, anyhow, bail};
use object::Endianness;
use object::elf;
use object::read::elf::{FileHeader as _, ProgramHeader as _, Rela as _, SectionHeader as _, Sym as _};
use regex::Regex;
use serde::{Deserialize, Deserializer, Serialize};

use crate::untrusted_atoms::aarch64_reloc::decode_branch26_target;

/// Go 1.18–1.19 `.gopclntab` magic (`abi.Go118PCLnTabMagic`).
pub const GO118_PCLNTAB_MAGIC: u32 = 0xffff_fff0;
/// Go 1.20+ `.gopclntab` magic (`abi.Go120PCLnTabMagic`).
pub const GO120_PCLNTAB_MAGIC: u32 = 0xffff_fff1;

/// `PCDATA` table indices (`internal/abi/symtab.go`).
pub const PCDATA_UNSAFE_POINT: usize = 0;
pub const PCDATA_STACK_MAP_INDEX: usize = 1;

/// `FUNCDATA` table indices (`internal/abi/symtab.go`).
pub const FUNCDATA_ARGS_POINTER_MAPS: usize = 0;
pub const FUNCDATA_LOCALS_POINTER_MAPS: usize = 1;
pub const FUNCDATA_STACK_OBJECTS: usize = 2;
/// Sentinel offset indicating an absent `FUNCDATA` entry (`^uint32(0)`).
pub const FUNCDATA_NIL: u32 = 0xffff_ffff;

/// `PCDATA_UnsafePoint` sentinel values (`internal/abi/symtab.go`).
pub const UNSAFE_POINT_SAFE: i32 = -1;
pub const UNSAFE_POINT_UNSAFE: i32 = -2;
pub const UNSAFE_POINT_RESTART1: i32 = -3;
pub const UNSAFE_POINT_RESTART2: i32 = -4;
pub const UNSAFE_POINT_RESTART_AT_ENTRY: i32 = -5;

const PC_HEADER_SIZE: usize = 72;
const FUNCTAB_ENTRY_SIZE: usize = 8;
const FUNC_HEADER_SIZE: usize = 44;
const FUNC_HEADER_SIZE_118: usize = 40;
const STACK_OBJ_RECORD_SIZE: usize = 16;
const TEXTSECT_SIZE: usize = 24;
const MAX_TEXTSECTS: usize = 4096;

// 64-bit `runtime.moduledata` field offsets (Go 1.27–1.28).
const MD_PC_HEADER: usize = 0;
const MD_FUNCNAMETAB_PTR: usize = 8;
const MD_FUNCNAMETAB_LEN: usize = 16;
const MD_PCTAB_LEN: usize = 88;
const MD_FTAB_PTR: usize = 128;
const MD_FTAB_LEN: usize = 136;
const MD_MINPC: usize = 160;
const MD_MAXPC: usize = 168;
const MD_TEXT: usize = 176;
const MD_ETEXT: usize = 184;
const MD_RODATA_127: usize = 336;
const MD_GOFUNC_127: usize = 344;
const MD_EPCLNTAB_127: usize = 352;
const MD_TEXTSECTMAP_127: usize = 360;
const MD_MIN_SIZE_127: usize = 360;
// Go 1.20–1.26 `moduledata` offsets (no `typedesclen`, `itaboffset`, `itabsize`, or `epclntab`).
const MD_RODATA_120: usize = 312;
const MD_GOFUNC_120: usize = 320;
const MD_TEXTSECTMAP_120: usize = 328;
const MD_MIN_SIZE_120: usize = 328;
// Go 1.18–1.19 `moduledata` offsets (no `covctrs`/`ecovctrs`).
const MD_RODATA_118: usize = 296;
const MD_GOFUNC_118: usize = 304;
const MD_TEXTSECTMAP_118: usize = 312;
const MD_MIN_SIZE_118: usize = 312;

// ---------------------------------------------------------------------------
// Public Data Model
// ---------------------------------------------------------------------------

/// Decoded 64-bit Go `runtime.pcHeader`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PcHeader {
    pub magic: u32,
    pub min_lc: u8,
    pub ptr_size: u8,
    pub nfunc: u64,
    pub nfiles: u64,
    pub text_start: u64,
    pub funcname_offset: u64,
    pub cu_offset: u64,
    pub filetab_offset: u64,
    pub pctab_offset: u64,
    pub pcln_offset: u64,
}

/// How [`ModuleBases`] was located inside the ELF image.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum ModuleDataSource {
    Symbol,
    GoModuleSection,
    SectionScan,
    SymbolFallback,
}

/// One `runtime.textsect` entry from `moduledata.textsectmap`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct TextSect {
    pub vaddr: u64,
    pub end: u64,
    pub baseaddr: u64,
}

/// Resolved module base addresses and `textsectmap` for a Go binary.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct ModuleBases {
    pub source: ModuleDataSource,
    pub layout: String,
    pub moduledata_vaddr: Option<u64>,
    pub pclntab_vaddr: u64,
    pub pclntab_size: u64,
    pub minpc: u64,
    pub maxpc: u64,
    pub text: u64,
    pub etext: u64,
    pub rodata: u64,
    pub gofunc: u64,
    pub epclntab: u64,
    pub text_sects: Vec<TextSect>,
}

impl ModuleBases {
    /// Translate a `functab.entryoff` to a virtual address (`moduledata.textAddr`).
    pub fn text_addr(&self, off32: u32) -> Result<u64> {
        let off = u64::from(off32);
        let mut res = self
            .text
            .checked_add(off)
            .ok_or_else(|| anyhow!("text address overflow: {:#x} + {off:#x}", self.text))?;
        if self.text_sects.len() > 1 {
            let last = self.text_sects.len() - 1;
            for (i, sect) in self.text_sects.iter().enumerate() {
                if (off >= sect.vaddr && off < sect.end) || (i == last && off == sect.end) {
                    let rel = off - sect.vaddr;
                    res = sect.baseaddr.checked_add(rel).ok_or_else(|| {
                        anyhow!("textsect address overflow: {:#x} + {rel:#x}", sect.baseaddr)
                    })?;
                    break;
                }
            }
            if self.etext != 0 && res > self.etext {
                bail!(
                    "textAddr {res:#x} (off {off:#x}) out of range {:#x}..={:#x}",
                    self.text,
                    self.etext
                );
            }
        }
        Ok(res)
    }

    /// Compute the end virtual address of a function spanning `[entry_off, next_off)`.
    fn func_end_addr(&self, entry_off: u32, next_off: u32) -> Result<u64> {
        let next_addr = self.text_addr(next_off)?;
        if self.text_sects.len() > 1 {
            let off = u64::from(entry_off);
            let noff = u64::from(next_off);
            for sect in &self.text_sects {
                if off >= sect.vaddr && off < sect.end && noff >= sect.end {
                    let sect_end = sect
                        .baseaddr
                        .checked_add(sect.end - sect.vaddr)
                        .ok_or_else(|| {
                            anyhow!("textsect end overflow for base {:#x}", sect.baseaddr)
                        })?;
                    return Ok(sect_end);
                }
            }
        }
        Ok(next_addr)
    }
}

/// Half-open PC-offset interval `[start_off, end_off)` mapped to a `pctab` value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PcRange {
    pub start_off: u64,
    pub end_off: u64,
    pub val: i32,
}

/// Decoded Go `runtime.stackmap` bitmap array.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct StackMap {
    pub n: i32,
    pub nbit: i32,
    pub bytedata: Vec<u8>,
}

/// Decoded Go `runtime.stackObjectRecord` paired with its `rodata` pointer bitmask.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct StackObjectRecord {
    pub off: i32,
    pub size: i32,
    pub ptr_bytes: i32,
    pub gcdata_off: u32,
    pub gcbits: Vec<u8>,
}

/// Decoded per-function Go metadata matching `ProofLib.Arm64.Go.DecodedGoFuncMeta`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DecodedGoFuncMeta {
    pub name: String,
    pub entry_addr: u64,
    pub end_addr: u64,
    pub args_size: i32,
    pub defer_return: u32,
    pub func_id: u8,
    pub flags: u8,
    pub pcsp: Vec<PcRange>,
    pub unsafe_point: Vec<PcRange>,
    pub stack_map_idx: Vec<PcRange>,
    pub args_map: Option<StackMap>,
    pub locals_map: Option<StackMap>,
    pub stack_objects: Vec<StackObjectRecord>,
}

/// Exact consumed raw byte slices for Lean's `RawGoFuncBytes` reflection check.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct RawGoFuncBytes {
    pub pcsp_bytes: Vec<u8>,
    pub unsafe_point_bytes: Vec<u8>,
    pub stack_map_idx_bytes: Vec<u8>,
    pub args_map_bytes: Option<Vec<u8>>,
    pub locals_map_bytes: Option<Vec<u8>>,
    pub stack_objects_bytes: Option<Vec<u8>>,
    pub stk_obj_gcbits: Vec<Vec<u8>>,
}

/// GC-safety classification of a Go callee (`ProofLib.Arm64.Go.CalleeKind`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum CalleeKind {
    #[default]
    Normal,
    Morestack,
    NoGc,
    GcWriteBarrier,
}

/// Return `true` when `name` is one of `runtime.gcWriteBarrier1`..`runtime.gcWriteBarrier8`
/// (the only helpers using the bespoke register-preserving ABI in `runtime/asm_arm64.s`).
pub fn is_gc_write_barrier(name: &str) -> bool {
    let base = normalize_callee_name(name);
    matches!(
        base.strip_prefix("runtime.gcWriteBarrier"),
        Some("1" | "2" | "3" | "4" | "5" | "6" | "7" | "8")
    )
}

/// Classify a callee symbol name into a [`CalleeKind`].
pub fn classify_callee(name: &str) -> CalleeKind {
    let base = normalize_callee_name(name);
    if base.starts_with("runtime.morestack") {
        CalleeKind::Morestack
    } else if is_gc_write_barrier(base) {
        CalleeKind::GcWriteBarrier
    } else if base.starts_with("runtime.duff")
        || matches!(base, "runtime.wbZero" | "runtime.wbMove")
    {
        CalleeKind::NoGc
    } else {
        CalleeKind::Normal
    }
}

/// Direct AArch64 `BL` call discovered inside a function body.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct DirectCall {
    pub pc_off: u64,
    pub target_addr: u64,
    pub target_name: Option<String>,
    pub kind: CalleeKind,
}

/// Parsed function record combining decoded metadata, instructions, CFG facts, and optional raw bytes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct GoFuncEntry {
    pub meta: DecodedGoFuncMeta,
    pub words: Vec<u32>,
    pub calls: Vec<DirectCall>,
    pub reachable: Vec<u64>,
    pub morestack_starts: Vec<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub raw: Option<RawGoFuncBytes>,
}

/// Top-level result of parsing a Go ELF64 binary's `.gopclntab`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct GoPclnReport {
    pub header: PcHeader,
    pub module: ModuleBases,
    pub functions: Vec<GoFuncEntry>,
    pub warnings: Vec<String>,
}

/// Options controlling [`parse_gopclntab`].
#[derive(Clone, Debug, Default)]
pub struct ParseOptions<'a> {
    /// Optional regex restricting which functions are decoded in detail. All `ftab` entries are
    /// still indexed first so direct `BL` targets resolve across the whole binary.
    pub func_filter: Option<&'a Regex>,
    /// Whether to retain [`RawGoFuncBytes`] on each [`GoFuncEntry`].
    pub emit_raw: bool,
}

/// Aggregate statistics computed over a [`GoPclnReport`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct GoPclnSummary {
    pub module_total_funcs: u64,
    pub funcs: usize,
    pub with_args_map: usize,
    pub with_locals_map: usize,
    pub with_stack_objects: usize,
    pub total_stack_objects: usize,
    pub with_unsafe_point: usize,
    pub with_stack_map_idx: usize,
    pub total_pcsp_ranges: usize,
    pub unsafe_ranges: usize,
    pub restart1_ranges: usize,
    pub restart2_ranges: usize,
    pub restart_at_entry_ranges: usize,
    pub total_direct_calls: usize,
    pub unresolved_direct_calls: usize,
    pub morestack_calls: usize,
    pub gc_write_barrier_calls: usize,
    pub no_gc_calls: usize,
    pub with_morestack_starts: usize,
    pub warnings: usize,
}

impl GoPclnReport {
    /// Compute summary counts over the functions present in this report.
    pub fn summary(&self) -> GoPclnSummary {
        let mut s = GoPclnSummary {
            module_total_funcs: self.header.nfunc,
            funcs: self.functions.len(),
            warnings: self.warnings.len(),
            ..GoPclnSummary::default()
        };
        for f in &self.functions {
            s.with_args_map += usize::from(f.meta.args_map.is_some());
            s.with_locals_map += usize::from(f.meta.locals_map.is_some());
            if !f.meta.stack_objects.is_empty() {
                s.with_stack_objects += 1;
                s.total_stack_objects += f.meta.stack_objects.len();
            }
            s.with_unsafe_point += usize::from(!f.meta.unsafe_point.is_empty());
            s.with_stack_map_idx += usize::from(!f.meta.stack_map_idx.is_empty());
            s.total_pcsp_ranges += f.meta.pcsp.len();
            for r in &f.meta.unsafe_point {
                match r.val {
                    UNSAFE_POINT_UNSAFE => s.unsafe_ranges += 1,
                    UNSAFE_POINT_RESTART1 => s.restart1_ranges += 1,
                    UNSAFE_POINT_RESTART2 => s.restart2_ranges += 1,
                    UNSAFE_POINT_RESTART_AT_ENTRY => s.restart_at_entry_ranges += 1,
                    _ => {}
                }
            }
            s.total_direct_calls += f.calls.len();
            for c in &f.calls {
                if c.target_name.is_none() {
                    s.unresolved_direct_calls += 1;
                }
                match c.kind {
                    CalleeKind::Morestack => s.morestack_calls += 1,
                    CalleeKind::GcWriteBarrier => s.gc_write_barrier_calls += 1,
                    CalleeKind::NoGc => s.no_gc_calls += 1,
                    CalleeKind::Normal => {}
                }
            }
            s.with_morestack_starts += usize::from(!f.morestack_starts.is_empty());
        }
        s
    }
}

// ---------------------------------------------------------------------------
// `-verifyhints` JSON Schema
// ---------------------------------------------------------------------------

/// Abstract word type matching `ProofLib.Arm64.Go.GoWordTy`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum GoWordTy {
    #[default]
    Uninit,
    Dead,
    Scalar,
    Ptr,
    GlobalPtr,
    Zero,
    StackPtr(i64),
    DerivedPtr(i64),
}

impl<'de> Deserialize<'de> for GoWordTy {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        let val = serde_json::Value::deserialize(deserializer)?;
        match val {
            serde_json::Value::String(s) => match s.as_str() {
                "uninit" => Ok(Self::Uninit),
                "dead" => Ok(Self::Dead),
                "scalar" => Ok(Self::Scalar),
                "ptr" => Ok(Self::Ptr),
                "globalPtr" => Ok(Self::GlobalPtr),
                "zero" => Ok(Self::Zero),
                other => {
                    if let Some(rest) = other.strip_prefix("stackPtr:") {
                        let off = rest.parse::<i64>().map_err(serde::de::Error::custom)?;
                        Ok(Self::StackPtr(off))
                    } else if let Some(rest) = other.strip_prefix("derivedPtr:") {
                        let base = rest.parse::<i64>().map_err(serde::de::Error::custom)?;
                        Ok(Self::DerivedPtr(base))
                    } else {
                        Err(serde::de::Error::custom(format!(
                            "unknown GoWordTy string `{other}`"
                        )))
                    }
                }
            },
            serde_json::Value::Object(map) => {
                if let Some(off) = map.get("stackPtr").and_then(serde_json::Value::as_i64) {
                    return Ok(Self::StackPtr(off));
                }
                if let Some(base) = map.get("derivedPtr").and_then(serde_json::Value::as_i64) {
                    return Ok(Self::DerivedPtr(base));
                }
                match map.get("kind").and_then(serde_json::Value::as_str) {
                    Some("stackPtr") => {
                        let off = map
                            .get("off")
                            .and_then(serde_json::Value::as_i64)
                            .ok_or_else(|| serde::de::Error::missing_field("off"))?;
                        Ok(Self::StackPtr(off))
                    }
                    Some("derivedPtr") => {
                        let base = map
                            .get("base")
                            .and_then(serde_json::Value::as_i64)
                            .ok_or_else(|| serde::de::Error::missing_field("base"))?;
                        Ok(Self::DerivedPtr(base))
                    }
                    _ => Err(serde::de::Error::custom("unsupported GoWordTy object")),
                }
            }
            _ => Err(serde::de::Error::custom(
                "expected string or object for GoWordTy",
            )),
        }
    }
}

fn null_as_default<'de, D, T>(deserializer: D) -> std::result::Result<T, D::Error>
where
    D: Deserializer<'de>,
    T: Default + Deserialize<'de>,
{
    Ok(Option::<T>::deserialize(deserializer)?.unwrap_or_default())
}

/// Register-to-type binding in a `-verifyhints` file.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct HintRegTy {
    pub reg: u64,
    pub ty: GoWordTy,
}

impl<'de> Deserialize<'de> for HintRegTy {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> std::result::Result<Self, D::Error> {
        #[derive(Deserialize, Default)]
        #[serde(rename_all = "camelCase", default)]
        struct Raw {
            reg: u64,
            ty: serde_json::Value,
            off: Option<i64>,
            base: Option<i64>,
        }
        let raw = Raw::deserialize(deserializer)?;
        let ty = match raw.ty.as_str() {
            Some("stackPtr") => GoWordTy::StackPtr(raw.off.unwrap_or(0)),
            Some("derivedPtr") => GoWordTy::DerivedPtr(raw.base.unwrap_or(0)),
            _ if raw.ty.is_null() => GoWordTy::Uninit,
            _ => serde_json::from_value(raw.ty).map_err(serde::de::Error::custom)?,
        };
        Ok(Self { reg: raw.reg, ty })
    }
}

/// Stack-slot-to-type binding in a `-verifyhints` file.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct HintSlotTy {
    #[serde(alias = "fpOffset")]
    pub off: i64,
    pub ty: GoWordTy,
}

/// Write-barrier unsafe-point region (`ProofLib.Arm64.Go.WbRegion`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct WbRegion {
    pub load_off: u64,
    pub unsafe_start: u64,
    pub unsafe_end: u64,
    /// Optional non-contiguous `[start, end)` unsafe spans when a write-barrier diamond is split
    /// across multiple PC ranges.
    #[serde(
        default,
        skip_serializing_if = "Vec::is_empty",
        deserialize_with = "null_as_default"
    )]
    pub unsafe_ranges: Vec<[u64; 2]>,
}

/// Stack-object hint entry in a `-verifyhints` file.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct HintStkObj {
    pub off: i32,
    pub size: i32,
    pub ptr_bytes: i32,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub gcdata_off: Option<u32>,
    #[serde(deserialize_with = "null_as_default")]
    pub ptr_words: Vec<u8>,
    pub gcbits: Option<Vec<u8>>,
}

impl HintStkObj {
    /// Convert to a [`StackObjectRecord`], packing `ptr_words` LSB-first when `gcbits` is absent.
    ///
    /// Trailing zero words beyond `ptr_bytes / 8` are trimmed so `gcbits` matches the runtime's
    /// `((ptr_bytes / 8) + 7) / 8` byte length while preserving any unexpected non-zero bit.
    pub fn to_record(&self) -> StackObjectRecord {
        self.to_record_with_gcdata_off(self.gcdata_off.unwrap_or(0))
    }

    /// Like [`Self::to_record`], using `fallback_gcdata_off` when the hint omits `gcdataOff`.
    pub fn to_record_with_gcdata_off(&self, fallback_gcdata_off: u32) -> StackObjectRecord {
        let gcbits = if let Some(bits) = &self.gcbits {
            bits.clone()
        } else if !self.ptr_words.is_empty() {
            let mut words = self.ptr_words.as_slice();
            if self.ptr_bytes > 0 || self.size > 0 {
                let nwords = (self.ptr_bytes.max(0) as usize) / 8;
                if words.len() > nwords && words[nwords..].iter().all(|&w| w == 0) {
                    words = &words[..nwords];
                }
            }
            let mut out = vec![0u8; words.len().div_ceil(8)];
            for (i, &w) in words.iter().enumerate() {
                if w != 0 {
                    out[i / 8] |= 1u8 << (i % 8);
                }
            }
            out
        } else if self.ptr_bytes > 0 {
            vec![0u8; ((self.ptr_bytes as usize) / 8).div_ceil(8)]
        } else {
            Vec::new()
        };
        StackObjectRecord {
            off: self.off,
            size: self.size,
            ptr_bytes: self.ptr_bytes,
            gcdata_off: self.gcdata_off.unwrap_or(fallback_gcdata_off),
            gcbits,
        }
    }
}

/// Call-site ABI hint entry in a `-verifyhints` file.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct HintCall {
    pub pc_off: u64,
    pub callee: String,
    pub kind: Option<CalleeKind>,
    pub stack_map_idx: Option<i32>,
    #[serde(deserialize_with = "null_as_default")]
    pub in_regs: Vec<HintRegTy>,
    #[serde(deserialize_with = "null_as_default")]
    pub out_regs: Vec<HintRegTy>,
}

/// Merged call-site ABI record matching `ProofLib.Arm64.Go.CalleeAbi`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct CalleeAbi {
    pub pc_off: u64,
    pub target: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub target_name: Option<String>,
    pub kind: CalleeKind,
    pub in_regs: Vec<HintRegTy>,
    pub out_regs: Vec<HintRegTy>,
}

/// Abstract register and stack-slot state matching `ProofLib.Arm64.Go.AbsState`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct AbsState {
    pub regs: Vec<HintRegTy>,
    pub slots: Vec<HintSlotTy>,
}

/// Block invariant entry matching `ProofLib.Arm64.Go.BlockInv`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct BlockInv {
    pub pc_off: u64,
    pub state: AbsState,
}

/// Per-function compiler hint payload emitted by `-verifyhints`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct GoVerifyHint {
    pub func: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub frame_size: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub args_size: Option<i64>,
    #[serde(deserialize_with = "null_as_default")]
    pub entry_regs: Vec<HintRegTy>,
    #[serde(deserialize_with = "null_as_default")]
    pub entry_slots: Vec<HintSlotTy>,
    #[serde(deserialize_with = "null_as_default")]
    pub ret_regs: Vec<HintRegTy>,
    #[serde(deserialize_with = "null_as_default")]
    pub stk_objs: Vec<HintStkObj>,
    #[serde(deserialize_with = "null_as_default")]
    pub wb_regions: Vec<WbRegion>,
    #[serde(deserialize_with = "null_as_default")]
    pub calls: Vec<HintCall>,
    /// Extra informational fields (e.g. `slots`, `blocks`, `mergeGroups`, `goVersion`, `pkg`).
    #[serde(flatten)]
    pub extra: BTreeMap<String, serde_json::Value>,
}

/// Candidate `-verifyhints` records grouped by Go function symbol name.
pub type HintMap = BTreeMap<String, Vec<GoVerifyHint>>;

impl GoVerifyHint {
    /// Whether two hints agree on all fields consumed during matching and Lean emission, ignoring
    /// informational entries in [`Self::extra`].
    pub fn eq_core(&self, other: &Self) -> bool {
        self.func == other.func
            && self.frame_size == other.frame_size
            && self.args_size == other.args_size
            && self.entry_regs == other.entry_regs
            && self.entry_slots == other.entry_slots
            && self.ret_regs == other.ret_regs
            && self.stk_objs == other.stk_objs
            && self.wb_regions == other.wb_regions
            && self.calls == other.calls
    }

    /// Whether two hints are identical except for `extra["pkg"]` (e.g. `DUPOK` symbols emitted by
    /// multiple packages).
    pub fn eq_ignoring_pkg(&self, other: &Self) -> bool {
        self.eq_core(other)
            && self
                .extra
                .iter()
                .filter(|(k, _)| k.as_str() != "pkg")
                .eq(other.extra.iter().filter(|(k, _)| k.as_str() != "pkg"))
    }
}

fn normalize_callee_name(name: &str) -> &str {
    name.strip_suffix(".abi0")
        .or_else(|| name.strip_suffix(".abiinternal"))
        .unwrap_or(name)
}

/// Select the best-matching [`GoVerifyHint`] for `func` among `candidates`.
///
/// Ranks candidates by `frameSize == max(pcsp.val)`, `argsSize == func.meta.args_size`, and direct
/// `BL` call `(pc_off, callee)` / `pc_off` agreement (exact match, then overlap count). If
/// multiple candidates still tie, those differing only in informational `extra` metadata pick the
/// first deterministically with a warning; ties that disagree on emitted/core fields return an
/// error.
pub fn select_hint<'a>(
    func: &GoFuncEntry,
    candidates: &'a [GoVerifyHint],
    warnings: &mut Vec<String>,
) -> Result<Option<&'a GoVerifyHint>> {
    match candidates {
        [] => return Ok(None),
        [only] => return Ok(Some(only)),
        _ => {}
    }
    let max_pcsp = func
        .meta
        .pcsp
        .iter()
        .map(|r| i64::from(r.val))
        .max()
        .unwrap_or(0);
    let func_args = i64::from(func.meta.args_size);
    let func_call_offs: BTreeSet<u64> = func.calls.iter().map(|c| c.pc_off).collect();
    let func_call_pairs: BTreeSet<(u64, &str)> = func
        .calls
        .iter()
        .map(|c| {
            (
                c.pc_off,
                normalize_callee_name(c.target_name.as_deref().unwrap_or("")),
            )
        })
        .collect();

    let score = |h: &GoVerifyHint| -> (bool, bool, bool, bool, usize, usize) {
        let fs_ok = h.frame_size == Some(max_pcsp);
        let as_ok = h.args_size == Some(func_args);
        let h_offs: BTreeSet<u64> = h.calls.iter().map(|c| c.pc_off).collect();
        let h_pairs: BTreeSet<(u64, &str)> = h
            .calls
            .iter()
            .map(|c| (c.pc_off, normalize_callee_name(&c.callee)))
            .collect();
        let exact_pairs = h_pairs == func_call_pairs;
        let exact_offs = h_offs == func_call_offs;
        let pair_hits = h_pairs.intersection(&func_call_pairs).count();
        let off_hits = h_offs.intersection(&func_call_offs).count();
        (fs_ok, as_ok, exact_pairs, exact_offs, pair_hits, off_hits)
    };

    let mut best_score = None;
    let mut tied: Vec<&GoVerifyHint> = Vec::new();
    for cand in candidates {
        let sc = score(cand);
        match best_score {
            None => {
                best_score = Some(sc);
                tied.push(cand);
            }
            Some(best) if sc > best => {
                best_score = Some(sc);
                tied.clear();
                tied.push(cand);
            }
            Some(best) if sc == best => tied.push(cand),
            Some(_) => {}
        }
    }

    let first = tied[0];
    if tied.len() > 1 {
        if tied[1..].iter().all(|other| first.eq_core(other)) {
            warnings.push(format!(
                "`{}` ({:#x}): {} hint candidates tied and differ only in extra metadata; using first",
                func.meta.name,
                func.meta.entry_addr,
                tied.len()
            ));
        } else {
            bail!(
                "ambiguous conflicting hint entries for `{}` ({:#x}): {} of {} candidates tied \
                 (max_pcsp={max_pcsp}, argsSize={func_args})",
                func.meta.name,
                func.meta.entry_addr,
                tied.len(),
                candidates.len()
            );
        }
    }
    Ok(Some(first))
}

/// Resolve one optional [`GoVerifyHint`] per function entry in `report` (in order).
pub fn resolve_report_hints<'a>(
    report: &GoPclnReport,
    hints: &'a HintMap,
    warnings: &mut Vec<String>,
) -> Result<Vec<Option<&'a GoVerifyHint>>> {
    report
        .functions
        .iter()
        .map(|f| match hints.get(&f.meta.name) {
            Some(cands) => select_hint(f, cands, warnings),
            None => Ok(None),
        })
        .collect()
}

/// Parse one `-verifyhints` JSON document (a single object, an array, or `{"funcs":[...]}`).
pub fn parse_verify_hints_json(text: &str) -> Result<Vec<GoVerifyHint>> {
    let val: serde_json::Value = serde_json::from_str(text).context("invalid JSON")?;
    let hints = match val {
        serde_json::Value::Array(_) => serde_json::from_value::<Vec<GoVerifyHint>>(val)?,
        serde_json::Value::Object(ref map) if !map.contains_key("func") => {
            if let Some(arr) = map.get("funcs").or_else(|| map.get("functions")) {
                serde_json::from_value::<Vec<GoVerifyHint>>(arr.clone())?
            } else {
                bail!("hint JSON object is missing `func` (or `funcs` / `functions`)");
            }
        }
        serde_json::Value::Object(_) => vec![serde_json::from_value::<GoVerifyHint>(val)?],
        _ => bail!("expected JSON object or array of GoVerifyHint"),
    };
    for h in &hints {
        if h.func.is_empty() {
            bail!("hint entry has empty `func` name");
        }
    }
    Ok(hints)
}

/// Merge parsed direct `BL` calls with optional `-verifyhints` call records, sorted by `pc_off`.
pub fn merge_callees(calls: &[DirectCall], hint: Option<&GoVerifyHint>) -> Vec<CalleeAbi> {
    let mut hint_by_off: BTreeMap<u64, &HintCall> = BTreeMap::new();
    if let Some(h) = hint {
        for hc in &h.calls {
            hint_by_off.entry(hc.pc_off).or_insert(hc);
        }
    }
    let mut out = Vec::with_capacity(calls.len());
    for c in calls {
        let hc = hint_by_off.remove(&c.pc_off);
        let target_name = c.target_name.clone().or_else(|| {
            hc.filter(|h| !h.callee.is_empty())
                .map(|h| h.callee.clone())
        });
        let kind = match hc.and_then(|h| h.kind) {
            Some(CalleeKind::GcWriteBarrier)
                if c.target_name.is_some() && c.kind != CalleeKind::GcWriteBarrier =>
            {
                CalleeKind::NoGc
            }
            Some(k) => k,
            None => c.kind,
        };
        out.push(CalleeAbi {
            pc_off: c.pc_off,
            target: Some(c.target_addr),
            target_name,
            kind,
            in_regs: hc.map(|h| h.in_regs.clone()).unwrap_or_default(),
            out_regs: hc.map(|h| h.out_regs.clone()).unwrap_or_default(),
        });
    }
    for hc in hint_by_off.into_values() {
        out.push(CalleeAbi {
            pc_off: hc.pc_off,
            target: None,
            target_name: (!hc.callee.is_empty()).then(|| hc.callee.clone()),
            kind: hc.kind.unwrap_or_else(|| classify_callee(&hc.callee)),
            in_regs: hc.in_regs.clone(),
            out_regs: hc.out_regs.clone(),
        });
    }
    out.sort_by_key(|c| c.pc_off);
    out
}

// ---------------------------------------------------------------------------
// Low-Level Byte & `pctab` / `stackmap` Decoders
// ---------------------------------------------------------------------------

fn read_u32_le(buf: &[u8], off: usize, what: &str) -> Result<u32> {
    let end = off
        .checked_add(4)
        .ok_or_else(|| anyhow!("{what}: offset overflow"))?;
    let slice = buf
        .get(off..end)
        .ok_or_else(|| anyhow!("{what}: truncated at offset {off} (len {})", buf.len()))?;
    Ok(u32::from_le_bytes(slice.try_into().unwrap()))
}

fn read_i32_le(buf: &[u8], off: usize, what: &str) -> Result<i32> {
    Ok(read_u32_le(buf, off, what)? as i32)
}

fn read_u64_le(buf: &[u8], off: usize, what: &str) -> Result<u64> {
    let end = off
        .checked_add(8)
        .ok_or_else(|| anyhow!("{what}: offset overflow"))?;
    let slice = buf
        .get(off..end)
        .ok_or_else(|| anyhow!("{what}: truncated at offset {off} (len {})", buf.len()))?;
    Ok(u64::from_le_bytes(slice.try_into().unwrap()))
}

fn read_cstr(buf: &[u8], off: usize, what: &str) -> Result<String> {
    let tail = buf
        .get(off..)
        .ok_or_else(|| anyhow!("{what}: offset {off} out of bounds (len {})", buf.len()))?;
    let nul = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| anyhow!("{what}: unterminated string at offset {off}"))?;
    Ok(String::from_utf8_lossy(&tail[..nul]).into_owned())
}

/// Read an unsigned 32-bit LEB128 varint, returning `(bytes_read, value)`.
pub fn read_varint_u32(buf: &[u8]) -> Result<(usize, u32)> {
    let mut val = 0u32;
    let mut shift = 0u32;
    for (i, &b) in buf.iter().enumerate() {
        if shift == 28 && b > 0x0f {
            bail!("pctab varint overflows u32 at byte {i} ({b:#04x})");
        }
        val |= u32::from(b & 0x7f) << shift;
        if b & 0x80 == 0 {
            return Ok((i + 1, val));
        }
        shift += 7;
    }
    bail!("truncated pctab varint (len {})", buf.len());
}

/// Decode a Go `pctab` table starting at `off` (`0` denotes an absent table).
///
/// Returns the decoded [`PcRange`] list and the exact consumed byte slice (including the
/// terminating `0x00` byte when `off != 0`).
pub fn decode_pctab(pctab: &[u8], off: u32, min_lc: u8) -> Result<(Vec<PcRange>, Vec<u8>)> {
    if off == 0 {
        return Ok((Vec::new(), Vec::new()));
    }
    if min_lc == 0 {
        bail!("pcHeader minLC must be non-zero");
    }
    let start = usize::try_from(off).context("pctab offset overflow")?;
    if start >= pctab.len() {
        bail!(
            "pctab offset {start:#x} out of bounds (len {:#x})",
            pctab.len()
        );
    }
    let mut pos = start;
    let mut val: i32 = -1;
    let mut pc: u64 = 0;
    let mut first = true;
    let mut ranges = Vec::new();
    loop {
        // Match Go's `runtime.step` (`runtime/symtab.go`): test the raw leading byte `p[0] == 0`
        // before calling `readvarint`, so a non-canonical `0x80 0x00` decodes as a delta-0 entry
        // rather than terminating the stream (matching `ProofLib.Arm64.Go.decodePctab`).
        if !first && pctab.get(pos) == Some(&0) {
            pos += 1;
            break;
        }
        let (n_val, uvdelta) = read_varint_u32(&pctab[pos..])
            .with_context(|| format!("pctab uvdelta at {pos:#x} (table {start:#x})"))?;
        pos += n_val;
        let mask = 0u32.wrapping_sub(uvdelta & 1);
        let delta = (mask ^ (uvdelta >> 1)) as i32;
        val = val.wrapping_add(delta);

        let (n_pc, pcdelta) = read_varint_u32(&pctab[pos..])
            .with_context(|| format!("pctab pcdelta at {pos:#x} (table {start:#x})"))?;
        pos += n_pc;
        let step_bytes = u64::from(pcdelta)
            .checked_mul(u64::from(min_lc))
            .ok_or_else(|| anyhow!("pctab pcdelta overflow at {start:#x}"))?;
        let next_pc = pc
            .checked_add(step_bytes)
            .ok_or_else(|| anyhow!("pctab pc overflow at {start:#x}"))?;
        ranges.push(PcRange {
            start_off: pc,
            end_off: next_pc,
            val,
        });
        pc = next_pc;
        first = false;
    }
    Ok((ranges, pctab[start..pos].to_vec()))
}

/// Parse a 64-bit little-endian Go `pcHeader` from the start of `.gopclntab`.
pub fn parse_pc_header(pcln: &[u8]) -> Result<PcHeader> {
    if pcln.len() < PC_HEADER_SIZE {
        bail!(
            ".gopclntab too small for 64-bit pcHeader: {} < {PC_HEADER_SIZE}",
            pcln.len()
        );
    }
    let magic = read_u32_le(pcln, 0, "pcHeader.magic")?;
    if magic != GO120_PCLNTAB_MAGIC && magic != GO118_PCLNTAB_MAGIC {
        bail!(
            "unsupported .gopclntab magic {magic:#010x} (expected {GO120_PCLNTAB_MAGIC:#010x} or {GO118_PCLNTAB_MAGIC:#010x})"
        );
    }
    let pad1 = pcln[4];
    let pad2 = pcln[5];
    if pad1 != 0 || pad2 != 0 {
        bail!("invalid pcHeader padding bytes: ({pad1}, {pad2})");
    }
    let min_lc = pcln[6];
    if min_lc == 0 {
        bail!("invalid pcHeader minLC: 0");
    }
    let ptr_size = pcln[7];
    if ptr_size != 8 {
        bail!("unsupported pcHeader ptrSize {ptr_size} (expected 8)");
    }
    let hdr = PcHeader {
        magic,
        min_lc,
        ptr_size,
        nfunc: read_u64_le(pcln, 8, "pcHeader.nfunc")?,
        nfiles: read_u64_le(pcln, 16, "pcHeader.nfiles")?,
        text_start: read_u64_le(pcln, 24, "pcHeader.textStart")?,
        funcname_offset: read_u64_le(pcln, 32, "pcHeader.funcnameOffset")?,
        cu_offset: read_u64_le(pcln, 40, "pcHeader.cuOffset")?,
        filetab_offset: read_u64_le(pcln, 48, "pcHeader.filetabOffset")?,
        pctab_offset: read_u64_le(pcln, 56, "pcHeader.pctabOffset")?,
        pcln_offset: read_u64_le(pcln, 64, "pcHeader.pclnOffset")?,
    };
    let len = pcln.len() as u64;
    for (label, off) in [
        ("funcnameOffset", hdr.funcname_offset),
        ("cuOffset", hdr.cu_offset),
        ("filetabOffset", hdr.filetab_offset),
        ("pctabOffset", hdr.pctab_offset),
        ("pclnOffset", hdr.pcln_offset),
    ] {
        if off > len {
            bail!("pcHeader.{label} {off:#x} exceeds .gopclntab size {len:#x}");
        }
    }
    let ftab_bytes = hdr
        .nfunc
        .checked_add(1)
        .and_then(|n| n.checked_mul(FUNCTAB_ENTRY_SIZE as u64))
        .ok_or_else(|| anyhow!("ftab size overflow for nfunc={}", hdr.nfunc))?;
    if hdr
        .pcln_offset
        .checked_add(ftab_bytes)
        .is_none_or(|e| e > len)
    {
        bail!(
            "ftab ({} entries at {:#x}) exceeds .gopclntab size {len:#x}",
            hdr.nfunc + 1,
            hdr.pcln_offset
        );
    }
    Ok(hdr)
}

/// Decode a `runtime.stackmap` header and its bitmap bytes from a slice starting at the record.
pub fn parse_stackmap_bytes(buf: &[u8]) -> Result<(StackMap, Vec<u8>)> {
    let n = read_i32_le(buf, 0, "stackmap.n")?;
    let nbit = read_i32_le(buf, 4, "stackmap.nbit")?;
    let total = stackmap_total_len(n, nbit)?;
    let raw = buf
        .get(..total)
        .ok_or_else(|| anyhow!("stackmap truncated: need {total} bytes, have {}", buf.len()))?;
    Ok((
        StackMap {
            n,
            nbit,
            bytedata: raw[8..].to_vec(),
        },
        raw.to_vec(),
    ))
}

fn stackmap_total_len(n: i32, nbit: i32) -> Result<usize> {
    if n < 0 || nbit < 0 {
        bail!("negative stackmap dimensions: n={n}, nbit={nbit}");
    }
    let bytes_per_map = (nbit as usize).div_ceil(8);
    let data_len = (n as usize)
        .checked_mul(bytes_per_map)
        .ok_or_else(|| anyhow!("stackmap byte length overflow: n={n}, nbit={nbit}"))?;
    8usize
        .checked_add(data_len)
        .ok_or_else(|| anyhow!("stackmap total length overflow"))
}

// ---------------------------------------------------------------------------
// ELF64 View & `moduledata` Resolution
// ---------------------------------------------------------------------------

struct MemRegion<'a> {
    vaddr: u64,
    data: &'a [u8],
}

struct SectionInfo<'a> {
    name: String,
    vaddr: u64,
    flags: u64,
    data: &'a [u8],
}

struct ElfView<'a> {
    machine: u16,
    segments: Vec<MemRegion<'a>>,
    sections: Vec<SectionInfo<'a>>,
    symbols: BTreeMap<String, u64>,
    /// Applied `R_X86_64_RELATIVE` / `R_AARCH64_RELATIVE` 64-bit pointer overlays from `SHT_RELA`
    /// (needed for `ld.lld`-linked Go PIE `ET_DYN` binaries where in-file section bytes are zero).
    rel_u64: BTreeMap<u64, u64>,
}

impl<'a> ElfView<'a> {
    fn parse(bytes: &'a [u8]) -> Result<Self> {
        let hdr = elf::FileHeader64::<Endianness>::parse(bytes)
            .map_err(|e| anyhow!("invalid ELF64 header: {e}"))?;
        let endian = hdr
            .endian()
            .map_err(|e| anyhow!("invalid ELF64 endianness: {e}"))?;
        if endian != Endianness::Little {
            bail!("unsupported ELF64 endianness (expected little-endian)");
        }
        let machine = hdr.e_machine.get(endian);

        let mut segments = Vec::new();
        let phdrs = hdr
            .program_headers(endian, bytes)
            .map_err(|e| anyhow!("failed to read ELF64 program headers: {e}"))?;
        for ph in phdrs {
            if ph.p_type.get(endian) != elf::PT_LOAD {
                continue;
            }
            let data = ph.data(endian, bytes).map_err(|_| {
                anyhow!(
                    "PT_LOAD segment at {:#x} out of bounds",
                    ph.p_vaddr.get(endian)
                )
            })?;
            segments.push(MemRegion {
                vaddr: ph.p_vaddr.get(endian),
                data,
            });
        }

        let sh_table = hdr
            .sections(endian, bytes)
            .map_err(|e| anyhow!("failed to read ELF64 section headers: {e}"))?;
        let mut sections = Vec::new();
        for sh in sh_table.iter() {
            if sh.sh_type(endian) != elf::SHT_PROGBITS {
                continue;
            }
            let flags = sh.sh_flags(endian).0;
            if flags & elf::SHF_ALLOC.0 == 0 {
                continue;
            }
            let name_bytes = sh_table
                .section_name(endian, sh)
                .map_err(|e| anyhow!("failed to read section name: {e}"))?;
            let name = String::from_utf8_lossy(name_bytes).into_owned();
            let data = sh
                .data(endian, bytes)
                .map_err(|e| anyhow!("failed to read section `{name}`: {e}"))?;
            sections.push(SectionInfo {
                name,
                vaddr: sh.sh_addr(endian),
                flags,
                data,
            });
        }

        let mut symbols = BTreeMap::new();
        if let Ok(symtab) = sh_table.symbols(endian, bytes, elf::SHT_SYMTAB) {
            for sym in symtab.symbols() {
                if sym.st_shndx(endian) == elf::SHN_UNDEF {
                    continue;
                }
                if let Ok(raw) = symtab.symbol_name(endian, sym)
                    && let Ok(name) = std::str::from_utf8(raw)
                    && !name.is_empty()
                {
                    symbols
                        .entry(name.to_string())
                        .or_insert(sym.st_value(endian));
                }
            }
        }

        let mut rel_u64 = BTreeMap::new();
        let relative_rtype = match machine {
            elf::EM_X86_64 => Some(elf::R_X86_64_RELATIVE),
            elf::EM_AARCH64 => Some(elf::R_AARCH64_RELATIVE),
            _ => None,
        };
        if let Some(rel_ty) = relative_rtype {
            for sh in sh_table.iter() {
                if sh.sh_type(endian) != elf::SHT_RELA {
                    continue;
                }
                if let Ok(Some((relas, _))) = sh.rela(endian, bytes) {
                    for r in relas {
                        if r.r_type(endian, false) == rel_ty {
                            rel_u64.insert(r.r_offset(endian), r.r_addend(endian) as u64);
                        }
                    }
                }
            }
        }

        Ok(Self {
            machine: machine.0,
            segments,
            sections,
            symbols,
            rel_u64,
        })
    }

    fn section(&self, name: &str) -> Option<&SectionInfo<'a>> {
        self.sections.iter().find(|s| s.name == name)
    }

    fn try_read_raw(&self, vaddr: u64, len: usize) -> Option<&'a [u8]> {
        if len == 0 {
            return Some(&[]);
        }
        let lookup = |base: u64, data: &'a [u8]| -> Option<&'a [u8]> {
            let off = usize::try_from(vaddr.checked_sub(base)?).ok()?;
            let end = off.checked_add(len)?;
            data.get(off..end)
        };
        for seg in &self.segments {
            if let Some(s) = lookup(seg.vaddr, seg.data) {
                return Some(s);
            }
        }
        for sec in &self.sections {
            if let Some(s) = lookup(sec.vaddr, sec.data) {
                return Some(s);
            }
        }
        None
    }

    fn apply_rel_overlays(&self, vaddr: u64, raw: &'a [u8]) -> Cow<'a, [u8]> {
        if self.rel_u64.is_empty() || raw.is_empty() {
            return Cow::Borrowed(raw);
        }
        let range_start = vaddr.saturating_sub(7);
        let range_end = vaddr.saturating_add(raw.len() as u64);
        let mut iter = self.rel_u64.range(range_start..range_end).peekable();
        if iter.peek().is_none() {
            return Cow::Borrowed(raw);
        }
        let mut owned = raw.to_vec();
        for (&r_off, &val) in iter {
            let bytes = val.to_le_bytes();
            for (bi, &b) in bytes.iter().enumerate() {
                let addr = r_off.wrapping_add(bi as u64);
                if addr >= vaddr && addr < range_end {
                    owned[(addr - vaddr) as usize] = b;
                }
            }
        }
        Cow::Owned(owned)
    }

    fn try_read(&self, vaddr: u64, len: usize) -> Option<Cow<'a, [u8]>> {
        let raw = self.try_read_raw(vaddr, len)?;
        Some(self.apply_rel_overlays(vaddr, raw))
    }

    fn read_slice(&self, vaddr: u64, len: usize, what: &str) -> Result<Cow<'a, [u8]>> {
        self.try_read(vaddr, len).ok_or_else(|| {
            anyhow!("{what}: unmapped or truncated virtual range {vaddr:#x}..+{len:#x}")
        })
    }

    fn is_mapped_addr(&self, vaddr: u64) -> bool {
        vaddr != 0 && self.try_read_raw(vaddr, 1).is_some()
    }
}

struct ResolvedModule {
    bases: ModuleBases,
    funcnametab_len: Option<usize>,
    pctab_len: Option<usize>,
}

fn moduledata_header_matches(buf: &[u8], pcln_vaddr: u64, hdr: &PcHeader) -> bool {
    let Ok(pc_hdr) = read_u64_le(buf, MD_PC_HEADER, "md.pcHeader") else {
        return false;
    };
    let Ok(fn_ptr) = read_u64_le(buf, MD_FUNCNAMETAB_PTR, "md.funcnametab.ptr") else {
        return false;
    };
    let Ok(ftab_ptr) = read_u64_le(buf, MD_FTAB_PTR, "md.ftab.ptr") else {
        return false;
    };
    let Ok(ftab_len) = read_u64_le(buf, MD_FTAB_LEN, "md.ftab.len") else {
        return false;
    };
    pc_hdr == pcln_vaddr
        && pcln_vaddr.checked_add(hdr.funcname_offset) == Some(fn_ptr)
        && pcln_vaddr.checked_add(hdr.pcln_offset) == Some(ftab_ptr)
        && hdr.nfunc.checked_add(1) == Some(ftab_len)
}

fn read_textsectmap(view: &ElfView<'_>, md_vaddr: u64, slice_off: usize) -> Result<Vec<TextSect>> {
    let Some(hdr) = view.try_read(md_vaddr + slice_off as u64, 24) else {
        return Ok(Vec::new());
    };
    let ptr = read_u64_le(&hdr, 0, "textsectmap.ptr")?;
    let len = read_u64_le(&hdr, 8, "textsectmap.len")?;
    let cap = read_u64_le(&hdr, 16, "textsectmap.cap")?;
    if len == 0 {
        return Ok(Vec::new());
    }
    if ptr == 0 || len > cap || len > MAX_TEXTSECTS as u64 {
        bail!("invalid moduledata.textsectmap slice (ptr={ptr:#x}, len={len}, cap={cap})");
    }
    let count = len as usize;
    let raw = view.read_slice(ptr, count * TEXTSECT_SIZE, "moduledata.textsectmap")?;
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let b = i * TEXTSECT_SIZE;
        let vaddr = read_u64_le(&raw, b, "textsect.vaddr")?;
        let end = read_u64_le(&raw, b + 8, "textsect.end")?;
        let baseaddr = read_u64_le(&raw, b + 16, "textsect.baseaddr")?;
        if end < vaddr {
            bail!("invalid textsect[{i}]: end {end:#x} < vaddr {vaddr:#x}");
        }
        out.push(TextSect {
            vaddr,
            end,
            baseaddr,
        });
    }
    Ok(out)
}

fn parse_moduledata_at(
    view: &ElfView<'_>,
    md_vaddr: u64,
    source: ModuleDataSource,
    pcln_vaddr: u64,
    pcln_size: u64,
    hdr: &PcHeader,
) -> Result<ResolvedModule> {
    let is_go118 = hdr.magic == GO118_PCLNTAB_MAGIC;
    let buf = if is_go118 {
        view.try_read(md_vaddr, MD_MIN_SIZE_118)
    } else {
        view.try_read(md_vaddr, MD_MIN_SIZE_127)
            .or_else(|| view.try_read(md_vaddr, MD_MIN_SIZE_120))
    }
    .ok_or_else(|| anyhow!("moduledata at {md_vaddr:#x} is truncated or unmapped"))?;
    if !moduledata_header_matches(&buf, pcln_vaddr, hdr) {
        bail!("moduledata at {md_vaddr:#x} does not match .gopclntab header at {pcln_vaddr:#x}");
    }
    let pcln_end = pcln_vaddr.saturating_add(pcln_size);
    let minpc = read_u64_le(&buf, MD_MINPC, "md.minpc")?;
    let maxpc = read_u64_le(&buf, MD_MAXPC, "md.maxpc")?;
    let text = read_u64_le(&buf, MD_TEXT, "md.text")?;
    let etext = read_u64_le(&buf, MD_ETEXT, "md.etext")?;
    let fn_len = usize::try_from(read_u64_le(&buf, MD_FUNCNAMETAB_LEN, "md.funcnametab.len")?).ok();
    let pc_len = usize::try_from(read_u64_le(&buf, MD_PCTAB_LEN, "md.pctab.len")?).ok();

    let (layout, rodata, gofunc, epclntab, textsect_off) = if is_go118 {
        let r118 = read_u64_le(&buf, MD_RODATA_118, "md.rodata(1.18)")?;
        let g118 = read_u64_le(&buf, MD_GOFUNC_118, "md.gofunc(1.18)")?;
        ("go1.18-1.19", r118, g118, pcln_end, MD_TEXTSECTMAP_118)
    } else if buf.len() >= MD_MIN_SIZE_127 {
        let r127 = read_u64_le(&buf, MD_RODATA_127, "md.rodata")?;
        let g127 = read_u64_le(&buf, MD_GOFUNC_127, "md.gofunc")?;
        let e127 = read_u64_le(&buf, MD_EPCLNTAB_127, "md.epclntab")?;
        let r120 = read_u64_le(&buf, MD_RODATA_120, "md.rodata(1.20)")?;
        let g120 = read_u64_le(&buf, MD_GOFUNC_120, "md.gofunc(1.20)")?;
        let looks_127 = e127 == pcln_end
            || (view.is_mapped_addr(r127) && view.is_mapped_addr(g127))
            || view.symbols.get("go:func.*").copied() == Some(g127);
        let looks_120 = !looks_127
            && view.is_mapped_addr(r120)
            && view.is_mapped_addr(g120)
            && !view.is_mapped_addr(r127)
            && !view.is_mapped_addr(g127);
        if looks_120 {
            ("go1.20-1.26", r120, g120, pcln_end, MD_TEXTSECTMAP_120)
        } else {
            ("go1.27-1.28", r127, g127, e127, MD_TEXTSECTMAP_127)
        }
    } else {
        let r120 = read_u64_le(&buf, MD_RODATA_120, "md.rodata(1.20)")?;
        let g120 = read_u64_le(&buf, MD_GOFUNC_120, "md.gofunc(1.20)")?;
        ("go1.20-1.26", r120, g120, pcln_end, MD_TEXTSECTMAP_120)
    };

    let text_sects = read_textsectmap(view, md_vaddr, textsect_off)?;
    Ok(ResolvedModule {
        bases: ModuleBases {
            source,
            layout: layout.to_string(),
            moduledata_vaddr: Some(md_vaddr),
            pclntab_vaddr: pcln_vaddr,
            pclntab_size: pcln_size,
            minpc,
            maxpc,
            text,
            etext,
            rodata,
            gofunc,
            epclntab,
            text_sects,
        },
        funcnametab_len: fn_len.filter(|&n| n > 0),
        pctab_len: pc_len.filter(|&n| n > 0),
    })
}

fn scan_for_moduledata(view: &ElfView<'_>, pcln_vaddr: u64, hdr: &PcHeader) -> Option<u64> {
    let preferred = [".noptrdata", ".data", ".data.rel.ro"];
    let mut candidates: Vec<&SectionInfo<'_>> = Vec::new();
    for name in preferred {
        if let Some(sec) = view.section(name) {
            candidates.push(sec);
        }
    }
    for sec in &view.sections {
        if !preferred.contains(&sec.name.as_str()) && (sec.flags & elf::SHF_WRITE.0) != 0 {
            candidates.push(sec);
        }
    }
    let min_md_size = if hdr.magic == GO118_PCLNTAB_MAGIC {
        MD_MIN_SIZE_118
    } else {
        MD_MIN_SIZE_120
    };
    let needle = pcln_vaddr.to_le_bytes();
    for sec in candidates {
        let data = view.apply_rel_overlays(sec.vaddr, sec.data);
        let align_pad = (8 - (sec.vaddr % 8)) % 8;
        let mut off = align_pad as usize;
        while off + min_md_size <= data.len() {
            if data[off..off + 8] == needle
                && moduledata_header_matches(&data[off..], pcln_vaddr, hdr)
            {
                return Some(sec.vaddr + off as u64);
            }
            off += 8;
        }
    }
    None
}

fn resolve_module(
    view: &ElfView<'_>,
    pcln_vaddr: u64,
    pcln_size: u64,
    hdr: &PcHeader,
    warnings: &mut Vec<String>,
) -> Result<ResolvedModule> {
    let resolved = if let Some(&sym_addr) = view.symbols.get("runtime.firstmoduledata") {
        parse_moduledata_at(
            view,
            sym_addr,
            ModuleDataSource::Symbol,
            pcln_vaddr,
            pcln_size,
            hdr,
        )?
    } else if let Some(sec) = view.section(".go.module")
        && let Ok(md) = parse_moduledata_at(
            view,
            sec.vaddr,
            ModuleDataSource::GoModuleSection,
            pcln_vaddr,
            pcln_size,
            hdr,
        )
    {
        md
    } else if let Some(scan_addr) = scan_for_moduledata(view, pcln_vaddr, hdr) {
        parse_moduledata_at(
            view,
            scan_addr,
            ModuleDataSource::SectionScan,
            pcln_vaddr,
            pcln_size,
            hdr,
        )?
    } else {
        let text_sec = view.section(".text");
        let text = view
            .symbols
            .get("runtime.text")
            .copied()
            .or_else(|| text_sec.map(|s| s.vaddr))
            .or_else(|| (hdr.text_start != 0).then_some(hdr.text_start))
            .ok_or_else(|| anyhow!("cannot locate moduledata or runtime.text / .text base"))?;
        let etext = view
            .symbols
            .get("runtime.etext")
            .copied()
            .or_else(|| text_sec.map(|s| s.vaddr + s.data.len() as u64))
            .unwrap_or(0);
        let rodata = view
            .symbols
            .get("runtime.rodata")
            .copied()
            .or_else(|| view.section(".rodata").map(|s| s.vaddr))
            .unwrap_or(0);
        let gofunc = view
            .symbols
            .get("go:func.*")
            .or_else(|| view.symbols.get("go.func.*"))
            .copied()
            .unwrap_or(0);
        let epclntab = view
            .symbols
            .get("runtime.epclntab")
            .copied()
            .unwrap_or_else(|| pcln_vaddr.saturating_add(pcln_size));
        warnings.push("moduledata not found; fell back to ELF symbols/sections".to_string());
        ResolvedModule {
            bases: ModuleBases {
                source: ModuleDataSource::SymbolFallback,
                layout: "symbol-fallback".to_string(),
                moduledata_vaddr: None,
                pclntab_vaddr: pcln_vaddr,
                pclntab_size: pcln_size,
                minpc: text,
                maxpc: etext,
                text,
                etext,
                rodata,
                gofunc,
                epclntab,
                text_sects: Vec::new(),
            },
            funcnametab_len: None,
            pctab_len: None,
        }
    };

    if resolved.bases.moduledata_vaddr.is_some() {
        let checks = [
            ("runtime.text", resolved.bases.text),
            ("runtime.etext", resolved.bases.etext),
            ("runtime.rodata", resolved.bases.rodata),
            ("go:func.*", resolved.bases.gofunc),
            ("go.func.*", resolved.bases.gofunc),
        ];
        for (sym, got) in checks {
            if let Some(&want) = view.symbols.get(sym)
                && want != got
            {
                warnings.push(format!(
                    "moduledata mismatch for `{sym}`: moduledata={got:#x}, symtab={want:#x}"
                ));
            }
        }
        if resolved.bases.layout == "go1.27-1.28"
            && let Some(&want) = view.symbols.get("runtime.epclntab")
            && want != resolved.bases.epclntab
        {
            warnings.push(format!(
                "moduledata mismatch for `runtime.epclntab`: moduledata={:#x}, symtab={want:#x}",
                resolved.bases.epclntab
            ));
        }
    }
    Ok(resolved)
}

// ---------------------------------------------------------------------------
// `FUNCDATA` & AArch64 Body Analysis
// ---------------------------------------------------------------------------

fn read_stackmap(view: &ElfView<'_>, vaddr: u64, what: &str) -> Result<(StackMap, Vec<u8>)> {
    let hdr = view.read_slice(vaddr, 8, what)?;
    let n = read_i32_le(&hdr, 0, what)?;
    let nbit = read_i32_le(&hdr, 4, what)?;
    let total = stackmap_total_len(n, nbit).with_context(|| format!("{what} at {vaddr:#x}"))?;
    let raw = view.read_slice(vaddr, total, what)?;
    Ok((
        StackMap {
            n,
            nbit,
            bytedata: raw[8..].to_vec(),
        },
        raw.to_vec(),
    ))
}

fn read_stack_objects(
    view: &ElfView<'_>,
    vaddr: u64,
    rodata: u64,
    func_name: &str,
    warnings: &mut Vec<String>,
) -> Result<(Vec<StackObjectRecord>, Vec<u8>)> {
    let hdr = view.read_slice(vaddr, 8, "stackObjects.count")?;
    let count = usize::try_from(read_u64_le(&hdr, 0, "stackObjects.count")?)
        .context("stackObjects count overflow")?;
    let total = count
        .checked_mul(STACK_OBJ_RECORD_SIZE)
        .and_then(|n| n.checked_add(8))
        .ok_or_else(|| anyhow!("stackObjects byte length overflow (count={count})"))?;
    let raw = view.read_slice(vaddr, total, "stackObjects")?;
    let mut records = Vec::with_capacity(count);
    for i in 0..count {
        let b = 8 + i * STACK_OBJ_RECORD_SIZE;
        let off = read_i32_le(&raw, b, "stackObjectRecord.off")?;
        let size = read_i32_le(&raw, b + 4, "stackObjectRecord.size")?;
        let ptr_bytes = read_i32_le(&raw, b + 8, "stackObjectRecord.ptrBytes")?;
        let gcdata_off = read_u32_le(&raw, b + 12, "stackObjectRecord.gcdataoff")?;
        if size < 0 || ptr_bytes < 0 {
            bail!(
                "stackObjectRecord[{i}] in `{func_name}` has negative size={size} or ptrBytes={ptr_bytes}"
            );
        }
        let gcbits = if ptr_bytes > 0 {
            if ptr_bytes % 8 != 0 {
                warnings.push(format!(
                    "`{func_name}` stackObjectRecord[{i}] ptrBytes={ptr_bytes} is not 8-byte aligned"
                ));
            }
            let nbytes = ((ptr_bytes as usize) / 8).div_ceil(8);
            let gc_addr = rodata
                .checked_add(u64::from(gcdata_off))
                .ok_or_else(|| anyhow!("stackObjectRecord[{i}] gcdata address overflow"))?;
            view.read_slice(gc_addr, nbytes, "stackObjectRecord.gcbits")?
                .to_vec()
        } else {
            Vec::new()
        };
        records.push(StackObjectRecord {
            off,
            size,
            ptr_bytes,
            gcdata_off,
            gcbits,
        });
    }
    Ok((records, raw.to_vec()))
}

fn sign_extend(val: u32, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((i64::from(val)) << shift) >> shift
}

fn is_bl(w: u32) -> bool {
    (w & 0xfc00_0000) == 0x9400_0000
}

fn is_blr(w: u32) -> bool {
    (w & 0xffff_fc1f) == 0xd63f_0000
}

fn is_b(w: u32) -> bool {
    (w & 0xfc00_0000) == 0x1400_0000
}

fn is_b_cond(w: u32) -> bool {
    (w & 0xff00_0010) == 0x5400_0000
}

fn is_bls(w: u32) -> bool {
    (w & 0xff00_001f) == 0x5400_0009
}

fn is_cmp_sp_x16(w: u32) -> bool {
    // `SUBS XZR, SP, X16, UXTX #0` (0xeb3063ff) or `SXTX #0` (0xeb30e3ff).
    w == 0xeb30_63ff || w == 0xeb30_e3ff
}

fn is_cbz_cbnz(w: u32) -> bool {
    (w & 0x7e00_0000) == 0x3400_0000
}

fn is_tbz_tbnz(w: u32) -> bool {
    (w & 0x7e00_0000) == 0x3600_0000
}

fn is_stop_insn(w: u32) -> bool {
    (w & 0xffff_0000) == 0x0000_0000 // UDF (including 0x00000000)
        || (w & 0xffe0_001f) == 0xd420_0000 // BRK
        || (w & 0xffe0_001f) == 0xd440_0000 // HLT
        || (w & 0xffff_fc1f) == 0xd65f_0000 // RET Xn
        || w == 0xd65f_0bff // RETAA
        || w == 0xd65f_0fff // RETAB
        || w == 0xd69f_03e0 // ERET
        || (w & 0xffff_fc1f) == 0xd61f_0000 // BR Xn
}

fn branch_target_idx(idx: usize, w: u32, code_len: usize) -> Option<usize> {
    let delta_words = if is_b(w) {
        sign_extend(w & 0x03ff_ffff, 26)
    } else if is_b_cond(w) || is_cbz_cbnz(w) {
        sign_extend((w >> 5) & 0x7_ffff, 19)
    } else if is_tbz_tbnz(w) {
        sign_extend((w >> 5) & 0x3fff, 14)
    } else {
        return None;
    };
    let target = (idx as i64).checked_add(delta_words)?;
    let target_idx = usize::try_from(target).ok()?;
    (target_idx < code_len).then_some(target_idx)
}

fn trimmed_code_len(words: &[u32]) -> usize {
    let mut len = words.len();
    while len > 0 && words[len - 1] == 0 {
        len -= 1;
    }
    len
}

/// Compute reachable byte offsets, direct `BL` calls, and `morestack` slow-path entry offsets
/// for an AArch64 function body starting at `entry_addr`.
pub fn analyze_aarch64_body(
    entry_addr: u64,
    words: &[u32],
    func_map: &BTreeMap<u64, String>,
) -> (Vec<DirectCall>, Vec<u64>, Vec<u64>) {
    analyze_aarch64_body_with_defer(entry_addr, words, 0, func_map)
}

/// Like [`analyze_aarch64_body`], also seeding an optional `deferreturn` landing pad (`defer_return`
/// byte offset from function entry) and restricting direct `BL` scanning to reachable code words so
/// unreachable inline literal pools are not misdecoded as calls.
pub fn analyze_aarch64_body_with_defer(
    entry_addr: u64,
    words: &[u32],
    defer_return: u32,
    func_map: &BTreeMap<u64, String>,
) -> (Vec<DirectCall>, Vec<u64>, Vec<u64>) {
    let code_len = trimmed_code_len(words);
    if code_len == 0 {
        return (Vec::new(), Vec::new(), Vec::new());
    }

    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    visited.insert(0usize);
    queue.push_back(0usize);
    if defer_return > 0 && defer_return.is_multiple_of(4) {
        let defer_idx = (defer_return / 4) as usize;
        if defer_idx < code_len && visited.insert(defer_idx) {
            queue.push_back(defer_idx);
        }
    }
    while let Some(idx) = queue.pop_front() {
        let w = words[idx];
        if is_stop_insn(w) {
            continue;
        }
        if let Some(t) = branch_target_idx(idx, w, code_len)
            && visited.insert(t)
        {
            queue.push_back(t);
        }
        if !is_b(w) && idx + 1 < code_len && visited.insert(idx + 1) {
            queue.push_back(idx + 1);
        }
    }

    let mut calls = Vec::new();
    let mut morestack_call_idxs = BTreeSet::new();
    for &idx in &visited {
        let w = words[idx];
        if !is_bl(w) {
            continue;
        }
        let pc_off = (idx * 4) as u64;
        let pc = entry_addr.wrapping_add(pc_off);
        let Some(target_addr) = decode_branch26_target(pc, w) else {
            continue;
        };
        let target_name = func_map.get(&target_addr).cloned();
        let kind = target_name
            .as_deref()
            .map(classify_callee)
            .unwrap_or(CalleeKind::Normal);
        if kind == CalleeKind::Morestack {
            morestack_call_idxs.insert(idx);
        }
        calls.push(DirectCall {
            pc_off,
            target_addr,
            target_name,
            kind,
        });
    }

    let block_calls_morestack = |start: usize| -> bool {
        for (i, &w) in words[start..code_len].iter().enumerate() {
            let cur = start + i;
            if is_bl(w) {
                return morestack_call_idxs.contains(&cur);
            }
            if is_blr(w)
                || is_b(w)
                || is_b_cond(w)
                || is_cbz_cbnz(w)
                || is_tbz_tbnz(w)
                || is_stop_insn(w)
            {
                return false;
            }
        }
        false
    };

    let mut morestack_starts = BTreeSet::new();
    for &idx in &visited {
        let w = words[idx];
        let Some(target_idx) = branch_target_idx(idx, w, code_len) else {
            continue;
        };
        let is_cmp_bls = is_bls(w) && idx > 0 && is_cmp_sp_x16(words[idx - 1]);
        if is_cmp_bls || block_calls_morestack(target_idx) {
            morestack_starts.insert((target_idx * 4) as u64);
        }
    }

    let reachable = visited.into_iter().map(|i| (i * 4) as u64).collect();
    (calls, reachable, morestack_starts.into_iter().collect())
}

// ---------------------------------------------------------------------------
// Top-Level Parser
// ---------------------------------------------------------------------------

struct RawFuncHeader {
    name: String,
    entry_addr: u64,
    end_addr: u64,
    func_off: usize,
    args_size: i32,
    defer_return: u32,
    pcsp_off: u32,
    npcdata: usize,
    func_id: u8,
    flags: u8,
    nfuncdata: usize,
}

fn bounded_subslice(pcln: &[u8], offset: u64, declared_len: Option<usize>) -> &[u8] {
    let start = offset as usize;
    if let Some(len) = declared_len
        && let Some(end) = start.checked_add(len)
        && end <= pcln.len()
    {
        &pcln[start..end]
    } else {
        &pcln[start..]
    }
}

/// Parse `.gopclntab`, `moduledata`, and Go stack-map metadata from a 64-bit LE ELF image.
pub fn parse_gopclntab(elf_bytes: &[u8], opts: &ParseOptions<'_>) -> Result<GoPclnReport> {
    let view = ElfView::parse(elf_bytes)?;
    let pcln_sec = view
        .section(".gopclntab")
        .or_else(|| view.section(".data.rel.ro.gopclntab"))
        .ok_or_else(|| anyhow!("ELF is missing `.gopclntab` section"))?;
    let pcln = pcln_sec.data;
    let header = parse_pc_header(pcln)?;

    let mut warnings = Vec::new();
    let resolved = resolve_module(
        &view,
        pcln_sec.vaddr,
        pcln.len() as u64,
        &header,
        &mut warnings,
    )?;
    let bases = resolved.bases;

    let funcnametab = bounded_subslice(pcln, header.funcname_offset, resolved.funcnametab_len);
    let pctab = bounded_subslice(pcln, header.pctab_offset, resolved.pctab_len);
    let pclntable = &pcln[header.pcln_offset as usize..];

    let nfunc = usize::try_from(header.nfunc).context("nfunc overflow")?;
    let mut ftab = Vec::with_capacity(nfunc + 1);
    for i in 0..=nfunc {
        let b = i * FUNCTAB_ENTRY_SIZE;
        let entry_off = read_u32_le(pclntable, b, "functab.entryoff")?;
        let func_off = read_u32_le(pclntable, b + 4, "functab.funcoff")?;
        ftab.push((entry_off, func_off));
    }

    let (func_header_size, func_id_off, flags_off, nfuncdata_off) =
        if header.magic == GO118_PCLNTAB_MAGIC {
            (FUNC_HEADER_SIZE_118, 36usize, 37usize, 39usize)
        } else {
            (FUNC_HEADER_SIZE, 40usize, 41usize, 43usize)
        };

    // First pass: decode all `_func` headers and populate the `entry_addr -> name` table so direct
    // `BL` targets resolve even when `opts.func_filter` selects a subset.
    let mut headers = Vec::with_capacity(nfunc);
    let mut func_map = BTreeMap::new();
    for i in 0..nfunc {
        let (entry_off, func_off_u32) = ftab[i];
        let (next_entry_off, _) = ftab[i + 1];
        let func_off = func_off_u32 as usize;
        let fbuf = pclntable
            .get(func_off..)
            .filter(|s| s.len() >= func_header_size)
            .ok_or_else(|| anyhow!("_func[{i}] at offset {func_off:#x} is truncated"))?;
        let f_entry_off = read_u32_le(fbuf, 0, "_func.entryOff")?;
        let name_off = read_i32_le(fbuf, 4, "_func.nameOff")?;
        if name_off < 0 {
            bail!("_func[{i}] has negative nameOff {name_off}");
        }
        let name = read_cstr(funcnametab, name_off as usize, "_func.name")
            .with_context(|| format!("_func[{i}]"))?;
        if f_entry_off != entry_off {
            warnings.push(format!(
                "`{name}`: _func.entryOff {f_entry_off:#x} != ftab[{i}].entryoff {entry_off:#x}"
            ));
        }
        let entry_addr = bases.text_addr(entry_off)?;
        let end_addr = bases.func_end_addr(entry_off, next_entry_off)?;
        if end_addr < entry_addr {
            bail!("`{name}`: end_addr {end_addr:#x} < entry_addr {entry_addr:#x}");
        }
        let npcdata = read_u32_le(fbuf, 28, "_func.npcdata")? as usize;
        let nfuncdata = fbuf[nfuncdata_off] as usize;
        let tail_bytes = npcdata
            .checked_add(nfuncdata)
            .and_then(|c| c.checked_mul(4))
            .and_then(|c| c.checked_add(func_header_size))
            .ok_or_else(|| anyhow!("`{name}`: pcdata/funcdata table size overflow"))?;
        if fbuf.len() < tail_bytes {
            bail!(
                "`{name}`: _func trailing tables truncated (need {tail_bytes}, have {})",
                fbuf.len()
            );
        }
        func_map.entry(entry_addr).or_insert_with(|| name.clone());
        headers.push(RawFuncHeader {
            name,
            entry_addr,
            end_addr,
            func_off,
            args_size: read_i32_le(fbuf, 8, "_func.args")?,
            defer_return: read_u32_le(fbuf, 12, "_func.deferreturn")?,
            pcsp_off: read_u32_le(fbuf, 16, "_func.pcsp")?,
            npcdata,
            func_id: fbuf[func_id_off],
            flags: fbuf[flags_off],
            nfuncdata,
        });
    }

    let is_aarch64 = view.machine == elf::EM_AARCH64.0;
    if !is_aarch64 {
        warnings.push(format!(
            "ELF e_machine is {:#x} (not EM_AARCH64); skipping AArch64 BL/CFG analysis",
            view.machine
        ));
    }

    let mut functions = Vec::new();
    for fh in headers {
        if let Some(re) = opts.func_filter
            && !re.is_match(&fh.name)
        {
            continue;
        }
        let fbuf = &pclntable[fh.func_off..];
        let pcdata_off = |idx: usize| -> Result<u32> {
            if idx < fh.npcdata {
                read_u32_le(fbuf, func_header_size + idx * 4, "_func.pcdata")
            } else {
                Ok(0)
            }
        };
        let funcdata_addr = |idx: usize| -> Result<Option<u64>> {
            if idx >= fh.nfuncdata {
                return Ok(None);
            }
            let off = read_u32_le(
                fbuf,
                func_header_size + (fh.npcdata + idx) * 4,
                "_func.funcdata",
            )?;
            if off == FUNCDATA_NIL {
                return Ok(None);
            }
            if bases.gofunc == 0 {
                bail!(
                    "`{}`: funcdata[{idx}] present (off {off:#x}) but gofunc base is 0",
                    fh.name
                );
            }
            bases
                .gofunc
                .checked_add(u64::from(off))
                .map(Some)
                .ok_or_else(|| anyhow!("`{}`: funcdata[{idx}] address overflow", fh.name))
        };

        let (pcsp, pcsp_bytes) = decode_pctab(pctab, fh.pcsp_off, header.min_lc)
            .with_context(|| format!("`{}` pcsp", fh.name))?;
        let (unsafe_point, unsafe_point_bytes) =
            decode_pctab(pctab, pcdata_off(PCDATA_UNSAFE_POINT)?, header.min_lc)
                .with_context(|| format!("`{}` PCDATA_UnsafePoint", fh.name))?;
        let (stack_map_idx, stack_map_idx_bytes) =
            decode_pctab(pctab, pcdata_off(PCDATA_STACK_MAP_INDEX)?, header.min_lc)
                .with_context(|| format!("`{}` PCDATA_StackMapIndex", fh.name))?;

        let (args_map, args_map_bytes) = match funcdata_addr(FUNCDATA_ARGS_POINTER_MAPS)? {
            Some(addr) => {
                let (m, raw) = read_stackmap(&view, addr, "argsMap")
                    .with_context(|| format!("`{}`", fh.name))?;
                (Some(m), Some(raw))
            }
            None => (None, None),
        };
        let (locals_map, locals_map_bytes) = match funcdata_addr(FUNCDATA_LOCALS_POINTER_MAPS)? {
            Some(addr) => {
                let (m, raw) = read_stackmap(&view, addr, "localsMap")
                    .with_context(|| format!("`{}`", fh.name))?;
                (Some(m), Some(raw))
            }
            None => (None, None),
        };
        let (stack_objects, stack_objects_bytes) = match funcdata_addr(FUNCDATA_STACK_OBJECTS)? {
            Some(addr) => {
                let (objs, raw) =
                    read_stack_objects(&view, addr, bases.rodata, &fh.name, &mut warnings)
                        .with_context(|| format!("`{}`", fh.name))?;
                (objs, Some(raw))
            }
            None => (Vec::new(), None),
        };

        let byte_len = usize::try_from(fh.end_addr - fh.entry_addr)
            .with_context(|| format!("`{}`: body size overflow", fh.name))?;
        let words = if is_aarch64 && fh.entry_addr.is_multiple_of(4) && byte_len.is_multiple_of(4) {
            let text_bytes = view
                .read_slice(fh.entry_addr, byte_len, "function text")
                .with_context(|| format!("`{}`", fh.name))?;
            text_bytes
                .as_chunks::<4>()
                .0
                .iter()
                .map(|&c| u32::from_le_bytes(c))
                .collect()
        } else {
            if is_aarch64 {
                warnings.push(format!(
                    "`{}`: unaligned text span {:#x}..{:#x}; skipping instruction words",
                    fh.name, fh.entry_addr, fh.end_addr
                ));
            }
            Vec::new()
        };

        let (calls, reachable, morestack_starts) = if is_aarch64 {
            analyze_aarch64_body_with_defer(fh.entry_addr, &words, fh.defer_return, &func_map)
        } else {
            (Vec::new(), Vec::new(), Vec::new())
        };

        let raw = opts.emit_raw.then(|| RawGoFuncBytes {
            pcsp_bytes,
            unsafe_point_bytes,
            stack_map_idx_bytes,
            args_map_bytes,
            locals_map_bytes,
            stack_objects_bytes,
            stk_obj_gcbits: stack_objects.iter().map(|o| o.gcbits.clone()).collect(),
        });

        functions.push(GoFuncEntry {
            meta: DecodedGoFuncMeta {
                name: fh.name,
                entry_addr: fh.entry_addr,
                end_addr: fh.end_addr,
                args_size: fh.args_size,
                defer_return: fh.defer_return,
                func_id: fh.func_id,
                flags: fh.flags,
                pcsp,
                unsafe_point,
                stack_map_idx,
                args_map,
                locals_map,
                stack_objects,
            },
            words,
            calls,
            reachable,
            morestack_starts,
            raw,
        });
    }

    Ok(GoPclnReport {
        header,
        module: bases,
        functions,
        warnings,
    })
}
