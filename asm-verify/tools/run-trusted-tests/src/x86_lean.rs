// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Persistent out-of-process `LeanX86Oracle` adapter over `x86_diff_eval --serve` (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (wraps the Lean 4 x86-64 operational semantics executable
//!   `X86/Testing/.lake/build/bin/x86_diff_eval --serve` behind [`isa_oracle::x86::X86Oracle`]).
//! - **Purpose:** Spawns `x86_diff_eval --serve` once as a persistent child process and
//!   communicates via line-delimited JSON-RPC over stdin/stdout matching
//!   `X86/Testing/Harness/Serve.lean`:
//!   - `"load"`: Load an [`X86TestInput`] into the server's `ServedSession`.
//!   - `"step"`: Step one instruction and return the post-step [`X86Outcome`].
//!   - `"run"`: Load and execute an [`X86TestInput`] in one round trip.
//!   - `"run_batch"`: Evaluate a slice of [`X86TestInput`]s in parallel across Lean worker tasks.
//!   - `"decode"`: Decode raw instruction bytes and return `(len, reprStr inst)`.
//!
//! # Key Types & Functions
//! - [`LeanX86Oracle`]: Persistent child-process oracle implementing [`X86Oracle`].
//! - [`ensure_x86_diff_eval_bin`]: Locates or builds `X86/Testing/.lake/build/bin/x86_diff_eval`.
//!
//! # When to Read This File
//! - Read this file when debugging JSON-RPC serialization or process lifecycle between Rust
//!   differential tests and `X86/Testing/Harness/Serve.lean`.

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

use anyhow::{Context, Result, bail};
use isa_oracle::x86::{
    RFLAGS_COMPARE_MASK, X86_GPR_NAMES, X86FaultKind, X86Oracle, X86Outcome, X86State,
    X86StepOutput, X86TestInput, coalesce_x86_pages,
};
use serde_json::{Value, json};

/// Default batch chunk size per `"run_batch"` JSON-RPC round trip.
const BATCH_CHUNK_SIZE: usize = 256;

/// Locate `X86/Testing/.lake/build/bin/x86_diff_eval` (or an explicit override path).
pub fn ensure_x86_diff_eval_bin(repo_root: &Path, explicit: Option<&Path>) -> Result<PathBuf> {
    if let Some(p) = explicit {
        if !p.is_file() {
            bail!("explicit x86_diff_eval binary does not exist: {}", p.display());
        }
        return Ok(p.to_path_buf());
    }
    let candidate = repo_root
        .join("X86")
        .join("Testing")
        .join(".lake")
        .join("build")
        .join("bin")
        .join("x86_diff_eval");
    if candidate.is_file() {
        return Ok(candidate);
    }
    let testing_dir = repo_root.join("X86").join("Testing");
    let status = Command::new("lake")
        .args(["build", "--no-ansi", "x86_diff_eval"])
        .current_dir(&testing_dir)
        .status()
        .with_context(|| format!("failed to invoke `lake build` in {}", testing_dir.display()))?;
    if !status.success() {
        bail!("`lake build x86_diff_eval` failed with status {status}");
    }
    if !candidate.is_file() {
        bail!(
            "`lake build x86_diff_eval` succeeded but binary is missing at {}",
            candidate.display()
        );
    }
    Ok(candidate)
}

fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

/// Extended AVX-512 architectural state (`zmm0..15[511:256]`, `zmm16..31[511:0]`, `k0..k7`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86Avx512Ext {
    /// Upper 256 bits (`[511:256]`) of `zmm0..15` as 4 little-endian `u64` chunks `[q0..q3]`.
    pub zmm_hi: [[u64; 4]; 16],
    /// Full 512 bits (`[511:0]`) of `zmm16..31` as 8 little-endian `u64` chunks `[q0..q7]`.
    pub zmm16_31: [[u64; 8]; 16],
    /// Architectural 64-bit opmask registers `k0..k7`.
    pub kmasks: [u64; 8],
}

impl Default for X86Avx512Ext {
    fn default() -> Self {
        Self {
            zmm_hi: [[0u64; 4]; 16],
            zmm16_31: [[0u64; 8]; 16],
            kmasks: [0u64; 8],
        }
    }
}

impl X86Avx512Ext {
    pub fn has_nonzero_zmm_hi(&self) -> bool {
        self.zmm_hi.iter().any(|r| r.iter().any(|&q| q != 0))
    }

    pub fn has_nonzero_zmm16_31(&self) -> bool {
        self.zmm16_31.iter().any(|r| r.iter().any(|&q| q != 0))
    }

    pub fn has_nonzero_kmasks(&self) -> bool {
        self.kmasks.iter().any(|&k| k != 0)
    }

    pub fn is_zero(&self) -> bool {
        !self.has_nonzero_zmm_hi() && !self.has_nonzero_zmm16_31() && !self.has_nonzero_kmasks()
    }
}

/// Full x86-64 architectural state combining `X86State` with AVX-512 `X86Avx512Ext`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct X86FullState {
    pub base: X86State,
    pub avx512: X86Avx512Ext,
}

impl X86FullState {
    pub fn from_base(base: X86State) -> Self {
        Self {
            base,
            avx512: X86Avx512Ext::default(),
        }
    }

    /// Read full 512-bit `zmm{reg}` (`0 <= reg < 32`) as 8 little-endian `u64` lanes `[q0..q7]`.
    pub fn get_zmm_u64(&self, reg: usize) -> [u64; 8] {
        assert!(reg < 32, "ZMM index out of range: {reg}");
        if reg < 16 {
            let x = self.base.xmm[reg];
            let y = self.base.ymm_hi[reg];
            let z = self.avx512.zmm_hi[reg];
            [
                x as u64,
                (x >> 64) as u64,
                y as u64,
                (y >> 64) as u64,
                z[0],
                z[1],
                z[2],
                z[3],
            ]
        } else {
            self.avx512.zmm16_31[reg - 16]
        }
    }

    /// Write full 512-bit `zmm{reg}` (`0 <= reg < 32`) from 8 little-endian `u64` lanes `[q0..q7]`.
    pub fn set_zmm_u64(&mut self, reg: usize, q: [u64; 8]) {
        assert!(reg < 32, "ZMM index out of range: {reg}");
        if reg < 16 {
            self.base.xmm[reg] = ((q[1] as u128) << 64) | (q[0] as u128);
            self.base.ymm_hi[reg] = ((q[3] as u128) << 64) | (q[2] as u128);
            self.avx512.zmm_hi[reg] = [q[4], q[5], q[6], q[7]];
        } else {
            self.avx512.zmm16_31[reg - 16] = q;
        }
    }

    /// Read full 512-bit `zmm{reg}` (`0 <= reg < 32`) as 64 little-endian bytes.
    pub fn get_zmm_bytes(&self, reg: usize) -> [u8; 64] {
        let q = self.get_zmm_u64(reg);
        let mut out = [0u8; 64];
        for i in 0..8 {
            out[8 * i..8 * i + 8].copy_from_slice(&q[i].to_le_bytes());
        }
        out
    }

    /// Write full 512-bit `zmm{reg}` (`0 <= reg < 32`) from 64 little-endian bytes.
    pub fn set_zmm_bytes(&mut self, reg: usize, bytes: [u8; 64]) {
        let mut q = [0u64; 8];
        for i in 0..8 {
            q[i] = u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap());
        }
        self.set_zmm_u64(reg, q);
    }

    /// Read opmask register `k{idx}` (`0 <= idx < 8`).
    pub fn get_k(&self, idx: usize) -> u64 {
        assert!(idx < 8, "opmask index out of range: {idx}");
        self.avx512.kmasks[idx]
    }

    /// Write opmask register `k{idx}` (`0 <= idx < 8`).
    pub fn set_k(&mut self, idx: usize, val: u64) {
        assert!(idx < 8, "opmask index out of range: {idx}");
        self.avx512.kmasks[idx] = val;
    }

    /// Compare two full architectural states (expected `self` vs `actual`), returning human-readable
    /// field diffs across GPRs, RIP, RFLAGS (status + DF), FS_BASE, MXCSR, ZMM0..31, K0..7, and
    /// watched memory.
    pub fn diff_full(
        &self,
        actual: &X86FullState,
        undef_flags: u64,
        undef_gpr: u16,
        undef_gpr_hi32: u16,
    ) -> Vec<String> {
        let mut diffs = Vec::new();
        if self.base.rip != actual.base.rip {
            diffs.push(format!(
                "RIP: expected=0x{:016x} actual=0x{:016x}",
                self.base.rip, actual.base.rip
            ));
        }
        let fmask = RFLAGS_COMPARE_MASK & !undef_flags;
        if (self.base.rflags & fmask) != (actual.base.rflags & fmask) {
            diffs.push(format!(
                "RFLAGS(mask=0x{fmask:x}): expected=0x{:04x} actual=0x{:04x}",
                self.base.rflags & fmask,
                actual.base.rflags & fmask
            ));
        }
        if self.base.fs_base != actual.base.fs_base {
            diffs.push(format!(
                "FS_BASE: expected=0x{:016x} actual=0x{:016x}",
                self.base.fs_base, actual.base.fs_base
            ));
        }
        if self.base.mxcsr != actual.base.mxcsr {
            diffs.push(format!(
                "MXCSR: expected=0x{:08x} actual=0x{:08x}",
                self.base.mxcsr, actual.base.mxcsr
            ));
        }
        for i in 0..16 {
            if (undef_gpr & (1u16 << i)) != 0 {
                continue;
            }
            if (undef_gpr_hi32 & (1u16 << i)) != 0 {
                if (self.base.gpr[i] as u32) != (actual.base.gpr[i] as u32) {
                    diffs.push(format!(
                        "{}[31:0]: expected=0x{:08x} actual=0x{:08x}",
                        X86_GPR_NAMES[i], self.base.gpr[i] as u32, actual.base.gpr[i] as u32
                    ));
                }
            } else if self.base.gpr[i] != actual.base.gpr[i] {
                diffs.push(format!(
                    "{}: expected=0x{:016x} actual=0x{:016x}",
                    X86_GPR_NAMES[i], self.base.gpr[i], actual.base.gpr[i]
                ));
            }
        }
        for r in 0..32 {
            let e = self.get_zmm_u64(r);
            let a = actual.get_zmm_u64(r);
            if e != a {
                diffs.push(format!("ZMM{r}: expected={e:016x?} actual={a:016x?}"));
            }
        }
        for k in 0..8 {
            if self.avx512.kmasks[k] != actual.avx512.kmasks[k] {
                diffs.push(format!(
                    "K{k}: expected=0x{:016x} actual=0x{:016x}",
                    self.avx512.kmasks[k], actual.avx512.kmasks[k]
                ));
            }
        }
        for (&addr, &eb) in &self.base.mem {
            match actual.base.mem.get(&addr) {
                Some(&ab) if ab == eb => {}
                Some(&ab) => diffs.push(format!(
                    "MEM[0x{addr:016x}]: expected=0x{eb:02x} actual=0x{ab:02x}"
                )),
                None => diffs.push(format!(
                    "MEM[0x{addr:016x}]: expected=0x{eb:02x} actual=<missing>"
                )),
            }
        }
        diffs
    }
}

/// Extended x86-64 test input carrying optional AVX-512 initial state and JSON `cpu_profile`.
#[derive(Debug, Clone)]
pub struct X86FullTestInput {
    pub input: X86TestInput,
    pub avx512: Option<X86Avx512Ext>,
    /// Optional structured JSON `cpu_profile` (overrides `input.cpu_profile` when `Some`),
    /// supporting preset strings (`"x86_64_v4_crypto"`) and individual bool overrides.
    pub cpu_profile_json: Option<Value>,
}

impl X86FullTestInput {
    pub fn from_input(input: X86TestInput) -> Self {
        Self {
            input,
            avx512: None,
            cpu_profile_json: None,
        }
    }
}

/// Full post-step output including `zmm_hi`, `zmm16_31`, and `kmasks`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86FullStepOutput {
    pub state: X86FullState,
    pub undef_flags_mask: u64,
    pub undef_gpr_mask: u16,
    pub undef_gpr_hi32_mask: u16,
}

/// Full execution outcome returned by `LeanX86Oracle::run_full` / `run_full_batch`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X86FullOutcome {
    Ok(X86FullStepOutput),
    Fault(X86FaultKind, String),
    Unmodeled(String),
    StepLimit(X86FullState),
    OracleError(String),
}

impl X86FullOutcome {
    pub fn summary(&self) -> String {
        match self {
            Self::Ok(o) => format!(
                "Ok(rip=0x{:x}, rflags=0x{:x}, k0=0x{:x}, k1=0x{:x})",
                o.state.base.rip,
                o.state.base.rflags,
                o.state.avx512.kmasks[0],
                o.state.avx512.kmasks[1]
            ),
            Self::Fault(kind, msg) => format!("Fault({kind:?}: {msg})"),
            Self::Unmodeled(msg) => format!("Unmodeled({msg})"),
            Self::StepLimit(st) => format!("StepLimit(rip=0x{:x})", st.base.rip),
            Self::OracleError(msg) => format!("OracleError({msg})"),
        }
    }
}

/// Encode an [`X86TestInput`] into the JSON object expected by `X86/Testing/Harness/Serve.lean`.
pub fn encode_x86_input(input: &X86TestInput) -> Value {
    let code: Vec<Value> = input
        .code
        .iter()
        .map(|(addr, bs)| json!([*addr, bytes_to_hex(bs)]))
        .collect();
    let mem: Vec<Value> = input
        .mem
        .iter()
        .map(|(addr, bs)| json!([*addr, bytes_to_hex(bs)]))
        .collect();
    // Coalesce mapped regions to 4 KiB pages to match NativeX86Oracle and UnicornX86Oracle.
    let mapped_pages = coalesce_x86_pages(&input.mapped);
    let mapped: Vec<Value> = mapped_pages
        .into_iter()
        .map(|(addr, len, perms)| json!([addr, len, perms]))
        .collect();
    let watch: Vec<Value> = input
        .watch
        .iter()
        .map(|(addr, len)| json!([*addr, *len]))
        .collect();

    let st = &input.initial;
    let gpr: Vec<Value> = st.gpr.iter().map(|&v| json!(v)).collect();
    let xmm: Vec<Value> = st
        .xmm
        .iter()
        .map(|&v| {
            let lo = v as u64;
            let hi = (v >> 64) as u64;
            json!([lo, hi])
        })
        .collect();
    let init_mem: Vec<Value> = st
        .mem
        .iter()
        .map(|(&addr, &b)| json!([addr, b]))
        .collect();

    let mut initial_obj = json!({
        "gpr": gpr,
        "rip": st.rip,
        "rflags": st.rflags,
        "fs_base": st.fs_base,
        "xmm": xmm,
        "mxcsr": st.mxcsr,
        "mem": init_mem,
    });
    if st.ymm_hi.iter().any(|&v| v != 0)
        && let Some(map) = initial_obj.as_object_mut()
    {
        let ymm_hi: Vec<Value> = st
            .ymm_hi
            .iter()
            .map(|&v| json!(format!("0x{v:032x}")))
            .collect();
        map.insert("ymm_hi".to_string(), json!(ymm_hi));
    }

    let mut obj = json!({
        "code": code,
        "mem": mem,
        "mapped": mapped,
        "watch": watch,
        "exit_rip": input.exit_rip,
        "max_steps": input.max_steps,
        "initial": initial_obj,
    });
    if let Some(profile) = &input.cpu_profile
        && let Some(map) = obj.as_object_mut()
    {
        map.insert("cpu_profile".to_string(), json!(profile));
    }
    obj
}

/// Encode an [`X86FullTestInput`] into JSON, optionally attaching `"zmm_hi"`, `"zmm16_31"`,
/// `"kmasks"` to `"initial"` (omitted when unused/zero for backward compatibility) and
/// structured `"cpu_profile"` overrides.
pub fn encode_x86_full_input(full: &X86FullTestInput) -> Value {
    let mut obj = encode_x86_input(&full.input);
    if let Some(ext) = &full.avx512
        && let Some(init_map) = obj.get_mut("initial").and_then(Value::as_object_mut)
    {
        if ext.has_nonzero_zmm_hi() {
            let zmm_hi: Vec<Value> = ext
                .zmm_hi
                .iter()
                .map(|q| json!([q[0], q[1], q[2], q[3]]))
                .collect();
            init_map.insert("zmm_hi".to_string(), json!(zmm_hi));
        }
        if ext.has_nonzero_zmm16_31() {
            let zmm16_31: Vec<Value> = ext
                .zmm16_31
                .iter()
                .map(|q| json!([q[0], q[1], q[2], q[3], q[4], q[5], q[6], q[7]]))
                .collect();
            init_map.insert("zmm16_31".to_string(), json!(zmm16_31));
        }
        if ext.has_nonzero_kmasks() {
            let kmasks: Vec<Value> = ext.kmasks.iter().map(|&k| json!(k)).collect();
            init_map.insert("kmasks".to_string(), json!(kmasks));
        }
    }
    if let Some(cp) = &full.cpu_profile_json
        && let Some(map) = obj.as_object_mut()
    {
        map.insert("cpu_profile".to_string(), cp.clone());
    }
    obj
}

fn parse_u64(v: &Value, ctx: &str) -> Result<u64, String> {
    if let Some(n) = v.as_u64() {
        return Ok(n);
    }
    if let Some(s) = v.as_str() {
        let t = s.trim();
        if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
            return u64::from_str_radix(hex, 16)
                .map_err(|e| format!("invalid hex u64 for {ctx} ({s}): {e}"));
        }
        return t
            .parse::<u64>()
            .map_err(|e| format!("invalid decimal u64 for {ctx} ({s}): {e}"));
    }
    Err(format!("expected u64 for {ctx}, got {v}"))
}

fn parse_u128(v: &Value, ctx: &str) -> Result<u128, String> {
    if let Some(pair) = v.as_array() {
        if pair.len() != 2 {
            return Err(format!("expected 2 lanes for {ctx}, got {}", pair.len()));
        }
        let lo = parse_u64(&pair[0], ctx)?;
        let hi = parse_u64(&pair[1], ctx)?;
        return Ok(((hi as u128) << 64) | (lo as u128));
    }
    if let Some(n) = v.as_u64() {
        return Ok(n as u128);
    }
    if let Some(s) = v.as_str() {
        let t = s.trim();
        if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
            return u128::from_str_radix(hex, 16)
                .map_err(|e| format!("invalid hex u128 for {ctx} ({s}): {e}"));
        }
        return t
            .parse::<u128>()
            .map_err(|e| format!("invalid decimal u128 for {ctx} ({s}): {e}"));
    }
    Err(format!("expected [lo, hi] or u128 for {ctx}, got {v}"))
}

fn parse_state(v: &Value) -> Result<X86State, String> {
    let gpr_arr = v
        .get("gpr")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing 'state.gpr' array".to_string())?;
    if gpr_arr.len() != 16 {
        return Err(format!("expected 16 GPRs, got {}", gpr_arr.len()));
    }
    let mut gpr = [0u64; 16];
    for (i, item) in gpr_arr.iter().enumerate() {
        gpr[i] = parse_u64(item, "gpr")?;
    }

    let rip = parse_u64(
        v.get("rip").ok_or_else(|| "missing 'state.rip'".to_string())?,
        "rip",
    )?;
    let rflags = parse_u64(
        v.get("rflags")
            .ok_or_else(|| "missing 'state.rflags'".to_string())?,
        "rflags",
    )?;
    let fs_base = parse_u64(
        v.get("fs_base")
            .ok_or_else(|| "missing 'state.fs_base'".to_string())?,
        "fs_base",
    )?;

    let xmm_arr = v
        .get("xmm")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing 'state.xmm' array".to_string())?;
    if xmm_arr.len() != 16 {
        return Err(format!("expected 16 XMMs, got {}", xmm_arr.len()));
    }
    let mut xmm = [0u128; 16];
    for (i, item) in xmm_arr.iter().enumerate() {
        xmm[i] = parse_u128(item, &format!("xmm[{i}]"))?;
    }

    let mut ymm_hi = [0u128; 16];
    if let Some(ymm_val) = v.get("ymm_hi") {
        let ymm_arr = ymm_val
            .as_array()
            .ok_or_else(|| "'state.ymm_hi' must be an array".to_string())?;
        if ymm_arr.len() != 16 {
            return Err(format!("expected 16 YMM_HI entries, got {}", ymm_arr.len()));
        }
        for (i, item) in ymm_arr.iter().enumerate() {
            ymm_hi[i] = parse_u128(item, &format!("ymm_hi[{i}]"))?;
        }
    }

    let mxcsr = parse_u64(
        v.get("mxcsr")
            .ok_or_else(|| "missing 'state.mxcsr'".to_string())?,
        "mxcsr",
    )? as u32;

    let mut mem = BTreeMap::new();
    if let Some(mem_obj) = v.get("mem").and_then(Value::as_object) {
        for (k, val) in mem_obj {
            let addr = if let Some(hex) = k.strip_prefix("0x").or_else(|| k.strip_prefix("0X")) {
                u64::from_str_radix(hex, 16)
                    .map_err(|e| format!("invalid hex mem key '{k}': {e}"))?
            } else {
                k.parse::<u64>()
                    .map_err(|e| format!("invalid decimal mem key '{k}': {e}"))?
            };
            let byte = parse_u64(val, "mem byte")?;
            if byte > 0xff {
                return Err(format!("mem byte out of range at {addr:#x}: {byte}"));
            }
            mem.insert(addr, byte as u8);
        }
    }

    Ok(X86State {
        gpr,
        rip,
        rflags,
        fs_base,
        xmm,
        ymm_hi,
        mxcsr,
        mem,
    })
}

fn parse_fault_kind(kind: &str) -> X86FaultKind {
    match kind {
        "unmapped" => X86FaultKind::Unmapped,
        "misaligned" => X86FaultKind::Misaligned,
        "undefined" => X86FaultKind::Undefined,
        "arithmetic" => X86FaultKind::Arithmetic,
        "trap" => X86FaultKind::Trap,
        "syscall" => X86FaultKind::Syscall,
        _ => X86FaultKind::Other,
    }
}

fn parse_u64_chunk_array<const N: usize>(v: &Value, ctx: &str) -> Result<[u64; N], String> {
    let arr = v
        .as_array()
        .ok_or_else(|| format!("expected array of {N} u64s for {ctx}, got {v}"))?;
    if arr.len() != N {
        return Err(format!("expected {N} u64 lanes for {ctx}, got {}", arr.len()));
    }
    let mut out = [0u64; N];
    for (i, item) in arr.iter().enumerate() {
        out[i] = parse_u64(item, &format!("{ctx}[{i}]"))?;
    }
    Ok(out)
}

fn parse_avx512_ext(v: &Value) -> Result<X86Avx512Ext, String> {
    let mut ext = X86Avx512Ext::default();
    if let Some(zmm_hi_val) = v.get("zmm_hi") {
        let arr = zmm_hi_val
            .as_array()
            .ok_or_else(|| "'state.zmm_hi' must be an array".to_string())?;
        if arr.len() != 16 {
            return Err(format!("expected 16 zmm_hi entries, got {}", arr.len()));
        }
        for (i, item) in arr.iter().enumerate() {
            ext.zmm_hi[i] = parse_u64_chunk_array::<4>(item, &format!("zmm_hi[{i}]"))?;
        }
    }
    if let Some(z16_val) = v.get("zmm16_31") {
        let arr = z16_val
            .as_array()
            .ok_or_else(|| "'state.zmm16_31' must be an array".to_string())?;
        if arr.len() != 16 {
            return Err(format!("expected 16 zmm16_31 entries, got {}", arr.len()));
        }
        for (i, item) in arr.iter().enumerate() {
            ext.zmm16_31[i] = parse_u64_chunk_array::<8>(item, &format!("zmm16_31[{i}]"))?;
        }
    }
    if let Some(km_val) = v.get("kmasks") {
        let arr = km_val
            .as_array()
            .ok_or_else(|| "'state.kmasks' must be an array".to_string())?;
        if arr.len() != 8 {
            return Err(format!("expected 8 kmasks entries, got {}", arr.len()));
        }
        for (i, item) in arr.iter().enumerate() {
            ext.kmasks[i] = parse_u64(item, &format!("kmasks[{i}]"))?;
        }
    }
    Ok(ext)
}

fn parse_full_state(v: &Value) -> Result<X86FullState, String> {
    let base = parse_state(v)?;
    let avx512 = parse_avx512_ext(v)?;
    Ok(X86FullState { base, avx512 })
}

/// Decode a JSON outcome object returned by `x86_diff_eval --serve` into [`X86FullOutcome`]
/// preserving `zmm_hi`, `zmm16_31`, `kmasks`, and fault messages.
pub fn decode_x86_full_outcome(v: &Value) -> X86FullOutcome {
    let status = match v.get("status").and_then(Value::as_str) {
        Some(s) => s,
        None => return X86FullOutcome::OracleError(format!("missing 'status' in response: {v}")),
    };
    match status {
        "ok" => {
            let state = match v
                .get("state")
                .ok_or_else(|| "missing 'state'".to_string())
                .and_then(parse_full_state)
            {
                Ok(s) => s,
                Err(e) => return X86FullOutcome::OracleError(e),
            };
            let undef_flags_mask = v
                .get("undef_flags_mask")
                .and_then(|x| parse_u64(x, "undef_flags_mask").ok())
                .unwrap_or(0);
            let undef_gpr_mask = v
                .get("undef_gpr_mask")
                .and_then(|x| parse_u64(x, "undef_gpr_mask").ok())
                .unwrap_or(0) as u16;
            let undef_gpr_hi32_mask = v
                .get("undef_gpr_hi32_mask")
                .and_then(|x| parse_u64(x, "undef_gpr_hi32_mask").ok())
                .unwrap_or(0) as u16;
            X86FullOutcome::Ok(X86FullStepOutput {
                state,
                undef_flags_mask,
                undef_gpr_mask,
                undef_gpr_hi32_mask,
            })
        }
        "unmodeled" => {
            let msg = v
                .get("message")
                .and_then(Value::as_str)
                .unwrap_or("unmodeled")
                .to_string();
            let rip = v
                .get("rip")
                .and_then(|x| parse_u64(x, "rip").ok())
                .unwrap_or(0);
            X86FullOutcome::Unmodeled(format!("rip=0x{rip:x}: {msg}"))
        }
        "fault" => {
            let kind = v
                .get("fault_kind")
                .and_then(Value::as_str)
                .unwrap_or("other");
            let msg = v
                .get("message")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            X86FullOutcome::Fault(parse_fault_kind(kind), msg)
        }
        "step_limit" => {
            let state = match v
                .get("state")
                .ok_or_else(|| "missing 'state'".to_string())
                .and_then(parse_full_state)
            {
                Ok(s) => s,
                Err(e) => return X86FullOutcome::OracleError(e),
            };
            X86FullOutcome::StepLimit(state)
        }
        "error" => {
            let msg = v
                .get("message")
                .and_then(Value::as_str)
                .unwrap_or("unknown server error")
                .to_string();
            X86FullOutcome::OracleError(msg)
        }
        other => X86FullOutcome::OracleError(format!("unknown status '{other}' in response: {v}")),
    }
}

/// Decode a JSON outcome object returned by `x86_diff_eval --serve` into [`X86Outcome`].
pub fn decode_x86_outcome(v: &Value) -> X86Outcome {
    let status = match v.get("status").and_then(Value::as_str) {
        Some(s) => s,
        None => return X86Outcome::OracleError(format!("missing 'status' in response: {v}")),
    };
    match status {
        "ok" => {
            let state = match v.get("state").ok_or_else(|| "missing 'state'".to_string()).and_then(parse_state) {
                Ok(s) => s,
                Err(e) => return X86Outcome::OracleError(e),
            };
            let undef_flags_mask = v
                .get("undef_flags_mask")
                .and_then(|x| parse_u64(x, "undef_flags_mask").ok())
                .unwrap_or(0);
            let undef_gpr_mask = v
                .get("undef_gpr_mask")
                .and_then(|x| parse_u64(x, "undef_gpr_mask").ok())
                .unwrap_or(0) as u16;
            let undef_gpr_hi32_mask = v
                .get("undef_gpr_hi32_mask")
                .and_then(|x| parse_u64(x, "undef_gpr_hi32_mask").ok())
                .unwrap_or(0) as u16;
            X86Outcome::Ok(X86StepOutput {
                state,
                undef_flags_mask,
                undef_gpr_mask,
                undef_gpr_hi32_mask,
            })
        }
        "unmodeled" => {
            let msg = v
                .get("message")
                .and_then(Value::as_str)
                .unwrap_or("unmodeled")
                .to_string();
            let rip = v
                .get("rip")
                .and_then(|x| parse_u64(x, "rip").ok())
                .unwrap_or(0);
            X86Outcome::Unmodeled(format!("rip=0x{rip:x}: {msg}"))
        }
        "fault" => {
            let kind = v
                .get("fault_kind")
                .and_then(Value::as_str)
                .unwrap_or("other");
            X86Outcome::Fault(parse_fault_kind(kind))
        }
        "step_limit" => {
            let state = match v.get("state").ok_or_else(|| "missing 'state'".to_string()).and_then(parse_state) {
                Ok(s) => s,
                Err(e) => return X86Outcome::OracleError(e),
            };
            X86Outcome::StepLimit(state)
        }
        "error" => {
            let msg = v
                .get("message")
                .and_then(Value::as_str)
                .unwrap_or("unknown server error")
                .to_string();
            X86Outcome::OracleError(msg)
        }
        other => X86Outcome::OracleError(format!("unknown status '{other}' in response: {v}")),
    }
}

/// Persistent out-of-process Lean 4 x86-64 oracle communicating with `x86_diff_eval --serve`.
pub struct LeanX86Oracle {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    line_buf: String,
    bin_path: PathBuf,
}

impl LeanX86Oracle {
    /// Spawn `x86_diff_eval --serve` at `bin_path`.
    pub fn spawn(bin_path: &Path) -> Result<Self, String> {
        let mut child = Command::new(bin_path)
            .arg("--serve")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .map_err(|e| format!("failed to spawn `{} --serve`: {e}", bin_path.display()))?;

        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| "missing child stdin".to_string())?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| "missing child stdout".to_string())?;

        Ok(Self {
            child,
            stdin: BufWriter::new(stdin),
            stdout: BufReader::new(stdout),
            line_buf: String::new(),
            bin_path: bin_path.to_path_buf(),
        })
    }

    /// Return the path to the underlying `x86_diff_eval` executable.
    pub fn bin_path(&self) -> &Path {
        &self.bin_path
    }

    fn rpc(&mut self, req: &Value) -> Result<Value, String> {
        let line = serde_json::to_string(req)
            .map_err(|e| format!("failed to serialize JSON-RPC request: {e}"))?;
        self.stdin
            .write_all(line.as_bytes())
            .and_then(|_| self.stdin.write_all(b"\n"))
            .and_then(|_| self.stdin.flush())
            .map_err(|e| format!("failed writing to x86_diff_eval --serve: {e}"))?;

        self.line_buf.clear();
        let n = self
            .stdout
            .read_line(&mut self.line_buf)
            .map_err(|e| format!("failed reading from x86_diff_eval --serve: {e}"))?;
        if n == 0 {
            return Err("x86_diff_eval --serve closed stdout unexpectedly".to_string());
        }
        serde_json::from_str(self.line_buf.trim())
            .map_err(|e| format!("invalid JSON from x86_diff_eval --serve: {e}: {}", self.line_buf))
    }

    /// Decode a raw instruction byte slice using Lean's `X86.decode`.
    /// Returns `Ok(Some((len, repr)))` if decoded, `Ok(None)` if unmodeled.
    pub fn decode(&mut self, bytes: &[u8]) -> Result<Option<(usize, String)>, String> {
        let req = json!({
            "cmd": "decode",
            "bytes": bytes_to_hex(bytes),
        });
        let resp = self.rpc(&req)?;
        match resp.get("status").and_then(Value::as_str) {
            Some("ok") => {
                let len = resp
                    .get("len")
                    .and_then(Value::as_u64)
                    .ok_or_else(|| format!("missing 'len' in decode response: {resp}"))?
                    as usize;
                let instr = resp
                    .get("instr")
                    .and_then(Value::as_str)
                    .unwrap_or("")
                    .to_string();
                Ok(Some((len, instr)))
            }
            Some("unmodeled") => Ok(None),
            _ => Err(format!("decode RPC failed: {resp}")),
        }
    }

    /// Execute a single [`X86FullTestInput`] returning full AVX-512 state (`zmm0..31`, `k0..7`).
    pub fn run_full(&mut self, input: &X86FullTestInput) -> X86FullOutcome {
        let req = json!({
            "cmd": "run",
            "input": encode_x86_full_input(input),
        });
        match self.rpc(&req) {
            Ok(resp) => decode_x86_full_outcome(&resp),
            Err(e) => X86FullOutcome::OracleError(e),
        }
    }

    /// Execute a batch of [`X86FullTestInput`]s in parallel across Lean worker tasks, returning
    /// full AVX-512 outcomes (`zmm0..31`, `k0..7`).
    pub fn run_full_batch(&mut self, inputs: &[X86FullTestInput]) -> Vec<X86FullOutcome> {
        let mut all = Vec::with_capacity(inputs.len());
        for chunk in inputs.chunks(BATCH_CHUNK_SIZE) {
            let encoded: Vec<Value> = chunk.iter().map(encode_x86_full_input).collect();
            let req = json!({
                "cmd": "run_batch",
                "inputs": encoded,
            });
            match self.rpc(&req) {
                Ok(resp) => {
                    if let Some(arr) = resp.get("results").and_then(Value::as_array)
                        && arr.len() == chunk.len()
                    {
                        for item in arr {
                            all.push(decode_x86_full_outcome(item));
                        }
                    } else {
                        let msg = format!("malformed run_batch response: {resp}");
                        for _ in chunk {
                            all.push(X86FullOutcome::OracleError(msg.clone()));
                        }
                    }
                }
                Err(e) => {
                    for _ in chunk {
                        all.push(X86FullOutcome::OracleError(e.clone()));
                    }
                }
            }
        }
        all
    }
}

impl Drop for LeanX86Oracle {
    fn drop(&mut self) {
        let _ = self.stdin.flush();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl X86Oracle for LeanX86Oracle {
    fn name(&self) -> &'static str {
        "LeanX86"
    }

    fn load(&mut self, input: &X86TestInput) -> Result<(), String> {
        let req = json!({
            "cmd": "load",
            "input": encode_x86_input(input),
        });
        let resp = self.rpc(&req)?;
        if resp.get("status").and_then(Value::as_str) == Some("ok") {
            Ok(())
        } else {
            Err(format!("LeanX86 load failed: {resp}"))
        }
    }

    fn step(&mut self) -> X86Outcome {
        let req = json!({ "cmd": "step" });
        match self.rpc(&req) {
            Ok(resp) => decode_x86_outcome(&resp),
            Err(e) => X86Outcome::OracleError(e),
        }
    }

    fn run(&mut self, input: &X86TestInput) -> X86Outcome {
        let req = json!({
            "cmd": "run",
            "input": encode_x86_input(input),
        });
        match self.rpc(&req) {
            Ok(resp) => decode_x86_outcome(&resp),
            Err(e) => X86Outcome::OracleError(e),
        }
    }

    fn run_batch(&mut self, inputs: &[X86TestInput]) -> Vec<X86Outcome> {
        let mut all = Vec::with_capacity(inputs.len());
        for chunk in inputs.chunks(BATCH_CHUNK_SIZE) {
            let encoded: Vec<Value> = chunk.iter().map(encode_x86_input).collect();
            let req = json!({
                "cmd": "run_batch",
                "inputs": encoded,
            });
            match self.rpc(&req) {
                Ok(resp) => {
                    if let Some(arr) = resp.get("results").and_then(Value::as_array)
                        && arr.len() == chunk.len()
                    {
                        for item in arr {
                            all.push(decode_x86_outcome(item));
                        }
                    } else {
                        let msg = format!("malformed run_batch response: {resp}");
                        for _ in chunk {
                            all.push(X86Outcome::OracleError(msg.clone()));
                        }
                    }
                }
                Err(e) => {
                    for _ in chunk {
                        all.push(X86Outcome::OracleError(e.clone()));
                    }
                }
            }
        }
        all
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_encode_x86_input_cpu_profile_optional() {
        let st = X86State::new(0x40_0000, 0x50_0800);
        let inp_default = X86TestInput::single_insn(st.clone(), vec![0x90]);
        let j_default = encode_x86_input(&inp_default);
        assert!(
            j_default.get("cpu_profile").is_none(),
            "expected cpu_profile to be omitted when None, got {j_default}"
        );

        let inp_baseline = X86TestInput::single_insn(st, vec![0x0f, 0xa2]).with_cpu_profile("baseline");
        let j_baseline = encode_x86_input(&inp_baseline);
        assert_eq!(
            j_baseline.get("cpu_profile").and_then(Value::as_str),
            Some("baseline")
        );
    }

    #[test]
    fn test_encode_and_parse_ymm_hi_json() {
        let mut st = X86State::new(0x40_0000, 0x50_0800);
        // Zero ymm_hi is omitted from initial JSON.
        let j_zero = encode_x86_input(&X86TestInput::single_insn(st.clone(), vec![0x90]));
        assert!(j_zero["initial"].get("ymm_hi").is_none());

        // Non-zero ymm_hi is serialized as 16 × "0x%032x".
        st.ymm_hi[0] = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
        st.ymm_hi[15] = u128::MAX;
        let j_nz = encode_x86_input(&X86TestInput::single_insn(st.clone(), vec![0x90]));
        let arr = j_nz["initial"]["ymm_hi"]
            .as_array()
            .expect("ymm_hi array present");
        assert_eq!(arr.len(), 16);
        assert_eq!(
            arr[0].as_str(),
            Some("0x0123456789abcdeffedcba9876543210")
        );
        assert_eq!(arr[1].as_str(), Some("0x00000000000000000000000000000000"));
        assert_eq!(
            arr[15].as_str(),
            Some("0xffffffffffffffffffffffffffffffff")
        );

        // parse_state parses hex-string ymm_hi and defaults to zeros when absent.
        let zeros_gpr = [0u64; 16];
        let zeros_xmm = [[0u64; 2]; 16];
        let mut state_json = json!({
            "gpr": zeros_gpr,
            "rip": 0x40_0000u64,
            "rflags": 0x202u64,
            "fs_base": 0u64,
            "xmm": zeros_xmm,
            "mxcsr": 0x1f80u32,
            "mem": {}
        });
        let parsed_default = parse_state(&state_json).expect("parse without ymm_hi");
        assert_eq!(parsed_default.ymm_hi, [0u128; 16]);

        state_json
            .as_object_mut()
            .unwrap()
            .insert("ymm_hi".to_string(), json!(arr));
        let parsed_hex = parse_state(&state_json).expect("parse hex ymm_hi");
        assert_eq!(parsed_hex.ymm_hi[0], st.ymm_hi[0]);
        assert_eq!(parsed_hex.ymm_hi[15], st.ymm_hi[15]);
    }

    #[test]
    fn test_encode_and_parse_avx512_json() {
        let st = X86State::new(0x40_0000, 0x50_0800);
        // Zero AVX-512 extension omits zmm_hi, zmm16_31, kmasks for backward compatibility.
        let full_zero = X86FullTestInput {
            input: X86TestInput::single_insn(st.clone(), vec![0x90]),
            avx512: Some(X86Avx512Ext::default()),
            cpu_profile_json: None,
        };
        let j_zero = encode_x86_full_input(&full_zero);
        assert!(j_zero["initial"].get("zmm_hi").is_none());
        assert!(j_zero["initial"].get("zmm16_31").is_none());
        assert!(j_zero["initial"].get("kmasks").is_none());

        // Non-zero AVX-512 state serializes in exact Lean Serve.lean contract format.
        let mut full_st = X86FullState::from_base(st.clone());
        let z0 = [
            0x0001_0002_0003_0004,
            0x0101_0102_0103_0104,
            0x0201_0202_0203_0204,
            0x0301_0302_0303_0304,
            0x0401_0402_0403_0404,
            0x0501_0502_0503_0504,
            0x0601_0602_0603_0604,
            0x0701_0702_0703_0704,
        ];
        let z27 = [
            0xa0, 0xa1, 0xa2, 0xa3, 0xa4, 0xa5, 0xa6, 0xa7,
        ];
        full_st.set_zmm_u64(0, z0);
        full_st.set_zmm_u64(27, z27);
        full_st.set_k(1, 0x0000_0000_0000_a55a);
        full_st.set_k(7, 0xffff_0000_1234_5678);

        let full_nz = X86FullTestInput {
            input: X86TestInput::single_insn(full_st.base.clone(), vec![0x90]),
            avx512: Some(full_st.avx512.clone()),
            cpu_profile_json: Some(json!({
                "base": "x86_64_v4_crypto",
                "avx512vl": false
            })),
        };
        let j_nz = encode_x86_full_input(&full_nz);
        let init = &j_nz["initial"];
        assert_eq!(init["zmm_hi"].as_array().unwrap().len(), 16);
        assert_eq!(
            init["zmm_hi"][0],
            json!([z0[4], z0[5], z0[6], z0[7]])
        );
        assert_eq!(init["zmm16_31"].as_array().unwrap().len(), 16);
        assert_eq!(init["zmm16_31"][27 - 16], json!(z27));
        assert_eq!(init["kmasks"].as_array().unwrap().len(), 8);
        assert_eq!(init["kmasks"][1].as_u64(), Some(0xa55a));
        assert_eq!(init["kmasks"][7].as_u64(), Some(0xffff_0000_1234_5678));
        assert_eq!(j_nz["cpu_profile"]["avx512vl"].as_bool(), Some(false));

        // Round-trip through parse_full_state (both absent and present AVX-512 fields).
        let zeros_gpr = [0u64; 16];
        let zeros_xmm = [[0u64; 2]; 16];
        let mut state_json = json!({
            "gpr": zeros_gpr,
            "rip": 0x40_0000u64,
            "rflags": 0x202u64,
            "fs_base": 0u64,
            "xmm": zeros_xmm,
            "mxcsr": 0x1f80u32,
            "mem": {}
        });
        let parsed_empty = parse_full_state(&state_json).expect("parse without avx512 fields");
        assert!(parsed_empty.avx512.is_zero());

        let obj = state_json.as_object_mut().unwrap();
        obj.insert("xmm".to_string(), init["xmm"].clone());
        obj.insert("ymm_hi".to_string(), init["ymm_hi"].clone());
        obj.insert("zmm_hi".to_string(), init["zmm_hi"].clone());
        obj.insert("zmm16_31".to_string(), init["zmm16_31"].clone());
        obj.insert("kmasks".to_string(), init["kmasks"].clone());
        let parsed_full = parse_full_state(&state_json).expect("parse with avx512 fields");
        assert_eq!(parsed_full.get_zmm_u64(0), z0);
        assert_eq!(parsed_full.get_zmm_u64(27), z27);
        assert_eq!(parsed_full.get_k(1), 0xa55a);
        assert_eq!(parsed_full.get_k(7), 0xffff_0000_1234_5678);
    }

    #[test]
    fn test_decode_undef_gpr_hi32_mask_and_diff_full() {
        let zeros_gpr = [0u64; 16];
        let zeros_xmm = [[0u64; 2]; 16];
        let state_json = json!({
            "gpr": zeros_gpr,
            "rip": 0x40_0000u64,
            "rflags": 0x202u64,
            "fs_base": 0u64,
            "xmm": zeros_xmm,
            "mxcsr": 0x1f80u32,
            "mem": {}
        });
        // Absent undef_gpr_hi32_mask defaults to 0.
        let resp_absent = json!({
            "status": "ok",
            "state": state_json,
            "undef_flags_mask": 0x8d5u64,
            "undef_gpr_mask": 0u16
        });
        match decode_x86_outcome(&resp_absent) {
            X86Outcome::Ok(o) => assert_eq!(o.undef_gpr_hi32_mask, 0),
            other => panic!("unexpected outcome: {other:?}"),
        }
        // Present undef_gpr_hi32_mask parses accurately.
        let resp_present = json!({
            "status": "ok",
            "state": state_json,
            "undef_flags_mask": 0u64,
            "undef_gpr_mask": 0u16,
            "undef_gpr_hi32_mask": 8u16
        });
        match decode_x86_outcome(&resp_present) {
            X86Outcome::Ok(o) => assert_eq!(o.undef_gpr_hi32_mask, 8),
            other => panic!("unexpected outcome: {other:?}"),
        }
        match decode_x86_full_outcome(&resp_present) {
            X86FullOutcome::Ok(o) => assert_eq!(o.undef_gpr_hi32_mask, 8),
            other => panic!("unexpected full outcome: {other:?}"),
        }

        // diff_full ignores upper 32 bits when undef_gpr_hi32 bit is set, still catches low-32 diff.
        let mut s1 = X86FullState::from_base(X86State::new(0x40_0000, 0x50_0800));
        s1.base.gpr[3] = 0xdead_beef_cafe_babe;
        let mut s2 = s1.clone();
        s2.base.gpr[3] = 0x0000_0000_cafe_babe;
        assert!(s1.diff_full(&s2, 0, 0, 1u16 << 3).is_empty());
        assert_eq!(s1.diff_full(&s2, 0, 0, 0).len(), 1);
        s2.base.gpr[3] = 0x0000_0000_cafe_babf;
        let diffs = s1.diff_full(&s2, 0, 0, 1u16 << 3);
        assert_eq!(diffs.len(), 1);
        assert!(diffs[0].starts_with("RBX[31:0]:"));
    }
}
