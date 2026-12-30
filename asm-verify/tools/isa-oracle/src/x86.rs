// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Common x86-64 ISA oracle trait, typed architectural state, and differential comparison engine
//! (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (shared interface and state comparator for differential x86-64
//!   ISA testing across Lean semantics, real x86-64 silicon via Linux `ptrace`, and Unicorn).
//! - **Purpose:** Provides zero-dependency Rust types defining:
//!   - [`X86State`]: User-space 64-bit x86-64 architectural state (`RAX..R15`, `RIP`, `RFLAGS`,
//!     `FS_BASE`, `XMM0..XMM15`, `YMM0..YMM15` upper 128 bits `ymm_hi`, `MXCSR`, and watched memory
//!     map).
//!   - [`X86TestInput`]: Variable-length code byte blocks, initial memory, mapped regions with
//!     permissions, watched memory spans, initial state, `exit_rip`, and `max_steps`.
//!   - [`X86StepOutput`], [`X86FaultKind`], and [`X86Outcome`]: Structured execution outcomes
//!     carrying per-step architectural undefined-flag and undefined-GPR masks.
//!   - [`X86Oracle`]: Common trait (`name`, `load`, `step`, `run`, `run_batch`).
//!   - [`diff_x86`] and [`diff_x86_state`]: Typed comparison masking architecturally undefined
//!     status flags and GPRs.
//!
//! # Key Types & Functions
//! - [`X86State`]: Complete user-space x86-64 architectural state.
//! - [`X86TestInput`]: Complete input record for single- or multi-instruction runs.
//! - [`X86StepOutput`], [`X86Outcome`], [`X86FaultKind`]: Post-step state or fault result.
//! - [`X86Oracle`]: Trait implemented by native `ptrace`, Unicorn, and Lean x86-64 oracles.
//! - [`diff_x86`]: Compares two [`X86Outcome`] values respecting undefined flag/GPR masks.
//!
//! # When to Read This File
//! - Read this file when auditing or modifying x86-64 oracle state fields, RFLAGS/GPR undefined
//!   masking policy, or the `X86Oracle` trait contract.

use std::collections::BTreeMap;

use crate::{
    FieldMismatch, MemAccess, TraceOracleKind, format_intervals, mem_accesses_to_intervals,
    subtract_intervals,
};

/// Single-byte x86-64 `NOP` encoding (`0x90`), used to neutralize unmodeled probe inputs.
pub const X86_NOP_BYTE: u8 = 0x90;

/// Sentinel `exit_rip` indicating that execution should run for `max_steps` instructions without
/// stopping early on a target instruction pointer.
pub const X86_NO_EXIT_RIP: u64 = u64::MAX;

/// Standard x86-64 virtual memory page size (4 KiB).
pub const X86_PAGE_SIZE: u64 = 0x1000;

/// Permission bit: readable memory region.
pub const PERM_READ: u8 = 1 << 0;
/// Permission bit: writable memory region.
pub const PERM_WRITE: u8 = 1 << 1;
/// Permission bit: executable memory region.
pub const PERM_EXEC: u8 = 1 << 2;
/// Convenience permission mask: read + write (`RW`).
pub const PERM_RW: u8 = PERM_READ | PERM_WRITE;
/// Convenience permission mask: read + execute (`RX`).
pub const PERM_RX: u8 = PERM_READ | PERM_EXEC;
/// Convenience permission mask: read + write + execute (`RWX`).
pub const PERM_RWX: u8 = PERM_READ | PERM_WRITE | PERM_EXEC;

/// `RFLAGS` Carry Flag (`CF`, bit 0).
pub const RFLAGS_CF: u64 = 1 << 0;
/// `RFLAGS` reserved always-1 bit (bit 1).
pub const RFLAGS_RESERVED_1: u64 = 1 << 1;
/// `RFLAGS` Parity Flag (`PF`, bit 2).
pub const RFLAGS_PF: u64 = 1 << 2;
/// `RFLAGS` Auxiliary Carry Flag (`AF`, bit 4).
pub const RFLAGS_AF: u64 = 1 << 4;
/// `RFLAGS` Zero Flag (`ZF`, bit 6).
pub const RFLAGS_ZF: u64 = 1 << 6;
/// `RFLAGS` Sign Flag (`SF`, bit 7).
pub const RFLAGS_SF: u64 = 1 << 7;
/// `RFLAGS` Interrupt Enable Flag (`IF`, bit 9).
pub const RFLAGS_IF: u64 = 1 << 9;
/// `RFLAGS` Direction Flag (`DF`, bit 10).
pub const RFLAGS_DF: u64 = 1 << 10;
/// `RFLAGS` Overflow Flag (`OF`, bit 11).
pub const RFLAGS_OF: u64 = 1 << 11;

/// Default user-space `RFLAGS` value (reserved bit 1 + `IF`, all arithmetic flags cleared).
pub const RFLAGS_DEFAULT: u64 = RFLAGS_RESERVED_1 | RFLAGS_IF;

/// Mask of the six x86-64 arithmetic status flags:
/// `CF` (0), `PF` (2), `AF` (4), `ZF` (6), `SF` (7), and `OF` (11).
pub const RFLAGS_STATUS_MASK: u64 =
    RFLAGS_CF | RFLAGS_PF | RFLAGS_AF | RFLAGS_ZF | RFLAGS_SF | RFLAGS_OF;

/// Mask of the six arithmetic status flags plus the Direction Flag (`DF`, bit 10).
pub const RFLAGS_COMPARE_MASK: u64 = RFLAGS_STATUS_MASK | RFLAGS_DF;

/// Architectural reset value of `MXCSR` (all 6 SIMD FP exceptions masked, round-to-nearest-even).
pub const MXCSR_DEFAULT: u32 = 0x1f80;

/// Mask of architectural `MXCSR` bits `[15:0]` (status flags `[5:0]`, DAZ `[6]`, masks `[12:7]`,
/// rounding control `[14:13]`, FTZ `[15]`).
pub const MXCSR_MASK: u32 = 0x0000_ffff;

/// Mask of sticky SIMD FP exception status bits `MXCSR[5:0]` (`IE`, `DE`, `ZE`, `OE`, `UE`, `PE`).
pub const MXCSR_STATUS_MASK: u32 = 0x0000_003f;

/// Mask of `MXCSR` control bits `[15:6]` (`DAZ`, exception masks `[12:7]`, rounding control
/// `[14:13]`, `FTZ`).
pub const MXCSR_CTRL_MASK: u32 = 0x0000_ffc0;

/// Canonical x86-64 GPR register indices (hardware encoding order `0..16`).
pub mod reg {
    pub const RAX: usize = 0;
    pub const RCX: usize = 1;
    pub const RDX: usize = 2;
    pub const RBX: usize = 3;
    pub const RSP: usize = 4;
    pub const RBP: usize = 5;
    pub const RSI: usize = 6;
    pub const RDI: usize = 7;
    pub const R8: usize = 8;
    pub const R9: usize = 9;
    pub const R10: usize = 10;
    pub const R11: usize = 11;
    pub const R12: usize = 12;
    pub const R13: usize = 13;
    pub const R14: usize = 14;
    pub const R15: usize = 15;
}

/// Canonical x86-64 GPR names indexed by hardware encoding (`0..16`).
pub const X86_GPR_NAMES: [&str; 16] = [
    "RAX", "RCX", "RDX", "RBX", "RSP", "RBP", "RSI", "RDI", "R8", "R9", "R10", "R11", "R12", "R13",
    "R14", "R15",
];

/// Complete user-space x86-64 architectural state (64-bit mode, little-endian).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86State {
    /// General-purpose registers in hardware encoding order (`RAX..R15`).
    pub gpr: [u64; 16],
    /// Instruction pointer (`RIP`).
    pub rip: u64,
    /// Processor flags (`RFLAGS`).
    pub rflags: u64,
    /// `FS` segment base address (`FS_BASE`, thread-local storage pointer on Linux x86-64).
    pub fs_base: u64,
    /// 128-bit SSE/XMM vector registers `XMM0..XMM15` (bits `[127:0]` of `YMM0..YMM15`).
    pub xmm: [u128; 16],
    /// Upper 128 bits (`[255:128]`) of 256-bit AVX/AVX2 vector registers `YMM0..YMM15`.
    pub ymm_hi: [u128; 16],
    /// SSE control and status register (`MXCSR`).
    pub mxcsr: u32,
    /// Sparse map of watched memory bytes (`addr -> byte`).
    pub mem: BTreeMap<u64, u8>,
}

impl Default for X86State {
    fn default() -> Self {
        Self {
            gpr: [0; 16],
            rip: 0,
            rflags: RFLAGS_DEFAULT,
            fs_base: 0,
            xmm: [0; 16],
            ymm_hi: [0; 16],
            mxcsr: MXCSR_DEFAULT,
            mem: BTreeMap::new(),
        }
    }
}

impl X86State {
    /// Create a default `X86State` with the given initial `rip` and `rsp`.
    pub fn new(rip: u64, rsp: u64) -> Self {
        let mut st = Self {
            rip,
            ..Self::default()
        };
        st.gpr[reg::RSP] = rsp;
        st
    }

    /// Read general-purpose register `idx` (`0 <= idx < 16`).
    pub fn gpr(&self, idx: usize) -> u64 {
        self.gpr[idx]
    }

    /// Set general-purpose register `idx` (`0 <= idx < 16`).
    pub fn set_gpr(&mut self, idx: usize, val: u64) {
        self.gpr[idx] = val;
    }

    /// Return `CF` (Carry Flag, bit 0).
    pub fn flag_cf(&self) -> bool {
        (self.rflags & RFLAGS_CF) != 0
    }

    /// Return `PF` (Parity Flag, bit 2).
    pub fn flag_pf(&self) -> bool {
        (self.rflags & RFLAGS_PF) != 0
    }

    /// Return `AF` (Auxiliary Carry Flag, bit 4).
    pub fn flag_af(&self) -> bool {
        (self.rflags & RFLAGS_AF) != 0
    }

    /// Return `ZF` (Zero Flag, bit 6).
    pub fn flag_zf(&self) -> bool {
        (self.rflags & RFLAGS_ZF) != 0
    }

    /// Return `SF` (Sign Flag, bit 7).
    pub fn flag_sf(&self) -> bool {
        (self.rflags & RFLAGS_SF) != 0
    }

    /// Return `DF` (Direction Flag, bit 10).
    pub fn flag_df(&self) -> bool {
        (self.rflags & RFLAGS_DF) != 0
    }

    /// Return `OF` (Overflow Flag, bit 11).
    pub fn flag_of(&self) -> bool {
        (self.rflags & RFLAGS_OF) != 0
    }

    /// Read a little-endian `u64` from watched memory at `addr`, if all 8 bytes are present.
    pub fn mem_u64(&self, addr: u64) -> Option<u64> {
        let mut buf = [0u8; 8];
        for (i, b) in buf.iter_mut().enumerate() {
            *b = *self.mem.get(&addr.checked_add(i as u64)?)?;
        }
        Some(u64::from_le_bytes(buf))
    }

    /// Read a contiguous byte slice of length `len` from watched memory at `addr`.
    pub fn mem_bytes(&self, addr: u64, len: usize) -> Option<Vec<u8>> {
        let mut out = Vec::with_capacity(len);
        for i in 0..len {
            out.push(*self.mem.get(&addr.checked_add(i as u64)?)?);
        }
        Some(out)
    }
}

/// Canonical input for a single-instruction or multi-instruction x86-64 differential test run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86TestInput {
    /// Variable-length machine-code byte blocks `(base_rip, bytes)`.
    pub code: Vec<(u64, Vec<u8>)>,
    /// Initial data memory writes `(addr, bytes)`.
    pub mem: Vec<(u64, Vec<u8>)>,
    /// Mapped virtual memory regions `(addr, len, perms)` where `perms` is a bitmask of
    /// [`PERM_READ`], [`PERM_WRITE`], and [`PERM_EXEC`].
    pub mapped: Vec<(u64, u64, u8)>,
    /// Memory spans `(addr, len)` to read back into [`X86State::mem`] after execution.
    pub watch: Vec<(u64, usize)>,
    /// Initial architectural state.
    pub initial: X86State,
    /// Stop address (`RIP == exit_rip`), or [`X86_NO_EXIT_RIP`] (`u64::MAX`) for fixed-step runs.
    pub exit_rip: u64,
    /// Maximum number of instructions to step.
    pub max_steps: usize,
    /// Optional architectural `CpuProfile` name for `LeanX86Oracle` (`"baseline"`,
    /// `"x86_64_v2"`, `"x86_64_v3"`, `"x86_64_v3_crypto"`, `"x86_64_v4_crypto"`).
    /// When `None`, the server default (`"x86_64_v3_crypto"`) is used.
    pub cpu_profile: Option<String>,
}

impl X86TestInput {
    /// Construct a single-instruction test input at `initial.rip` mapping a single `RX` code page.
    pub fn single_insn(initial: X86State, code_bytes: Vec<u8>) -> Self {
        let rip = initial.rip;
        let len = (code_bytes.len() as u64).max(1);
        Self {
            code: vec![(rip, code_bytes)],
            mem: Vec::new(),
            mapped: vec![(rip, len, PERM_RX)],
            watch: Vec::new(),
            initial,
            exit_rip: X86_NO_EXIT_RIP,
            max_steps: 1,
            cpu_profile: None,
        }
    }

    /// Set the optional `CpuProfile` name for `LeanX86Oracle` evaluation.
    pub fn with_cpu_profile(mut self, profile: impl Into<String>) -> Self {
        self.cpu_profile = Some(profile.into());
        self
    }

    /// Return a copy of `self` whose entry code block at `initial.rip` is replaced with a single
    /// architectural `NOP` (`0x90`), used to neutralize unmodeled probe encodings in reference
    /// oracle batches without dropping index alignment.
    pub fn neutralized_to_nop(&self) -> Self {
        let mut copy = self.clone();
        let entry = copy.initial.rip;
        for (base, bytes) in &mut copy.code {
            let end = base.saturating_add(bytes.len() as u64);
            if entry >= *base && entry < end {
                let off = (entry - *base) as usize;
                bytes[off] = X86_NOP_BYTE;
            }
        }
        copy
    }
}

/// Post-step state together with architectural undefined-bit masks for differential comparison.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86StepOutput {
    /// Post-execution architectural state (including watched memory in [`X86State::mem`]).
    pub state: X86State,
    /// Bitmask of `RFLAGS` bits that are architecturally undefined for the executed instruction(s)
    /// and must be ignored during oracle comparison (for example `AF` on logic/shift ops, or `OF`
    /// on multi-bit shifts).
    pub undef_flags_mask: u64,
    /// Bitmask of GPR indices (`bit i` = register `i`) whose destination value is architecturally
    /// undefined (for example 16-bit register `shld`/`shrd` when `count > 16`).
    pub undef_gpr_mask: u16,
    /// Bitmask of GPR indices (`bit i` = register `i`) whose upper 32 bits `[63:32]` are
    /// architecturally undefined while bits `[31:0]` remain defined (for example 32-bit `bsf`/`bsr`
    /// on `src == 0` per Intel SDM Footnote 1, or 32-bit `cmpxchg r32, r32` mismatch).
    pub undef_gpr_hi32_mask: u16,
}

impl X86StepOutput {
    /// Wrap a concrete [`X86State`] with zero undefined masks.
    pub fn concrete(state: X86State) -> Self {
        Self {
            state,
            undef_flags_mask: 0,
            undef_gpr_mask: 0,
            undef_gpr_hi32_mask: 0,
        }
    }
}

/// Coarse architectural fault classification across x86-64 oracles.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86FaultKind {
    /// Unmapped address or page permission violation (`#PF` / `SIGSEGV`).
    Unmapped,
    /// Alignment check or bus fault (`#AC` / `SIGBUS`).
    Misaligned,
    /// Undefined / illegal instruction (`#UD` / `SIGILL`).
    Undefined,
    /// Divide error, integer overflow, or unmasked SIMD FP exception (`#DE` / `#XM` / `SIGFPE`).
    Arithmetic,
    /// Software breakpoint or trap (`#BP` / `INT3`).
    Trap,
    /// System call instruction (`SYSCALL` / `INT 0x80`).
    Syscall,
    /// Other architectural exception or general protection fault (`#GP`).
    Other,
}

/// Result of stepping or running an [`X86TestInput`] on an [`X86Oracle`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X86Outcome {
    /// Execution completed normally.
    Ok(X86StepOutput),
    /// Instruction bytes at the current `RIP` are outside the oracle's modeled subset.
    Unmodeled(String),
    /// Execution raised an architectural fault or trap.
    Fault(X86FaultKind),
    /// Execution reached `max_steps` without reaching `exit_rip`.
    StepLimit(X86State),
    /// Internal emulator, `ptrace`, or IPC failure.
    OracleError(String),
}

impl X86Outcome {
    /// Short human-readable summary of the outcome variant.
    pub fn summary(&self) -> String {
        match self {
            Self::Ok(out) => format!("Ok(rip=0x{:016x})", out.state.rip),
            Self::Unmodeled(msg) => format!("Unmodeled({msg})"),
            Self::Fault(kind) => format!("Fault({kind:?})"),
            Self::StepLimit(st) => format!("StepLimit(rip=0x{:016x})", st.rip),
            Self::OracleError(msg) => format!("OracleError({msg})"),
        }
    }
}

/// Coalesce arbitrary `(addr, len, perms)` regions out to 4 KiB page boundaries, combining
/// overlapping page permissions via bitwise OR and merging adjacent pages with identical
/// permissions into sorted `(base, size, perms)` intervals.
pub fn coalesce_x86_pages(regions: &[(u64, u64, u8)]) -> Vec<(u64, u64, u8)> {
    let mut page_perms: BTreeMap<u64, u8> = BTreeMap::new();
    for &(addr, len, perms) in regions {
        if len == 0 {
            continue;
        }
        let start = addr & !(X86_PAGE_SIZE - 1);
        let end = addr
            .saturating_add(len)
            .saturating_add(X86_PAGE_SIZE - 1)
            & !(X86_PAGE_SIZE - 1);
        let mut page = start;
        while page < end {
            page_perms
                .entry(page)
                .and_modify(|p| *p |= perms)
                .or_insert(perms);
            match page.checked_add(X86_PAGE_SIZE) {
                Some(next) => page = next,
                None => break,
            }
        }
    }

    let mut merged: Vec<(u64, u64, u8)> = Vec::new();
    for (page, perms) in page_perms {
        if let Some(last) = merged.last_mut()
            && last.0.saturating_add(last.1) == page
            && last.2 == perms
        {
            last.1 = last.1.saturating_add(X86_PAGE_SIZE);
            continue;
        }
        merged.push((page, X86_PAGE_SIZE, perms));
    }
    merged
}

/// Common interface implemented by all x86-64 ISA evaluators (native `ptrace`, Unicorn, Lean).
pub trait X86Oracle {
    /// Human-readable oracle identifier (e.g. `"NativeX86"`, `"UnicornX86"`, `"LeanX86"`).
    fn name(&self) -> &'static str;

    /// Reset the oracle and load `input` (mapped pages, code bytes, data bytes, and registers).
    fn load(&mut self, input: &X86TestInput) -> Result<(), String>;

    /// Execute one architectural instruction from the currently loaded state.
    fn step(&mut self) -> X86Outcome;

    /// Load `input` and execute up to `input.max_steps` instructions until `RIP == input.exit_rip`.
    fn run(&mut self, input: &X86TestInput) -> X86Outcome {
        if let Err(err) = self.load(input) {
            return X86Outcome::OracleError(err);
        }
        if input.max_steps == 0 {
            if input.initial.rip == input.exit_rip {
                return X86Outcome::Ok(X86StepOutput::concrete(input.initial.clone()));
            }
            return X86Outcome::StepLimit(input.initial.clone());
        }

        let mut steps = 0usize;
        let mut accum_undef_flags = 0u64;
        let mut accum_undef_gpr = 0u16;
        let mut accum_undef_gpr_hi32 = 0u16;
        loop {
            match self.step() {
                X86Outcome::Ok(mut out) => {
                    steps += 1;
                    accum_undef_flags |= out.undef_flags_mask;
                    accum_undef_gpr |= out.undef_gpr_mask;
                    accum_undef_gpr_hi32 |= out.undef_gpr_hi32_mask;
                    out.undef_flags_mask = accum_undef_flags;
                    out.undef_gpr_mask = accum_undef_gpr;
                    out.undef_gpr_hi32_mask = accum_undef_gpr_hi32;
                    if out.state.rip == input.exit_rip
                        || (input.exit_rip == X86_NO_EXIT_RIP && steps >= input.max_steps)
                    {
                        return X86Outcome::Ok(out);
                    }
                    if steps >= input.max_steps {
                        return X86Outcome::StepLimit(out.state);
                    }
                }
                other => return other,
            }
        }
    }

    /// Execute a batch of independent [`X86TestInput`] records and return one [`X86Outcome`] each.
    fn run_batch(&mut self, inputs: &[X86TestInput]) -> Vec<X86Outcome> {
        inputs.iter().map(|inp| self.run(inp)).collect()
    }
}

/// Policy governing x86-64 differential comparison, unmodeled neutralization, and multi-oracle
/// adjudication (mirroring ARM64's [`crate::Policy`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86Policy {
    /// Rewrite unmodeled (`X86Outcome::Unmodeled`) single-instruction probe inputs to `NOP`
    /// (`0x90`) when preparing reference-oracle batches.
    pub neutralize_unmodeled_to_nop: bool,
    /// When Lean and authoritative Sail x86-64 agree (`X86Outcome::Ok` or matching fault) and
    /// Unicorn diverges, adjudicate the divergence as a Unicorn TCG quirk.
    pub sail_adjudicates_unicorn_quirks: bool,
    /// Whether `RFLAGS.DF` (bit 10) is compared alongside the 6 arithmetic status flags (`true`).
    pub compare_df: bool,
    /// Whether `MXCSR` status flags (`[5:0]`) are compared (`true`).
    pub compare_mxcsr_status: bool,
    /// Whether `MXCSR` control bits (`[15:6]`) are compared (`true`).
    pub compare_mxcsr_ctrl: bool,
    /// Whether `FS_BASE` is compared (`true`).
    pub compare_fs_base: bool,
    /// Whether the upper 128 bits of `YMM0..YMM15` (`ymm_hi`) are compared (`true`; disabled for
    /// 128-bit-only oracles such as `SailX86Oracle`).
    pub compare_ymm_hi: bool,
    /// Allow Linux `SIGSEGV` (`Unmapped`) to match architectural `#GP` (`Other`, e.g. unaligned
    /// `MOVAPS`/`MOVAPD`/`MOVDQA` or invalid `LDMXCSR` reserved bits on native Linux `ptrace`).
    pub allow_gp_as_unmapped: bool,
    /// Extra `RFLAGS` bits to mask during comparison (OR'd with per-step `undef_flags_mask`).
    pub extra_undef_flags: u64,
    /// Extra GPR bitmask to ignore during comparison (OR'd with per-step `undef_gpr_mask`).
    pub extra_undef_gpr: u16,
    /// Extra GPR bitmask whose upper 32 bits `[63:32]` are ignored during comparison while low
    /// 32 bits `[31:0]` are still checked (OR'd with per-step `undef_gpr_hi32_mask`).
    pub extra_undef_gpr_hi32: u16,
}

impl Default for X86Policy {
    fn default() -> Self {
        Self {
            neutralize_unmodeled_to_nop: true,
            sail_adjudicates_unicorn_quirks: true,
            compare_df: true,
            compare_mxcsr_status: true,
            compare_mxcsr_ctrl: true,
            compare_fs_base: true,
            compare_ymm_hi: true,
            allow_gp_as_unmapped: false,
            extra_undef_flags: 0,
            extra_undef_gpr: 0,
            extra_undef_gpr_hi32: 0,
        }
    }
}

/// Verdict of a 3-way x86-64 comparison between Lean, authoritative Sail x86-64, and optional
/// Unicorn (mirroring ARM64's [`crate::ThreeWayVerdict`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X86ThreeWayVerdict {
    /// Lean agreed with Sail (and Unicorn, if present).
    Match,
    /// Lean and Sail agreed, while Unicorn diverged due to a Unicorn/QEMU TCG quirk.
    UnicornQuirkAdjudicatedBySail {
        unicorn_mismatches: Vec<FieldMismatch>,
    },
    /// Lean diverged from an active oracle.
    Mismatch {
        oracle_name: &'static str,
        mismatches: Vec<FieldMismatch>,
    },
}

/// Compare two [`X86State`] snapshots under `policy`, masking architecturally undefined flags/GPRs.
pub fn diff_x86_state_with_policy(
    expected: &X86State,
    actual: &X86State,
    undef_flags_mask: u64,
    undef_gpr_mask: u16,
    policy: &X86Policy,
) -> Vec<FieldMismatch> {
    diff_x86_state_with_masks(
        expected,
        actual,
        undef_flags_mask,
        undef_gpr_mask,
        0,
        policy,
    )
}

/// Compare two [`X86State`] snapshots under `policy`, masking architecturally undefined flags,
/// full 64-bit GPRs (`undef_gpr_mask`), and upper 32-bit GPR halves (`undef_gpr_hi32_mask`).
pub fn diff_x86_state_with_masks(
    expected: &X86State,
    actual: &X86State,
    undef_flags_mask: u64,
    undef_gpr_mask: u16,
    undef_gpr_hi32_mask: u16,
    policy: &X86Policy,
) -> Vec<FieldMismatch> {
    let mut errs = Vec::new();
    let eff_gpr_mask = undef_gpr_mask | policy.extra_undef_gpr;
    let eff_gpr_hi32_mask = undef_gpr_hi32_mask | policy.extra_undef_gpr_hi32;
    let eff_flags_mask = undef_flags_mask | policy.extra_undef_flags;

    for (idx, &name) in X86_GPR_NAMES.iter().enumerate() {
        if (eff_gpr_mask & (1u16 << idx)) != 0 {
            continue;
        }
        if (eff_gpr_hi32_mask & (1u16 << idx)) != 0 {
            if (expected.gpr[idx] as u32) != (actual.gpr[idx] as u32) {
                errs.push(FieldMismatch {
                    field: format!("{name}[31:0]"),
                    lhs: format!("0x{:08x}", expected.gpr[idx] as u32),
                    rhs: format!("0x{:08x}", actual.gpr[idx] as u32),
                });
            }
        } else if expected.gpr[idx] != actual.gpr[idx] {
            errs.push(FieldMismatch {
                field: name.to_string(),
                lhs: format!("0x{:016x}", expected.gpr[idx]),
                rhs: format!("0x{:016x}", actual.gpr[idx]),
            });
        }
    }

    if expected.rip != actual.rip {
        errs.push(FieldMismatch {
            field: "RIP".to_string(),
            lhs: format!("0x{:016x}", expected.rip),
            rhs: format!("0x{:016x}", actual.rip),
        });
    }

    let base_flag_mask = if policy.compare_df {
        RFLAGS_COMPARE_MASK
    } else {
        RFLAGS_STATUS_MASK
    };
    let flag_mask = base_flag_mask & !eff_flags_mask;
    let exp_flags = expected.rflags & flag_mask;
    let act_flags = actual.rflags & flag_mask;
    if exp_flags != act_flags {
        errs.push(FieldMismatch {
            field: "RFLAGS".to_string(),
            lhs: format!("0x{exp_flags:04x} (mask=0x{flag_mask:04x})"),
            rhs: format!("0x{act_flags:04x} (mask=0x{flag_mask:04x})"),
        });
    }

    if policy.compare_fs_base && expected.fs_base != actual.fs_base {
        errs.push(FieldMismatch {
            field: "FS_BASE".to_string(),
            lhs: format!("0x{:016x}", expected.fs_base),
            rhs: format!("0x{:016x}", actual.fs_base),
        });
    }

    for idx in 0..16 {
        if expected.xmm[idx] != actual.xmm[idx] {
            errs.push(FieldMismatch {
                field: format!("XMM{idx}"),
                lhs: format!("0x{:032x}", expected.xmm[idx]),
                rhs: format!("0x{:032x}", actual.xmm[idx]),
            });
        }
    }

    if policy.compare_ymm_hi {
        for idx in 0..16 {
            if expected.ymm_hi[idx] != actual.ymm_hi[idx] {
                errs.push(FieldMismatch {
                    field: format!("YMM{idx}_HI"),
                    lhs: format!("0x{:032x}", expected.ymm_hi[idx]),
                    rhs: format!("0x{:032x}", actual.ymm_hi[idx]),
                });
            }
        }
    }

    let mut mxcsr_mask = 0u32;
    if policy.compare_mxcsr_status {
        mxcsr_mask |= MXCSR_STATUS_MASK;
    }
    if policy.compare_mxcsr_ctrl {
        mxcsr_mask |= MXCSR_CTRL_MASK;
    }
    if mxcsr_mask != 0 {
        let exp_mxcsr = expected.mxcsr & mxcsr_mask;
        let act_mxcsr = actual.mxcsr & mxcsr_mask;
        if exp_mxcsr != act_mxcsr {
            errs.push(FieldMismatch {
                field: "MXCSR".to_string(),
                lhs: format!("0x{exp_mxcsr:04x}"),
                rhs: format!("0x{act_mxcsr:04x}"),
            });
        }
    }

    let mut exp_it = expected.mem.iter().peekable();
    let mut act_it = actual.mem.iter().peekable();
    loop {
        match (exp_it.peek(), act_it.peek()) {
            (Some(&(&ea, &eb)), Some(&(&aa, &ab))) => {
                if ea == aa {
                    if eb != ab {
                        errs.push(FieldMismatch {
                            field: format!("Mem[0x{ea:016x}]"),
                            lhs: format!("0x{eb:02x}"),
                            rhs: format!("0x{ab:02x}"),
                        });
                    }
                    exp_it.next();
                    act_it.next();
                } else if ea < aa {
                    errs.push(FieldMismatch {
                        field: format!("Mem[0x{ea:016x}]"),
                        lhs: format!("0x{eb:02x}"),
                        rhs: "<missing>".to_string(),
                    });
                    exp_it.next();
                } else {
                    errs.push(FieldMismatch {
                        field: format!("Mem[0x{aa:016x}]"),
                        lhs: "<missing>".to_string(),
                        rhs: format!("0x{ab:02x}"),
                    });
                    act_it.next();
                }
            }
            (Some(&(&ea, &eb)), None) => {
                errs.push(FieldMismatch {
                    field: format!("Mem[0x{ea:016x}]"),
                    lhs: format!("0x{eb:02x}"),
                    rhs: "<missing>".to_string(),
                });
                exp_it.next();
            }
            (None, Some(&(&aa, &ab))) => {
                errs.push(FieldMismatch {
                    field: format!("Mem[0x{aa:016x}]"),
                    lhs: "<missing>".to_string(),
                    rhs: format!("0x{ab:02x}"),
                });
                act_it.next();
            }
            (None, None) => break,
        }
    }

    errs
}

/// Compare two [`X86Outcome`] values under `policy`.
pub fn diff_x86_with_policy(
    expected: &X86Outcome,
    actual: &X86Outcome,
    policy: &X86Policy,
) -> Vec<FieldMismatch> {
    match (expected, actual) {
        (X86Outcome::Ok(ea), X86Outcome::Ok(eb)) => {
            let eff_flags = ea.undef_flags_mask | eb.undef_flags_mask;
            let eff_gpr = ea.undef_gpr_mask | eb.undef_gpr_mask;
            let eff_gpr_hi32 = ea.undef_gpr_hi32_mask | eb.undef_gpr_hi32_mask;
            diff_x86_state_with_masks(
                &ea.state,
                &eb.state,
                eff_flags,
                eff_gpr,
                eff_gpr_hi32,
                policy,
            )
        }
        (X86Outcome::Unmodeled(_), X86Outcome::Unmodeled(_)) => Vec::new(),
        (X86Outcome::Fault(ka), X86Outcome::Fault(kb)) => {
            if ka == kb
                || (policy.allow_gp_as_unmapped
                    && matches!(
                        (ka, kb),
                        (X86FaultKind::Unmapped, X86FaultKind::Other)
                            | (X86FaultKind::Other, X86FaultKind::Unmapped)
                    ))
            {
                Vec::new()
            } else {
                vec![FieldMismatch {
                    field: "fault_kind".to_string(),
                    lhs: format!("{ka:?}"),
                    rhs: format!("{kb:?}"),
                }]
            }
        }
        (X86Outcome::StepLimit(sa), X86Outcome::StepLimit(sb)) => {
            if sa.rip == sb.rip {
                Vec::new()
            } else {
                vec![FieldMismatch {
                    field: "step_limit.rip".to_string(),
                    lhs: format!("0x{:016x}", sa.rip),
                    rhs: format!("0x{:016x}", sb.rip),
                }]
            }
        }
        _ => vec![FieldMismatch {
            field: "outcome".to_string(),
            lhs: expected.summary(),
            rhs: actual.summary(),
        }],
    }
}

impl X86Policy {
    /// Compare `lean` against authoritative `sail` and optional `unicorn` according to `self`.
    pub fn adjudicate_three_way(
        &self,
        lean: &X86Outcome,
        sail: &X86Outcome,
        unicorn: Option<&X86Outcome>,
    ) -> X86ThreeWayVerdict {
        let sail_mismatches = diff_x86_with_policy(lean, sail, self);
        if !sail_mismatches.is_empty() {
            return X86ThreeWayVerdict::Mismatch {
                oracle_name: "SailX86",
                mismatches: sail_mismatches,
            };
        }
        if let Some(uc) = unicorn {
            let uc_mismatches = diff_x86_with_policy(lean, uc, self);
            if !uc_mismatches.is_empty() {
                if self.sail_adjudicates_unicorn_quirks
                    && matches!(lean, X86Outcome::Ok(_) | X86Outcome::Fault(_))
                    && matches!(sail, X86Outcome::Ok(_) | X86Outcome::Fault(_))
                {
                    return X86ThreeWayVerdict::UnicornQuirkAdjudicatedBySail {
                        unicorn_mismatches: uc_mismatches,
                    };
                }
                return X86ThreeWayVerdict::Mismatch {
                    oracle_name: "UnicornX86",
                    mismatches: uc_mismatches,
                };
            }
        }
        X86ThreeWayVerdict::Match
    }
}

/// Architectural effect trace emitted by a single stepped x86-64 instruction (mirroring ARM64's
/// [`crate::StepEffectTrace`]).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct X86StepEffectTrace {
    /// Instruction address (`RIP`) at entry to this step.
    pub rip: u64,
    /// Architectural instruction pointer after this step (`next_rip`).
    pub next_rip: u64,
    /// Data memory reads observed during this step (excluding instruction fetch).
    pub mem_reads: Vec<MemAccess>,
    /// Data memory writes observed during this step.
    pub mem_writes: Vec<MemAccess>,
}

/// Compare two single-step x86-64 effect traces (`lean` vs `oracle`), returning all mismatches.
pub fn diff_x86_step_effects(
    lean: &X86StepEffectTrace,
    oracle: &X86StepEffectTrace,
    oracle_kind: TraceOracleKind,
) -> Vec<FieldMismatch> {
    let mut errs = Vec::new();
    if lean.rip != oracle.rip {
        errs.push(FieldMismatch {
            field: "effect.rip".to_string(),
            lhs: format!("0x{:016x}", lean.rip),
            rhs: format!("0x{:016x}", oracle.rip),
        });
    }
    if lean.next_rip != oracle.next_rip {
        errs.push(FieldMismatch {
            field: "effect.next_rip".to_string(),
            lhs: format!("0x{:016x}", lean.next_rip),
            rhs: format!("0x{:016x}", oracle.next_rip),
        });
    }
    let lean_reads = mem_accesses_to_intervals(&lean.mem_reads);
    let oracle_reads = mem_accesses_to_intervals(&oracle.mem_reads);
    let missing_reads = subtract_intervals(&oracle_reads, &lean_reads);
    if !missing_reads.is_empty() {
        errs.push(FieldMismatch {
            field: format!("effect.mem_reads({oracle_kind:?}_not_in_lean)"),
            lhs: format_intervals(&lean_reads),
            rhs: format_intervals(&oracle_reads),
        });
    }
    let extra_reads = subtract_intervals(&lean_reads, &oracle_reads);
    if !extra_reads.is_empty() {
        errs.push(FieldMismatch {
            field: format!("effect.mem_reads(lean_not_in_{oracle_kind:?})"),
            lhs: format_intervals(&lean_reads),
            rhs: format_intervals(&oracle_reads),
        });
    }
    let lean_writes = mem_accesses_to_intervals(&lean.mem_writes);
    let oracle_writes = mem_accesses_to_intervals(&oracle.mem_writes);
    let missing_writes = subtract_intervals(&oracle_writes, &lean_writes);
    if !missing_writes.is_empty() {
        errs.push(FieldMismatch {
            field: format!("effect.mem_writes({oracle_kind:?}_not_in_lean)"),
            lhs: format_intervals(&lean_writes),
            rhs: format_intervals(&oracle_writes),
        });
    }
    let extra_writes = subtract_intervals(&lean_writes, &oracle_writes);
    if !extra_writes.is_empty() {
        errs.push(FieldMismatch {
            field: format!("effect.mem_writes(lean_not_in_{oracle_kind:?})"),
            lhs: format_intervals(&lean_writes),
            rhs: format_intervals(&oracle_writes),
        });
    }
    errs
}

/// Compare two [`X86State`] snapshots, ignoring GPRs set in `undef_gpr_mask` and `RFLAGS` bits
/// outside `RFLAGS_STATUS_MASK & !undef_flags_mask`.
pub fn diff_x86_state(
    expected: &X86State,
    actual: &X86State,
    undef_flags_mask: u64,
    undef_gpr_mask: u16,
) -> Vec<FieldMismatch> {
    let policy = X86Policy {
        compare_df: false,
        ..X86Policy::default()
    };
    diff_x86_state_with_policy(expected, actual, undef_flags_mask, undef_gpr_mask, &policy)
}

/// Compare two [`X86Outcome`] values, masking architecturally undefined `RFLAGS` bits and GPRs.
///
/// The effective masks are the bitwise OR of the explicit `undef_flags_mask` / `undef_gpr_mask`
/// arguments and any masks carried inside [`X86Outcome::Ok`].
pub fn diff_x86(
    expected: &X86Outcome,
    actual: &X86Outcome,
    undef_flags_mask: u64,
    undef_gpr_mask: u16,
) -> Vec<FieldMismatch> {
    let policy = X86Policy {
        compare_df: false,
        extra_undef_flags: undef_flags_mask,
        extra_undef_gpr: undef_gpr_mask,
        ..X86Policy::default()
    };
    diff_x86_with_policy(expected, actual, &policy)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_x86_state_defaults_and_flags() {
        let mut st = X86State::new(0x400000, 0x500ff0);
        assert_eq!(st.rip, 0x400000);
        assert_eq!(st.gpr(reg::RSP), 0x500ff0);
        assert_eq!(st.mxcsr, MXCSR_DEFAULT);
        assert_eq!(st.rflags, RFLAGS_DEFAULT);

        st.rflags |= RFLAGS_CF | RFLAGS_ZF | RFLAGS_OF | RFLAGS_DF;
        assert!(st.flag_cf());
        assert!(!st.flag_pf());
        assert!(!st.flag_af());
        assert!(st.flag_zf());
        assert!(!st.flag_sf());
        assert!(st.flag_df());
        assert!(st.flag_of());
    }

    #[test]
    fn test_diff_x86_masks_undef_flags_and_gprs() {
        let mut s1 = X86State::new(0x400004, 0x500000);
        s1.set_gpr(reg::RAX, 0xdead_beef);
        s1.rflags = RFLAGS_DEFAULT | RFLAGS_ZF | RFLAGS_AF | RFLAGS_OF;
        s1.fs_base = 0x600000;
        s1.xmm[3] = 0x1122_3344_5566_7788_99aa_bbcc_ddee_ff00;
        s1.mem.insert(0x500000, 0xaa);

        let mut s2 = s1.clone();
        s2.set_gpr(reg::RAX, 0x1234_5678);
        // Differ only in AF, OF, and non-status bit IF (which is outside RFLAGS_STATUS_MASK).
        s2.rflags = RFLAGS_RESERVED_1 | RFLAGS_ZF;

        let o1 = X86Outcome::Ok(X86StepOutput::concrete(s1));
        let o2 = X86Outcome::Ok(X86StepOutput::concrete(s2));

        // Without masks: RAX and RFLAGS both differ.
        let errs = diff_x86(&o1, &o2, 0, 0);
        assert_eq!(errs.len(), 2);
        assert_eq!(errs[0].field, "RAX");
        assert_eq!(errs[1].field, "RFLAGS");

        // Masking AF|OF and RAX eliminates both mismatches.
        let errs_masked = diff_x86(&o1, &o2, RFLAGS_AF | RFLAGS_OF, 1u16 << reg::RAX);
        assert!(errs_masked.is_empty());
    }

    #[test]
    fn test_diff_x86_undef_gpr_hi32_mask() {
        let mut s1 = X86State::new(0x400004, 0x500000);
        s1.set_gpr(reg::RBX, 0xdead_beef_1234_5678);
        let mut s2 = s1.clone();
        s2.set_gpr(reg::RBX, 0x0000_0000_1234_5678);

        let o1 = X86Outcome::Ok(X86StepOutput {
            state: s1.clone(),
            undef_flags_mask: 0,
            undef_gpr_mask: 0,
            undef_gpr_hi32_mask: 1u16 << reg::RBX,
        });
        let o2 = X86Outcome::Ok(X86StepOutput::concrete(s2));
        // Upper 32 bits ignored when low 32 bits match.
        assert!(diff_x86_with_policy(&o1, &o2, &X86Policy::default()).is_empty());

        // Low 32-bit mismatch is still caught even when undef_gpr_hi32_mask is set!
        let mut s3 = s1;
        s3.set_gpr(reg::RBX, 0x0000_0000_1234_5679);
        let o3 = X86Outcome::Ok(X86StepOutput::concrete(s3));
        let errs = diff_x86_with_policy(&o1, &o3, &X86Policy::default());
        assert_eq!(errs.len(), 1);
        assert_eq!(errs[0].field, "RBX[31:0]");
    }

    #[test]
    fn test_diff_x86_detects_xmm_mxcsr_fs_and_mem() {
        let mut s1 = X86State::new(0x400004, 0x500000);
        s1.fs_base = 0x700000;
        s1.xmm[15] = 1;
        s1.ymm_hi[7] = 0xaaaa_bbbb_cccc_dddd_eeee_ffff_1111_2222;
        s1.mxcsr = MXCSR_DEFAULT;
        s1.mem.insert(0x500010, 0x42);

        let mut s2 = s1.clone();
        s2.fs_base = 0x700008;
        s2.xmm[15] = 2;
        s2.ymm_hi[7] = 0;
        s2.mxcsr = MXCSR_DEFAULT | 0x1;
        s2.mem.insert(0x500010, 0x43);

        let errs = diff_x86_state(&s1, &s2, 0, 0);
        let fields: Vec<&str> = errs.iter().map(|e| e.field.as_str()).collect();
        assert_eq!(
            fields,
            vec!["FS_BASE", "XMM15", "YMM7_HI", "MXCSR", "Mem[0x0000000000500010]"]
        );

        // Skipping ymm_hi comparison (e.g. for 128-bit SailX86Oracle) suppresses YMM7_HI.
        let no_ymm_policy = X86Policy {
            compare_ymm_hi: false,
            ..X86Policy::default()
        };
        let errs_no_ymm = diff_x86_state_with_policy(&s1, &s2, 0, 0, &no_ymm_policy);
        let fields_no_ymm: Vec<&str> = errs_no_ymm.iter().map(|e| e.field.as_str()).collect();
        assert_eq!(
            fields_no_ymm,
            vec!["FS_BASE", "XMM15", "MXCSR", "Mem[0x0000000000500010]"]
        );
    }

    #[test]
    fn test_coalesce_x86_pages_merges_perms_and_adjacent() {
        let coalesced = coalesce_x86_pages(&[
            (0x400100, 0x100, PERM_RX),
            (0x400800, 0x100, PERM_RW),
            (0x401000, 0x1000, PERM_RWX),
            (0x500000, 0x2000, PERM_RW),
        ]);
        assert_eq!(
            coalesced,
            vec![(0x400000, 0x2000, PERM_RWX), (0x500000, 0x2000, PERM_RW)]
        );
    }

    #[test]
    fn test_x86_policy_adjudicate_three_way_and_traces() {
        let mut s_ok = X86State::new(0x400004, 0x500000);
        s_ok.set_gpr(reg::RAX, 42);
        s_ok.rflags = RFLAGS_DEFAULT | RFLAGS_ZF | RFLAGS_DF;
        let mut s_uc_quirk = s_ok.clone();
        s_uc_quirk.mxcsr = MXCSR_DEFAULT | 0x1;

        let lean = X86Outcome::Ok(X86StepOutput::concrete(s_ok.clone()));
        let sail = X86Outcome::Ok(X86StepOutput::concrete(s_ok));
        let uc = X86Outcome::Ok(X86StepOutput::concrete(s_uc_quirk));

        let policy = X86Policy::default();
        assert!(matches!(
            policy.adjudicate_three_way(&lean, &sail, Some(&uc)),
            X86ThreeWayVerdict::UnicornQuirkAdjudicatedBySail { .. }
        ));
        assert_eq!(
            policy.adjudicate_three_way(&lean, &sail, Some(&sail)),
            X86ThreeWayVerdict::Match
        );

        // DF is compared under default X86Policy.
        let mut s_df = X86State::new(0x400004, 0x500000);
        s_df.set_gpr(reg::RAX, 42);
        s_df.rflags = RFLAGS_DEFAULT | RFLAGS_ZF;
        let lean_no_df = X86Outcome::Ok(X86StepOutput::concrete(s_df));
        assert!(matches!(
            policy.adjudicate_three_way(&lean_no_df, &sail, None),
            X86ThreeWayVerdict::Mismatch {
                oracle_name: "SailX86",
                ..
            }
        ));

        // Effect trace diffing.
        let t1 = X86StepEffectTrace {
            rip: 0x400000,
            next_rip: 0x400004,
            mem_reads: vec![MemAccess { addr: 0x500000, bytes: 8 }],
            mem_writes: vec![MemAccess { addr: 0x500008, bytes: 4 }],
        };
        let t2 = t1.clone();
        assert!(diff_x86_step_effects(&t1, &t2, TraceOracleKind::Sail).is_empty());
    }
}
