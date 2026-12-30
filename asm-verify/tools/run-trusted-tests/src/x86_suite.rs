// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Comprehensive 3-way x86-64 differential test suite (`LeanX86Oracle` vs `NativeX86Oracle`
//! [real x86-64 silicon] vs `UnicornX86Oracle`) and static ELF differential runner (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (validates `X86/Trusted/ISA/*` and `X86/Trusted/Process/*`
//!   against physical x86-64 silicon via `ptrace`, Unicorn Engine, and LLVM's `llvm-mc`).
//! - **Purpose:**
//!   - Batch-assembles Intel-syntax x86-64 test snippets via `llvm-mc -filetype=obj`.
//!   - Runs structured single- and multi-instruction suites covering dual-fill partial-register
//!     semantics, GP ALU/mul/div/shift/bit/ext/lea/cmovcc/setcc/stack/branch/lock/rep/fs:/nop,
//!     SSE/SSE2 packed integer, and scalar IEEE-754 floating-point edge cases.
//!   - Runs a real static x86-64 `ET_EXEC` ELF through `x86_diff_eval --run-elf` vs native Linux
//!     execution and compares exit code, stdout, and stderr.

#[path = "x86_sail_corpus.rs"]
pub mod x86_sail_corpus;
#[path = "x86_wave1_suite.rs"]
pub mod x86_wave1_suite;
#[path = "x86_wave2a_suite.rs"]
pub mod x86_wave2a_suite;
#[path = "x86_wave2b_suite.rs"]
pub mod x86_wave2b_suite;
#[path = "x86_wave3a_suite.rs"]
pub mod x86_wave3a_suite;
#[path = "x86_wave3b_suite.rs"]
pub mod x86_wave3b_suite;

use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use anyhow::{Context, Result, anyhow, bail};
use isa_oracle::FieldMismatch;
use isa_oracle::x86::{
    MXCSR_DEFAULT, MXCSR_STATUS_MASK, PERM_RW, PERM_RX, RFLAGS_AF, RFLAGS_CF, RFLAGS_DEFAULT,
    RFLAGS_DF, RFLAGS_OF, RFLAGS_PF, RFLAGS_SF, RFLAGS_STATUS_MASK, RFLAGS_ZF, X86_NO_EXIT_RIP,
    X86FaultKind, X86Oracle, X86Outcome, X86State, X86TestInput, diff_x86, reg,
};
use object::{Object, ObjectSection};
use unicorn_x86::UnicornX86Oracle;
use x86_native_oracle::NativeX86Oracle;

use crate::x86_compare::{
    X86Adjudication, X86CampaignReport, X86CaseMismatch, X86OracleBundle, adjudicate_x86_case,
    format_hex,
};
use crate::x86_lean::{LeanX86Oracle, ensure_x86_diff_eval_bin};

/// Default code page base virtual address (`RX`, 4 KiB).
pub const X86_CODE_BASE: u64 = 0x0000_0000_0040_0000;
/// Default data/stack/TLS virtual memory region base (`RW`, 16 KiB: `0x500000..0x504000`).
pub const X86_DATA_BASE: u64 = 0x0000_0000_0050_0000;
/// Default data/stack/TLS virtual memory region length (16 KiB).
pub const X86_DATA_LEN: u64 = 0x4000;
/// Default TLS (`FS_BASE`) page offset inside `X86_DATA_BASE`.
pub const X86_FS_BASE: u64 = X86_DATA_BASE + 0x2000;
/// Default stack pointer (`RSP`) inside `X86_DATA_BASE`.
pub const X86_STACK_TOP: u64 = X86_DATA_BASE + 0x3800;

/// Boundary integer values covering signed/unsigned limits at 8/16/32/64 bits.
pub const BOUNDARY_U64S: &[u64] = &[
    0,
    1,
    u64::MAX,
    0x7f,
    0x80,
    0x7fff,
    0x8000,
    0x7fff_ffff,
    0x8000_0000,
    0x7fff_ffff_ffff_ffff,
    0x8000_0000_0000_0000,
    0xdead_beef_cafe_babe,
];

/// Batch x86-64 assembler backed by `llvm-mc -triple=x86_64-unknown-linux-gnu -filetype=obj`.
pub struct X86Assembler {
    llvm_mc: PathBuf,
}

impl X86Assembler {
    /// Discover `llvm-mc` (preferring `~/.local/opt/llvm-22.1.8/bin/llvm-mc`, then `PATH`).
    pub fn discover() -> Result<Self> {
        if let Ok(home) = std::env::var("HOME") {
            let preferred = PathBuf::from(home)
                .join(".local")
                .join("opt")
                .join("llvm-22.1.8")
                .join("bin")
                .join("llvm-mc");
            if preferred.is_file() {
                return Ok(Self { llvm_mc: preferred });
            }
        }
        if let Ok(p) = which::which("llvm-mc") {
            return Ok(Self { llvm_mc: p });
        }
        for fallback in ["/usr/bin/llvm-mc", "/usr/local/bin/llvm-mc"] {
            let p = PathBuf::from(fallback);
            if p.is_file() {
                return Ok(Self { llvm_mc: p });
            }
        }
        bail!("unable to find `llvm-mc` in ~/.local/opt/llvm-22.1.8/bin or PATH")
    }

    /// Assemble a batch of Intel-syntax x86-64 assembly snippets in a single `llvm-mc` invocation.
    pub fn assemble_batch(&self, snippets: &[String]) -> Result<Vec<Vec<u8>>> {
        if snippets.is_empty() {
            return Ok(Vec::new());
        }
        let mut src = String::with_capacity(snippets.len() * 64 + 64);
        src.push_str(".intel_syntax noprefix\n");
        for (i, asm) in snippets.iter().enumerate() {
            src.push_str(&format!(".section .text.tc_{i}, \"ax\", @progbits\n"));
            src.push_str(asm);
            if !asm.ends_with('\n') {
                src.push('\n');
            }
        }

        let tmp = tempfile::tempdir().context("create tempdir for llvm-mc")?;
        let obj_path = tmp.path().join("batch.o");
        let mut child = Command::new(&self.llvm_mc)
            .args([
                "-triple=x86_64-unknown-linux-gnu",
                "-filetype=obj",
                "-o",
            ])
            .arg(&obj_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .with_context(|| format!("spawn `{}`", self.llvm_mc.display()))?;

        if let Some(mut stdin) = child.stdin.take() {
            stdin
                .write_all(src.as_bytes())
                .context("write asm to llvm-mc stdin")?;
        }
        let output = child.wait_with_output().context("wait for llvm-mc")?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            bail!("llvm-mc failed ({}):\n{stderr}", output.status);
        }

        let obj_bytes = fs::read(&obj_path).context("read llvm-mc object file")?;
        let elf = object::File::parse(&*obj_bytes).context("parse llvm-mc ELF object")?;
        let mut results = Vec::with_capacity(snippets.len());
        for i in 0..snippets.len() {
            let sec_name = format!(".text.tc_{i}");
            let data = elf
                .section_by_name(&sec_name)
                .ok_or_else(|| anyhow!("missing section `{sec_name}` in llvm-mc object"))?
                .data()
                .context("read section bytes")?;
            results.push(data.to_vec());
        }
        Ok(results)
    }
}

/// Code specification for an [`X86TestCase`]: either Intel-syntax assembly or raw machine bytes.
#[derive(Debug, Clone)]
pub enum X86Code {
    Asm(String),
    Bytes(Vec<u8>),
}

/// A single structured x86-64 differential test case.
#[derive(Debug, Clone)]
pub struct X86TestCase {
    pub name: String,
    pub family: &'static str,
    pub code: X86Code,
    pub initial: X86State,
    pub mem: Vec<(u64, Vec<u8>)>,
    pub watch: Vec<(u64, usize)>,
    pub max_steps: usize,
    /// When `true`, set `exit_rip = X86_CODE_BASE + code.len()` (for multi-instruction or full REP).
    pub exit_at_end: bool,
    /// When `true`, accept Linux `SIGSEGV` (`Unmapped`) from `NativeX86Oracle` matching Lean's
    /// `#GP` (`Other`), which occurs for unaligned 16-byte SSE accesses (`movaps`/`movdqa`).
    pub allow_gp_as_sigsegv: bool,
    pub extra_undef_flags: u64,
    pub extra_undef_gpr: u16,
    /// Optional `CpuProfile` override forwarded to `LeanX86Oracle`.
    pub cpu_profile: Option<String>,
}

impl X86TestCase {
    pub fn asm(family: &'static str, name: impl Into<String>, asm: impl Into<String>, initial: X86State) -> Self {
        Self {
            name: name.into(),
            family,
            code: X86Code::Asm(asm.into()),
            initial,
            mem: Vec::new(),
            watch: vec![
                (X86_DATA_BASE, 0x100),
                (X86_FS_BASE, 0x40),
                (X86_STACK_TOP - 0x40, 0x80),
            ],
            max_steps: 1,
            exit_at_end: false,
            allow_gp_as_sigsegv: false,
            extra_undef_flags: 0,
            extra_undef_gpr: 0,
            cpu_profile: None,
        }
    }

    pub fn bytes(family: &'static str, name: impl Into<String>, bytes: Vec<u8>, initial: X86State) -> Self {
        Self {
            name: name.into(),
            family,
            code: X86Code::Bytes(bytes),
            initial,
            mem: Vec::new(),
            watch: vec![
                (X86_DATA_BASE, 0x100),
                (X86_FS_BASE, 0x40),
                (X86_STACK_TOP - 0x40, 0x80),
            ],
            max_steps: 1,
            exit_at_end: false,
            allow_gp_as_sigsegv: false,
            extra_undef_flags: 0,
            extra_undef_gpr: 0,
            cpu_profile: None,
        }
    }

    pub fn with_mem(mut self, addr: u64, data: Vec<u8>) -> Self {
        self.mem.push((addr, data));
        self
    }

    pub fn with_steps(mut self, max_steps: usize, exit_at_end: bool) -> Self {
        self.max_steps = max_steps;
        self.exit_at_end = exit_at_end;
        self
    }

    pub fn with_gp_sigsegv(mut self) -> Self {
        self.allow_gp_as_sigsegv = true;
        self
    }

    pub fn with_cpu_profile(mut self, profile: impl Into<String>) -> Self {
        self.cpu_profile = Some(profile.into());
        self
    }
}

/// Recorded mismatch between `LeanX86Oracle` and `NativeX86Oracle` (real silicon).
#[derive(Debug, Clone)]
pub struct X86Mismatch {
    pub case_name: String,
    pub family: String,
    pub asm: String,
    pub bytes: Vec<u8>,
    pub lean_outcome: String,
    pub native_outcome: String,
    pub unicorn_outcome: String,
    pub diffs: Vec<FieldMismatch>,
}

/// Summary report of a 3-way x86-64 differential run.
#[derive(Debug, Default)]
pub struct X86DiffReport {
    pub total_cases: usize,
    pub passed: usize,
    pub mismatches: Vec<X86Mismatch>,
    pub unicorn_quirks: usize,
    pub unicorn_quirk_examples: Vec<String>,
    pub family_counts: BTreeMap<String, usize>,
}

/// Compare `NativeX86Oracle` (expected, real silicon) against `LeanX86Oracle` (actual).
pub fn compare_native_vs_lean(
    native: &X86Outcome,
    lean: &X86Outcome,
    allow_gp_as_sigsegv: bool,
    extra_undef_flags: u64,
    extra_undef_gpr: u16,
) -> Vec<FieldMismatch> {
    if allow_gp_as_sigsegv
        && matches!(native, X86Outcome::Fault(X86FaultKind::Unmapped))
        && matches!(lean, X86Outcome::Fault(X86FaultKind::Other))
    {
        return Vec::new();
    }
    let mut diffs = diff_x86(native, lean, extra_undef_flags, extra_undef_gpr);
    // Also verify Direction Flag (DF) since `diff_x86_state` masks only arithmetic status flags.
    if let (X86Outcome::Ok(na), X86Outcome::Ok(la)) = (native, lean) {
        let ndf = (na.state.rflags & RFLAGS_DF) != 0;
        let ldf = (la.state.rflags & RFLAGS_DF) != 0;
        if ndf != ldf {
            diffs.push(FieldMismatch {
                field: "RFLAGS.DF".to_string(),
                lhs: format!("{ndf}"),
                rhs: format!("{ldf}"),
            });
        }
    }
    diffs
}

/// Compare `NativeX86Oracle` (real silicon) against `UnicornX86Oracle`, ignoring known QEMU TCG
/// sticky `MXCSR[5:0]` differences when checking whether Unicorn agrees modulo TCG quirks.
pub fn unicorn_differs_from_native(
    native: &X86Outcome,
    unicorn: &X86Outcome,
    lean: &X86Outcome,
    allow_gp_as_sigsegv: bool,
    extra_undef_flags: u64,
    extra_undef_gpr: u16,
) -> Option<String> {
    if allow_gp_as_sigsegv
        && matches!(native, X86Outcome::Fault(X86FaultKind::Unmapped))
        && matches!(unicorn, X86Outcome::Fault(X86FaultKind::Other))
    {
        return None;
    }
    // Propagate Lean's architectural undefined masks so Unicorn isn't flagged on undef flags/GPRs.
    let (lean_uf, lean_ug, lean_ug_hi32) = match lean {
        X86Outcome::Ok(o) => (
            o.undef_flags_mask,
            o.undef_gpr_mask,
            o.undef_gpr_hi32_mask,
        ),
        _ => (0, 0, 0),
    };
    let policy = isa_oracle::x86::X86Policy {
        compare_df: false,
        extra_undef_flags: extra_undef_flags | lean_uf,
        extra_undef_gpr: extra_undef_gpr | lean_ug,
        extra_undef_gpr_hi32: lean_ug_hi32,
        ..isa_oracle::x86::X86Policy::default()
    };
    let diffs = isa_oracle::x86::diff_x86_with_policy(native, unicorn, &policy);
    if diffs.is_empty() {
        return None;
    }
    // Check if the only difference is TCG MXCSR[5:0] status bits.
    if diffs.len() == 1 && diffs[0].field == "MXCSR" {
        if let (X86Outcome::Ok(na), X86Outcome::Ok(ua)) = (native, unicorn) {
            if (na.state.mxcsr & !MXCSR_STATUS_MASK) == (ua.state.mxcsr & !MXCSR_STATUS_MASK) {
                return Some(format!(
                    "Unicorn TCG MXCSR[5:0] quirk: native=0x{:04x} unicorn=0x{:04x}",
                    na.state.mxcsr, ua.state.mxcsr
                ));
            }
        }
    }
    let summary: Vec<String> = diffs
        .iter()
        .take(3)
        .map(|d| format!("{} (native={} vs unicorn={})", d.field, d.lhs, d.rhs))
        .collect();
    Some(summary.join(", "))
}

/// Helper to create a baseline `X86State` with a background fill (`0x00` or `0xFF`) for dual-fill testing.
pub fn filled_state(fill_ones: bool) -> X86State {
    let gpr_fill = if fill_ones { u64::MAX } else { 0u64 };
    let xmm_fill = if fill_ones { u128::MAX } else { 0u128 };
    let mut st = X86State {
        gpr: [gpr_fill; 16],
        rip: X86_CODE_BASE,
        rflags: if fill_ones {
            RFLAGS_DEFAULT | RFLAGS_STATUS_MASK
        } else {
            RFLAGS_DEFAULT
        },
        fs_base: X86_FS_BASE,
        xmm: [xmm_fill; 16],
        ymm_hi: [0; 16],
        mxcsr: MXCSR_DEFAULT,
        mem: BTreeMap::new(),
    };
    st.gpr[reg::RSP] = X86_STACK_TOP;
    st
}

/// Helper to create a clean zero-filled `X86State` at `X86_CODE_BASE` / `X86_STACK_TOP`.
pub fn clean_state() -> X86State {
    filled_state(false)
}

/// Convert an [`X86TestCase`] + assembled machine bytes into an [`X86TestInput`].
pub fn build_test_input(case: &X86TestCase, bytes: Vec<u8>) -> X86TestInput {
    let exit_rip = if case.exit_at_end {
        X86_CODE_BASE + bytes.len() as u64
    } else {
        X86_NO_EXIT_RIP
    };
    X86TestInput {
        code: vec![(X86_CODE_BASE, bytes)],
        mem: case.mem.clone(),
        mapped: vec![
            (X86_CODE_BASE, 0x1000, PERM_RX),
            (X86_DATA_BASE, X86_DATA_LEN, PERM_RW),
        ],
        watch: case.watch.clone(),
        initial: case.initial.clone(),
        exit_rip,
        max_steps: case.max_steps,
        cpu_profile: case.cpu_profile.clone(),
    }
}

/// Assemble and run a list of [`X86TestCase`]s across all 3 oracles (`LeanX86`, `NativeX86`, `UnicornX86`).
pub fn run_x86_cases(
    cases: &[X86TestCase],
    asm: &X86Assembler,
    lean: &mut LeanX86Oracle,
    native: &mut NativeX86Oracle,
    unicorn: &mut UnicornX86Oracle,
    filter: Option<&str>,
) -> Result<X86DiffReport> {
    let filtered: Vec<&X86TestCase> = cases
        .iter()
        .filter(|c| match filter {
            Some(f) => c.name.contains(f) || c.family.contains(f),
            None => true,
        })
        .collect();

    // Batch-assemble all `X86Code::Asm` cases in one `llvm-mc` call.
    let mut asm_indices = Vec::new();
    let mut asm_snippets = Vec::new();
    for (idx, c) in filtered.iter().enumerate() {
        if let X86Code::Asm(s) = &c.code {
            asm_indices.push(idx);
            asm_snippets.push(s.clone());
        }
    }
    let assembled = asm.assemble_batch(&asm_snippets)?;
    let mut code_bytes: Vec<Vec<u8>> = vec![Vec::new(); filtered.len()];
    for (idx, c) in filtered.iter().enumerate() {
        if let X86Code::Bytes(b) = &c.code {
            code_bytes[idx] = b.clone();
        }
    }
    for (slot, bytes) in asm_indices.into_iter().zip(assembled.into_iter()) {
        code_bytes[slot] = bytes;
    }

    let inputs: Vec<X86TestInput> = filtered
        .iter()
        .zip(code_bytes.iter())
        .map(|(c, b)| build_test_input(c, b.clone()))
        .collect();

    let lean_outs = lean.run_batch(&inputs);
    let native_outs = native.run_batch(&inputs);
    let unicorn_outs = unicorn.run_batch(&inputs);

    let mut report = X86DiffReport::default();
    for (i, c) in filtered.iter().enumerate() {
        report.total_cases += 1;
        *report
            .family_counts
            .entry(c.family.to_string())
            .or_insert(0) += 1;

        let l = &lean_outs[i];
        let n = &native_outs[i];
        let u = &unicorn_outs[i];

        let diffs = compare_native_vs_lean(
            n,
            l,
            c.allow_gp_as_sigsegv,
            c.extra_undef_flags,
            c.extra_undef_gpr,
        );
        if diffs.is_empty() {
            report.passed += 1;
            if let Some(quirk) = unicorn_differs_from_native(
                n,
                u,
                l,
                c.allow_gp_as_sigsegv,
                c.extra_undef_flags,
                c.extra_undef_gpr,
            ) {
                report.unicorn_quirks += 1;
                if report.unicorn_quirk_examples.len() < 12 {
                    report
                        .unicorn_quirk_examples
                        .push(format!("{}: {quirk}", c.name));
                }
            }
        } else {
            let asm_str = match &c.code {
                X86Code::Asm(s) => s.clone(),
                X86Code::Bytes(b) => format!("bytes({b:02x?})"),
            };
            report.mismatches.push(X86Mismatch {
                case_name: c.name.clone(),
                family: c.family.to_string(),
                asm: asm_str,
                bytes: code_bytes[i].clone(),
                lean_outcome: l.summary(),
                native_outcome: n.summary(),
                unicorn_outcome: u.summary(),
                diffs,
            });
        }
    }

    Ok(report)
}

/// Assemble and run a list of [`X86TestCase`]s across any uniform [`X86OracleBundle`]
/// (`LeanX86` vs `SailX86` + `UnicornX86` + optional `NativeX86`).
pub fn run_x86_cases_with_bundle(
    cases: &[X86TestCase],
    asm: &X86Assembler,
    bundle: &mut X86OracleBundle,
    filter: Option<&str>,
) -> Result<X86CampaignReport> {
    let start = std::time::Instant::now();
    let filtered: Vec<&X86TestCase> = cases
        .iter()
        .filter(|c| match filter {
            Some(f) => c.name.contains(f) || c.family.contains(f),
            None => true,
        })
        .collect();

    let mut asm_indices = Vec::new();
    let mut asm_snippets = Vec::new();
    for (idx, c) in filtered.iter().enumerate() {
        if let X86Code::Asm(s) = &c.code {
            asm_indices.push(idx);
            asm_snippets.push(s.clone());
        }
    }
    let assembled = asm.assemble_batch(&asm_snippets)?;
    let mut code_bytes: Vec<Vec<u8>> = vec![Vec::new(); filtered.len()];
    for (idx, c) in filtered.iter().enumerate() {
        if let X86Code::Bytes(b) = &c.code {
            code_bytes[idx] = b.clone();
        }
    }
    for (slot, bytes) in asm_indices.into_iter().zip(assembled.into_iter()) {
        code_bytes[slot] = bytes;
    }

    let inputs: Vec<X86TestInput> = filtered
        .iter()
        .zip(code_bytes.iter())
        .map(|(c, b)| build_test_input(c, b.clone()))
        .collect();

    let lean_outs = bundle.lean.run_batch(&inputs);
    let sail_outs = bundle.sail.as_mut().map(|s| s.run_batch(&inputs));
    let unicorn_outs = bundle.unicorn.as_mut().map(|u| u.run_batch(&inputs));
    let native_outs = bundle.native.as_mut().map(|n| n.run_batch(&inputs));

    let mut report = X86CampaignReport {
        oracle_mode: format!("{:?}", bundle.selection),
        ..Default::default()
    };

    for (i, c) in filtered.iter().enumerate() {
        report.counts.total_cases += 1;
        *report.family_counts.entry(c.family.to_string()).or_insert(0) += 1;
        let l = &lean_outs[i];
        let s = sail_outs.as_ref().map(|v| &v[i]);
        let u = unicorn_outs.as_ref().map(|v| &v[i]);
        let n = native_outs.as_ref().map(|v| &v[i]);
        let policy = isa_oracle::x86::X86Policy {
            allow_gp_as_unmapped: c.allow_gp_as_sigsegv,
            extra_undef_flags: c.extra_undef_flags,
            extra_undef_gpr: c.extra_undef_gpr,
            ..Default::default()
        };
        let single_step_no_exit = c.max_steps == 1 && !c.exit_at_end;
        match adjudicate_x86_case(
            &code_bytes[i],
            single_step_no_exit,
            l,
            s,
            u,
            n,
            &policy,
        ) {
            X86Adjudication::Unmodeled => {
                report.counts.unmodeled_decode += 1;
            }
            X86Adjudication::Match {
                is_fault,
                unicorn_quirk,
                sail_quirk,
            } => {
                if is_fault {
                    report.counts.fault_compared += 1;
                } else {
                    report.counts.executed_compared += 1;
                }
                if let Some(q) = unicorn_quirk {
                    report.counts.unicorn_quirks_adjudicated += 1;
                    if report.unicorn_quirk_samples.len() < 12 {
                        report
                            .unicorn_quirk_samples
                            .push(format!("{}: {q}", c.name));
                    }
                }
                if let Some(q) = sail_quirk {
                    report.counts.sail_quirks_adjudicated += 1;
                    if report.sail_quirk_samples.len() < 12 {
                        report.sail_quirk_samples.push(format!("{}: {q}", c.name));
                    }
                }
            }
            X86Adjudication::Mismatch { oracle_name, diffs } => {
                report.mismatches.push(X86CaseMismatch {
                    family: c.family.to_string(),
                    case_name: c.name.clone(),
                    bytes_hex: format_hex(&code_bytes[i]),
                    step_index: None,
                    lean_outcome: l.summary(),
                    sail_outcome: s.map(|o| o.summary()),
                    unicorn_outcome: u.map(|o| o.summary()),
                    native_outcome: n.map(|o| o.summary()),
                    oracle_name: oracle_name.to_string(),
                    diffs: diffs
                        .iter()
                        .map(|d| d.format_with_names("Lean", oracle_name))
                        .collect(),
                });
            }
        }
    }
    report.elapsed_secs = start.elapsed().as_secs_f64();
    Ok(report)
}

/// Build the full structured x86-64 differential test suite across all ISA families.
pub fn build_x86_suite() -> Vec<X86TestCase> {
    let mut cases = Vec::with_capacity(2048);
    add_dual_fill_cases(&mut cases);
    add_gp_alu_cases(&mut cases);
    add_gp_mul_div_cases(&mut cases);
    add_gp_shift_rotate_cases(&mut cases);
    add_gp_bit_ext_cases(&mut cases);
    add_gp_lea_cmov_setcc_cases(&mut cases);
    add_gp_stack_ctrl_cases(&mut cases);
    add_gp_lock_rep_fs_nop_cases(&mut cases);
    add_sse_int_cases(&mut cases);
    add_sse_fp_cases(&mut cases);
    add_extra_corner_cases(&mut cases);
    x86_wave1_suite::add_wave1_cases(&mut cases);
    x86_wave2a_suite::add_wave2a_cases(&mut cases);
    x86_wave2b_suite::add_wave2b_cases(&mut cases);
    x86_wave3a_suite::add_wave3a_cases(&mut cases);
    cases
}

fn add_dual_fill_cases(cases: &mut Vec<X86TestCase>) {
    // Dual-fill testing (0x00..00 and 0xFF..FF background fills) for partial-register & merge semantics.
    let single_insns: &[(&str, &str)] = &[
        // 32-bit zero-extension
        ("mov_e32", "mov eax, ebx"),
        ("add_e32", "add eax, ebx"),
        ("sub_e32", "sub eax, ebx"),
        ("xor_e32_self", "xor eax, eax"),
        ("lea_e32", "lea eax, [rbx + rcx*4 + 0x10]"),
        ("bswap_e32", "bswap eax"),
        ("movzx_e32_b", "movzx eax, bl"),
        ("movzx_e32_w", "movzx eax, bx"),
        ("movsx_e32_b", "movsx eax, bl"),
        ("movsx_e32_w", "movsx eax, bx"),
        ("popcnt_e32", "popcnt eax, ebx"),
        ("tzcnt_e32", "tzcnt eax, ebx"),
        ("lzcnt_e32", "lzcnt eax, ebx"),
        ("imul_e32", "imul eax, ebx"),
        ("shl_e32", "shl eax, 3"),
        ("neg_e32", "neg eax"),
        ("not_e32", "not eax"),
        ("inc_e32", "inc eax"),
        ("dec_e32", "dec eax"),
        // 16-bit & 8-bit merge (must preserve upper bits)
        ("mov_w16", "mov ax, bx"),
        ("add_w16", "add ax, bx"),
        ("sub_w16", "sub ax, bx"),
        ("xor_w16_self", "xor ax, ax"),
        ("inc_w16", "inc ax"),
        ("mov_al_bl", "mov al, bl"),
        ("add_al_bl", "add al, bl"),
        ("mov_ah_bh", "mov ah, bh"),
        ("add_ah_bh", "add ah, bh"),
        ("sub_ch_dh", "sub ch, dh"),
        ("xor_ah_bh", "xor ah, bh"),
        ("inc_ah", "inc ah"),
        ("neg_bh", "neg bh"),
        ("mov_sil_dil", "mov sil, dil"),
        ("mov_r8b_r9b", "mov r8b, r9b"),
        ("add_r10b_r11b", "add r10b, r11b"),
        ("cbw", "cbw"),
        ("cwde", "cwde"),
        ("cwd", "cwd"),
        ("cdq", "cdq"),
        // 32-bit vs 16-bit cmovcc (32-bit MUST zero-extend even when condition is FALSE!)
        ("cmove_32_t", "cmove eax, ebx"),
        ("cmovne_32_f", "cmovne eax, ebx"),
        ("cmove_16_t", "cmove ax, bx"),
        ("cmovne_16_f", "cmovne ax, bx"),
        ("cmove_64_f", "cmove rax, rbx"),
        // setcc into al, ah, r8b
        ("sete_al", "sete al"),
        ("setne_ah", "setne ah"),
        ("sete_r8b", "sete r8b"),
        // SSE partial XMM merge vs zero-ext
        ("movss_rr", "movss xmm0, xmm1"),
        ("movsd_rr", "movsd xmm0, xmm1"),
        ("movss_load", "movss xmm0, dword ptr [rsi]"),
        ("movsd_load", "movsd xmm0, qword ptr [rsi]"),
        ("movd_from_gpr", "movd xmm0, ebx"),
        ("movq_from_gpr", "movq xmm0, rbx"),
        ("movd_to_gpr", "movd eax, xmm1"),
        ("movq_to_gpr", "movq rax, xmm1"),
        ("movq_xmm_rr", "movq xmm0, xmm1"),
        ("movq_xmm_load", "movq xmm0, qword ptr [rsi]"),
        ("pmovmskb_e32", "pmovmskb eax, xmm1"),
        ("pextrw_e32", "pextrw eax, xmm1, 3"),
        ("pinsrw_r32", "pinsrw xmm0, ebx, 2"),
        ("cvtsi2ss_32", "cvtsi2ss xmm0, ebx"),
        ("cvtsi2sd_64", "cvtsi2sd xmm0, rbx"),
        ("cvtss2sd_rr", "cvtss2sd xmm0, xmm1"),
        ("cvtsd2ss_rr", "cvtsd2ss xmm0, xmm1"),
        ("addss_rr", "addss xmm0, xmm1"),
        ("addsd_rr", "addsd xmm0, xmm1"),
    ];

    for &fill_ones in &[false, true] {
        let tag = if fill_ones { "ff" } else { "00" };
        for &(short, asm) in single_insns {
            let mut st = filled_state(fill_ones);
            // Put distinct non-trivial data in operands so partial-register bugs are unmistakable.
            st.set_gpr(reg::RAX, if fill_ones { 0xfeed_face_cafe_1234 } else { 0x1122_3344_5566_7788 });
            st.set_gpr(reg::RBX, if fill_ones { 0x0123_4567_89ab_cdef } else { 0xfedc_ba98_7654_3210 });
            st.set_gpr(reg::RCX, if fill_ones { 0x0000_0000_0000_a5a5 } else { 0x5a5a_5a5a_5a5a_5a5a });
            st.set_gpr(reg::RDX, if fill_ones { 0x1357_9bdf_2468_ace0 } else { 0x0eca_8642_fdb9_7531 });
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x20);
            st.set_gpr(reg::RDI, X86_DATA_BASE + 0x40);
            st.xmm[0] = if fill_ones {
                0xffff_ffff_ffff_ffff_ffff_ffff_3f80_0000
            } else {
                0x1122_3344_5566_7788_3ff0_0000_0000_0000
            };
            st.xmm[1] = 0xaabb_ccdd_eeff_0011_4000_0000_4000_0000;
            // Set ZF=1 for fill_ones=true, ZF=0 for fill_ones=false so cmove/cmovne hit both branches.
            if fill_ones {
                st.rflags = RFLAGS_DEFAULT | RFLAGS_ZF | RFLAGS_CF | RFLAGS_SF;
            } else {
                st.rflags = RFLAGS_DEFAULT;
            }
            let case = X86TestCase::asm(
                "dual_fill",
                format!("dual_fill_{tag}_{short}"),
                asm,
                st,
            )
            .with_mem(
                X86_DATA_BASE + 0x20,
                0x4008_0000_3f80_0000u64.to_le_bytes().to_vec(),
            );
            cases.push(case);
        }
    }
}

fn add_gp_alu_cases(cases: &mut Vec<X86TestCase>) {
    let ops = ["add", "adc", "sub", "sbb", "cmp", "and", "or", "xor", "test"];
    let widths: &[(&str, &str, &str)] = &[
        ("8", "al", "bl"),
        ("8h", "ah", "bh"),
        ("8rex", "r8b", "r9b"),
        ("16", "ax", "bx"),
        ("32", "eax", "ebx"),
        ("64", "rax", "rbx"),
    ];

    // Representative boundary pairs covering overflow, carry, sign, zero, parity, AF.
    let pairs: &[(u64, u64)] = &[
        (0, 0),
        (0, 1),
        (1, 0),
        (1, 1),
        (u64::MAX, 1),
        (0, u64::MAX),
        (0x7f, 1),
        (0x80, 1),
        (0x7fff, 1),
        (0x8000, 1),
        (0x7fff_ffff, 1),
        (0x8000_0000, 1),
        (0x7fff_ffff_ffff_ffff, 1),
        (0x8000_0000_0000_0000, 1),
        (0xdead_beef_cafe_babe, 0x1234_5678_9abc_def0),
        (0x0f0f_0f0f_0f0f_0f0f, 0x0101_0101_0101_0101),
    ];

    for &op in &ops {
        for &(wtag, dst, src) in widths {
            for (pi, &(a, b)) in pairs.iter().enumerate() {
                // Only double-test CF=1 on adc/sbb to keep count sharp and fast.
                let cf_vals: &[bool] = if op == "adc" || op == "sbb" {
                    &[false, true]
                } else {
                    &[false]
                };
                for &cf in cf_vals {
                    let mut st = clean_state();
                    st.set_gpr(reg::RAX, a);
                    st.set_gpr(reg::RBX, b);
                    st.set_gpr(reg::R8, a);
                    st.set_gpr(reg::R9, b);
                    if cf {
                        st.rflags |= RFLAGS_CF;
                    }
                    cases.push(X86TestCase::asm(
                        "gp_alu",
                        format!("alu_{op}_{wtag}_p{pi}_cf{}", cf as u8),
                        format!("{op} {dst}, {src}"),
                        st,
                    ));
                }
            }
        }
    }

    // Memory & immediate ALU encodings across widths.
    let mem_imm_forms: &[(&str, &str)] = &[
        ("add_m64_r64", "add qword ptr [rsi], rbx"),
        ("add_r64_m64", "add rax, qword ptr [rsi]"),
        ("sub_m32_imm8", "sub dword ptr [rsi], -5"),
        ("adc_m16_r16", "adc word ptr [rsi], bx"),
        ("sbb_m8_imm8", "sbb byte ptr [rsi], 0x80"),
        ("and_r64_imm32", "and rax, 0x7fff00ff"),
        ("or_r32_imm8", "or eax, -1"),
        ("xor_m64_imm32", "xor qword ptr [rsi], -0x12345"),
        ("cmp_m8_imm8", "cmp byte ptr [rsi], 0x7f"),
        ("cmp_r64_imm32", "cmp rax, -1"),
        ("test_m32_imm32", "test dword ptr [rsi], 0x80000001"),
        ("test_al_imm8", "test al, 0xaa"),
        ("add_al_imm8", "add al, 0x85"),
        ("sub_eax_imm32", "sub eax, 0x80000001"),
        ("xor_rax_imm32", "xor rax, 0x12345678"),
    ];
    for &(tag, asm) in mem_imm_forms {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x8000_0000_7fff_007f);
        st.set_gpr(reg::RBX, 0x0000_0001_0000_0001);
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        st.rflags |= RFLAGS_CF;
        cases.push(
            X86TestCase::asm("gp_alu", format!("alu_form_{tag}"), asm, st)
                .with_mem(X86_DATA_BASE + 0x10, 0x7fff_ffff_8000_007fu64.to_le_bytes().to_vec()),
        );
    }

    // Unary ops: inc, dec, neg, not across 8/8h/16/32/64 & memory, with both CF=0 and CF=1!
    for &op in &["inc", "dec", "neg", "not"] {
        for &(wtag, dst) in &[
            ("8", "al"),
            ("8h", "ah"),
            ("16", "ax"),
            ("32", "eax"),
            ("64", "rax"),
            ("m8", "byte ptr [rsi]"),
            ("m32", "dword ptr [rsi]"),
            ("m64", "qword ptr [rsi]"),
        ] {
            for (vi, &v) in [0u64, 1, u64::MAX, 0x7f, 0x80, 0x7fff, 0x8000, 0x8000_0000, 0x8000_0000_0000_0000]
                .iter()
                .enumerate()
            {
                for &cf in &[false, true] {
                    let mut st = clean_state();
                    st.set_gpr(reg::RAX, v);
                    st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
                    if cf {
                        st.rflags |= RFLAGS_CF;
                    }
                    cases.push(
                        X86TestCase::asm(
                            "gp_alu",
                            format!("unary_{op}_{wtag}_v{vi}_cf{}", cf as u8),
                            format!("{op} {dst}"),
                            st,
                        )
                        .with_mem(X86_DATA_BASE + 0x10, v.to_le_bytes().to_vec()),
                    );
                }
            }
        }
    }
}

fn add_gp_mul_div_cases(cases: &mut Vec<X86TestCase>) {
    // 1-op mul / imul across 8/16/32/64-bit
    let mul_pairs: &[(u64, u64)] = &[
        (0, 0),
        (1, 1),
        (0x7f, 0x02),
        (0x80, 0x02),
        (0xff, 0xff),
        (0x7fff, 0x0002),
        (0x8000, 0xffff),
        (0x7fff_ffff, 0x0000_0002),
        (0x8000_0000, 0xffff_ffff),
        (0x7fff_ffff_ffff_ffff, 2),
        (0x8000_0000_0000_0000, u64::MAX),
        (0xdead_beef_cafe_babe, 0x0123_4567_89ab_cdef),
    ];
    for &op in &["mul", "imul"] {
        for &(wtag, src) in &[("8", "bl"), ("16", "bx"), ("32", "ebx"), ("64", "rbx")] {
            for (pi, &(a, b)) in mul_pairs.iter().enumerate() {
                let mut st = filled_state(false);
                st.set_gpr(reg::RAX, a);
                st.set_gpr(reg::RBX, b);
                st.set_gpr(reg::RDX, 0x5555_5555_5555_5555);
                cases.push(X86TestCase::asm(
                    "gp_muldiv",
                    format!("{op}1_{wtag}_p{pi}"),
                    format!("{op} {src}"),
                    st,
                ));
            }
        }
    }

    // 2-op and 3-op imul at 16/32/64-bit
    let imul_forms: &[(&str, &str)] = &[
        ("imul2_16", "imul ax, bx"),
        ("imul2_32", "imul eax, ebx"),
        ("imul2_64", "imul rax, rbx"),
        ("imul3_16_i8", "imul ax, bx, -7"),
        ("imul3_32_i8", "imul eax, ebx, 127"),
        ("imul3_64_i8", "imul rax, rbx, -128"),
        ("imul3_16_i16", "imul ax, bx, 0x1234"),
        ("imul3_32_i32", "imul eax, ebx, 0x12345678"),
        ("imul3_64_i32", "imul rax, rbx, -0x1234567"),
    ];
    for &(tag, asm) in imul_forms {
        for (pi, &(a, b)) in [(0u64, 0u64), (7, 13), (0x8000, 0xffff), (0x7fff_ffff, 3), (u64::MAX, u64::MAX)]
            .iter()
            .enumerate()
        {
            let mut st = filled_state(true);
            st.set_gpr(reg::RAX, a);
            st.set_gpr(reg::RBX, b);
            cases.push(X86TestCase::asm("gp_muldiv", format!("{tag}_p{pi}"), asm, st));
        }
    }

    // div / idiv: valid cases AND #DE fault cases (div by zero, INT_MIN / -1, quotient overflow)
    let div_cases: &[(&str, &str, u64, u64, u64)] = &[
        // (name, asm, rdx, rax, rbx)
        ("div8_basic", "div bl", 0, 0x0123, 0x10),
        ("div8_zero", "div bl", 0, 0x0123, 0),
        ("div8_ovf", "div bl", 0, 0x1000, 0x10),
        ("idiv8_pos", "idiv bl", 0, 0x007f, 3),
        ("idiv8_neg_div", "idiv bl", 0, 0xff81, 3),
        ("idiv8_neg_dvs", "idiv bl", 0, 0x007f, 0xfd),
        ("idiv8_intmin_m1", "idiv bl", 0, 0xff80, 0xff),
        ("idiv8_zero", "idiv bl", 0, 0x0010, 0),
        ("div16_basic", "div bx", 0x0001, 0x2345, 0x0100),
        ("div16_zero", "div bx", 0, 0x1234, 0),
        ("div16_ovf", "div bx", 0x0010, 0, 0x0010),
        ("idiv16_neg", "idiv bx", 0xffff, 0x8001, 0x0002),
        ("idiv16_intmin_m1", "idiv bx", 0xffff, 0x8000, 0xffff),
        ("div32_basic", "div ebx", 0x0000_0001, 0x2345_6789, 0x0001_0000),
        ("div32_zero", "div ebx", 0, 42, 0),
        ("div32_ovf", "div ebx", 0x0000_0002, 0, 2),
        ("idiv32_neg", "idiv ebx", 0xffff_ffff, 0xffff_ff9c, 7),
        ("idiv32_intmin_m1", "idiv ebx", 0xffff_ffff, 0x8000_0000, 0xffff_ffff),
        ("div64_basic", "div rbx", 0x0000_0000_0000_0001, 0x2345_6789_abcd_ef01, 0x1_0000_0000),
        ("div64_zero", "div rbx", 0, 12345, 0),
        ("div64_ovf", "div rbx", 5, 0, 5),
        ("idiv64_neg", "idiv rbx", u64::MAX, (-1000i64) as u64, 7),
        ("idiv64_both_neg", "idiv rbx", u64::MAX, (-1000i64) as u64, (-7i64) as u64),
        ("idiv64_intmin_m1", "idiv rbx", u64::MAX, 0x8000_0000_0000_0000, u64::MAX),
    ];
    for &(name, asm, rdx, rax, rbx) in div_cases {
        let mut st = clean_state();
        st.set_gpr(reg::RDX, rdx);
        st.set_gpr(reg::RAX, rax);
        st.set_gpr(reg::RBX, rbx);
        cases.push(X86TestCase::asm("gp_muldiv", name, asm, st));
    }
}

fn add_gp_shift_rotate_cases(cases: &mut Vec<X86TestCase>) {
    let ops = ["shl", "shr", "sar", "rol", "ror", "rcl", "rcr"];
    let counts: &[u8] = &[0, 1, 7, 8, 15, 16, 31, 32, 63, 64];
    let widths: &[(&str, &str)] = &[("8", "al"), ("16", "ax"), ("32", "eax"), ("64", "rax")];

    for &op in &ops {
        for &(wtag, dst) in widths {
            for &cnt in counts {
                for &cf in &[false, true] {
                    // Use imm8 for counts != 1 (and also test `op dst, 1` and `op dst, cl`).
                    let mut st = clean_state();
                    st.set_gpr(reg::RAX, 0x8000_0000_dead_be81);
                    st.set_gpr(reg::RCX, cnt as u64);
                    if cf {
                        st.rflags |= RFLAGS_CF;
                    }
                    // CL form covers all counts uniformly (including 0, 1, 64).
                    cases.push(X86TestCase::asm(
                        "gp_shift",
                        format!("{op}_{wtag}_cl{cnt}_cf{}", cf as u8),
                        format!("{op} {dst}, cl"),
                        st.clone(),
                    ));
                    // Also test imm8 & 1 forms for key counts.
                    if matches!(cnt, 0 | 1 | 7 | 31 | 63) && !cf {
                        let asm = if cnt == 1 {
                            format!("{op} {dst}, 1")
                        } else {
                            format!("{op} {dst}, {cnt}")
                        };
                        cases.push(X86TestCase::asm(
                            "gp_shift",
                            format!("{op}_{wtag}_imm{cnt}"),
                            asm,
                            st,
                        ));
                    }
                }
            }
        }
    }

    // shld / shrd at 16/32/64-bit with imm8 and CL (including 16-bit register count > 16, where
    // Lean marks dst + all 6 status flags undefined per Intel SDM Vol. 2B).
    for &op in &["shld", "shrd"] {
        for &(wtag, dst, src) in &[("16", "ax", "bx"), ("32", "eax", "ebx"), ("64", "rax", "rbx")] {
            for &cnt in &[0u8, 1, 7, 15, 16, 17, 23, 31, 32, 63] {
                if wtag != "16" && matches!(cnt, 17 | 23) {
                    continue;
                }
                let mut st = clean_state();
                st.set_gpr(reg::RAX, 0x8001_2345_6789_abcd);
                st.set_gpr(reg::RBX, 0xfedc_ba98_7654_3211);
                st.set_gpr(reg::RCX, cnt as u64);
                cases.push(X86TestCase::asm(
                    "gp_shift",
                    format!("{op}_{wtag}_cl{cnt}"),
                    format!("{op} {dst}, {src}, cl"),
                    st.clone(),
                ));
                cases.push(X86TestCase::asm(
                    "gp_shift",
                    format!("{op}_{wtag}_imm{cnt}"),
                    format!("{op} {dst}, {src}, {cnt}"),
                    st,
                ));
            }
        }
    }
}

fn add_gp_bit_ext_cases(cases: &mut Vec<X86TestCase>) {
    // bt / bts / btr / btc (reg-reg, reg-imm8, mem-reg including negative offset!, mem-imm8)
    for &op in &["bt", "bts", "btr", "btc"] {
        for &(wtag, dst, idx_reg) in &[("16", "ax", "bx"), ("32", "eax", "ebx"), ("64", "rax", "rbx")] {
            for &bit in &[0u64, 1, 15, 16, 31, 32, 63, 65] {
                let mut st = clean_state();
                st.set_gpr(reg::RAX, 0x8000_0001_0001_8001);
                st.set_gpr(reg::RBX, bit);
                cases.push(X86TestCase::asm(
                    "gp_bit",
                    format!("{op}_{wtag}_r_b{bit}"),
                    format!("{op} {dst}, {idx_reg}"),
                    st,
                ));
            }
            let mut st = clean_state();
            st.set_gpr(reg::RAX, 0x8000_0001_0001_8001);
            cases.push(X86TestCase::asm(
                "gp_bit",
                format!("{op}_{wtag}_imm7"),
                format!("{op} {dst}, 7"),
                st,
            ));
        }
        // Memory bt* with positive AND negative signed bit offsets!
        for &(otag, bit_val) in &[("pos5", 5u64), ("pos70", 70u64), ("neg3", (-3i64) as u64), ("neg65", (-65i64) as u64)] {
            let mut st = clean_state();
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x40);
            st.set_gpr(reg::RBX, bit_val);
            cases.push(
                X86TestCase::asm(
                    "gp_bit",
                    format!("{op}_m64_{otag}"),
                    format!("{op} qword ptr [rsi], rbx"),
                    st,
                )
                .with_mem(X86_DATA_BASE + 0x30, vec![0xaa; 0x30]),
            );
        }
        // Memory bt* with imm8
        let mut st = clean_state();
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x40);
        cases.push(
            X86TestCase::asm(
                "gp_bit",
                format!("{op}_m32_imm19"),
                format!("{op} dword ptr [rsi], 19"),
                st,
            )
            .with_mem(X86_DATA_BASE + 0x40, 0x0008_0001u32.to_le_bytes().to_vec()),
        );
    }

    // bsf, bsr, tzcnt, lzcnt, popcnt at 16/32/64-bit (including src=0!)
    let scan_vals: &[u64] = &[
        0,
        1,
        0x80,
        0x8000,
        0x8000_0000,
        0x8000_0000_0000_0000,
        0x0010_0020_0040_0080,
        u64::MAX,
    ];
    for &op in &["bsf", "bsr", "tzcnt", "lzcnt", "popcnt"] {
        for &(wtag, dst, src) in &[("16", "ax", "bx"), ("32", "eax", "ebx"), ("64", "rax", "rbx")] {
            for (vi, &v) in scan_vals.iter().enumerate() {
                let mut st = filled_state(true);
                st.set_gpr(reg::RAX, 0x1122_3344_5566_7788);
                st.set_gpr(reg::RBX, v);
                cases.push(X86TestCase::asm(
                    "gp_bit",
                    format!("{op}_{wtag}_v{vi}"),
                    format!("{op} {dst}, {src}"),
                    st,
                ));
            }
        }
    }

    // bswap 32/64, signExt (cbw/cwde/cdqe/cwd/cdq/cqo), movzx/movsx/movsxd, movabs
    for &(tag, asm, rax, rbx) in &[
        ("bswap32", "bswap eax", 0x1122_3344_5566_7788u64, 0u64),
        ("bswap64", "bswap rax", 0x0123_4567_89ab_cdef, 0),
        ("bswap64_r12", "bswap r12", 0, 0),
        ("cbw_pos", "cbw", 0x1122_3344_5566_ff7f, 0),
        ("cbw_neg", "cbw", 0x1122_3344_5566_0080, 0),
        ("cwde_pos", "cwde", 0x1122_3344_ffff_7fff, 0),
        ("cwde_neg", "cwde", 0x1122_3344_0000_8000, 0),
        ("cdqe_pos", "cdqe", 0xffff_ffff_7fff_ffff, 0),
        ("cdqe_neg", "cdqe", 0x0000_0000_8000_0000, 0),
        ("cwd_pos", "cwd", 0x1122_3344_5566_7fff, 0),
        ("cwd_neg", "cwd", 0x1122_3344_5566_8000, 0),
        ("cdq_pos", "cdq", 0xffff_ffff_7fff_ffff, 0),
        ("cdq_neg", "cdq", 0x0000_0000_8000_0000, 0),
        ("cqo_pos", "cqo", 0x7fff_ffff_ffff_ffff, 0),
        ("cqo_neg", "cqo", 0x8000_0000_0000_0000, 0),
        ("movzx_16_8", "movzx ax, bl", 0xffff_ffff_ffff_ffff, 0x81),
        ("movzx_32_8h", "movzx eax, bh", 0xffff_ffff_ffff_ffff, 0x8100),
        ("movzx_64_8", "movzx rax, bl", 0xffff_ffff_ffff_ffff, 0xff),
        ("movzx_32_16", "movzx eax, bx", 0xffff_ffff_ffff_ffff, 0x8001),
        ("movzx_64_16", "movzx rax, bx", 0xffff_ffff_ffff_ffff, 0xffff),
        ("movsx_16_8", "movsx ax, bl", 0xffff_ffff_ffff_ffff, 0x81),
        ("movsx_32_8h", "movsx eax, bh", 0xffff_ffff_ffff_ffff, 0x8100),
        ("movsx_64_8", "movsx rax, bl", 0, 0x80),
        ("movsx_32_16", "movsx eax, bx", 0xffff_ffff_ffff_ffff, 0x8001),
        ("movsx_64_16", "movsx rax, bx", 0, 0x8000),
        ("movsxd_64_32_neg", "movsxd rax, ebx", 0, 0x8000_0001),
        ("movsxd_64_32_pos", "movsxd rax, ebx", u64::MAX, 0x7fff_ffff),
        ("movabs_64", "movabs rax, 0xdeadbeefcafebabe", 0, 0),
    ] {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, rax);
        st.set_gpr(reg::RBX, rbx);
        st.set_gpr(reg::RDX, 0x1122_3344_5566_7788);
        st.set_gpr(reg::R12, 0x0102_0304_0506_0708);
        cases.push(X86TestCase::asm("gp_bit", tag, asm, st));
    }
}

fn add_gp_lea_cmov_setcc_cases(cases: &mut Vec<X86TestCase>) {
    // lea variants: SIB scales, disp8/disp32, index-only, RIP-relative, addr32 (0x67), 16/32/64-bit
    let lea_forms: &[(&str, &str)] = &[
        ("lea64_base_d8", "lea rax, [rbx + 0x40]"),
        ("lea64_base_neg_d8", "lea rax, [rbx - 0x10]"),
        ("lea64_sib_s1", "lea rax, [rbx + rcx]"),
        ("lea64_sib_s2", "lea rax, [rbx + rcx*2 + 0x100]"),
        ("lea64_sib_s4", "lea rax, [rbx + rcx*4 - 0x200]"),
        ("lea64_sib_s8", "lea rax, [r8 + r9*8 + 0x123456]"),
        ("lea64_idx_only", "lea rax, [rcx*4 + 0x1000]"),
        ("lea64_rip_pos", "lea rax, [rip + 0x100]"),
        ("lea64_rip_neg", "lea rax, [rip - 0x40]"),
        ("lea32_sib", "lea eax, [rbx + rcx*8 + 0x10]"),
        ("lea16_sib", "lea ax, [rbx + rcx*4 + 0x10]"),
        ("lea64_addr32", "lea rax, [ebx + ecx*2 + 0x10]"),
        ("lea32_addr32", "lea eax, [ebx + 0x20]"),
        ("mov_addr32_load", "mov rax, qword ptr [esi + 0x10]"),
    ];
    for &(tag, asm) in lea_forms {
        let mut st = filled_state(true);
        st.set_gpr(reg::RBX, 0x1234_5678_9abc_def0);
        st.set_gpr(reg::RCX, 0x0000_0001_0000_0010);
        st.set_gpr(reg::R8, 0x1000_0000_0000_0000);
        st.set_gpr(reg::R9, 0x0000_0000_0000_0100);
        // Set upper 32 bits of RSI to non-zero so `addr32` (`[esi + 0x10]`) proves 32-bit truncation!
        st.set_gpr(reg::RSI, 0xdead_beef_0000_0000 | X86_DATA_BASE);
        cases.push(
            X86TestCase::asm("gp_ctrl", tag, asm, st)
                .with_mem(X86_DATA_BASE + 0x10, 0x1122_3344_5566_7788u64.to_le_bytes().to_vec()),
        );
    }

    // All 16 condition codes for cmovcc (16/32/64) and setcc (al/ah/mem8) across flag combos.
    let conds = [
        "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
    ];
    let flag_sets: &[u64] = &[
        RFLAGS_DEFAULT,
        RFLAGS_DEFAULT | RFLAGS_CF,
        RFLAGS_DEFAULT | RFLAGS_ZF,
        RFLAGS_DEFAULT | RFLAGS_SF,
        RFLAGS_DEFAULT | RFLAGS_OF,
        RFLAGS_DEFAULT | RFLAGS_PF,
        RFLAGS_DEFAULT | RFLAGS_SF | RFLAGS_OF,
        RFLAGS_DEFAULT | RFLAGS_CF | RFLAGS_ZF | RFLAGS_SF | RFLAGS_OF | RFLAGS_PF | RFLAGS_AF,
    ];
    for &cc in &conds {
        for (fi, &rf) in flag_sets.iter().enumerate() {
            for &(wtag, dst, src) in &[("16", "ax", "bx"), ("32", "eax", "ebx"), ("64", "rax", "rbx")] {
                let mut st = clean_state();
                st.set_gpr(reg::RAX, 0xfeed_face_1122_3344);
                st.set_gpr(reg::RBX, 0xdead_beef_5566_7788);
                st.rflags = rf;
                cases.push(X86TestCase::asm(
                    "gp_ctrl",
                    format!("cmov{cc}_{wtag}_f{fi}"),
                    format!("cmov{cc} {dst}, {src}"),
                    st,
                ));
            }
            // setcc reg8 & mem8
            let mut st = filled_state(true);
            st.set_gpr(reg::RAX, 0xfeed_face_1122_3344);
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x20);
            st.rflags = rf;
            cases.push(X86TestCase::asm(
                "gp_ctrl",
                format!("set{cc}_al_f{fi}"),
                format!("set{cc} al"),
                st.clone(),
            ));
            if fi < 2 {
                cases.push(X86TestCase::asm(
                    "gp_ctrl",
                    format!("set{cc}_m8_f{fi}"),
                    format!("set{cc} byte ptr [rsi]"),
                    st,
                ));
            }
        }
    }
}

fn add_gp_stack_ctrl_cases(cases: &mut Vec<X86TestCase>) {
    // push/pop edge cases including push rsp, pop rsp, 16-bit push/pop, imm, mem
    let stack_cases: &[(&str, &str)] = &[
        ("push_r64", "push rax"),
        ("push_r15", "push r15"),
        ("push_rsp", "push rsp"),
        ("push_imm8", "push -16"),
        ("push_imm32", "push 0x12345678"),
        ("push_m64", "push qword ptr [rsi]"),
        ("push_r16", "push ax"),
        ("pop_r64", "pop rax"),
        ("pop_r14", "pop r14"),
        ("pop_rsp", "pop rsp"),
        ("pop_m64", "pop qword ptr [rdi]"),
        ("pop_r16", "pop ax"),
    ];
    for &(tag, asm) in stack_cases {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x1122_3344_5566_7788);
        st.set_gpr(reg::R15, 0xdead_beef_cafe_babe);
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        st.set_gpr(reg::RDI, X86_DATA_BASE + 0x20);
        // For `pop rsp`, put a valid address inside DATA_BASE on top of stack!
        let top_val = if tag == "pop_rsp" {
            X86_STACK_TOP - 0x20
        } else {
            0x0123_4567_89ab_cdef
        };
        cases.push(
            X86TestCase::asm("gp_ctrl", tag, asm, st)
                .with_mem(X86_DATA_BASE + 0x10, 0x9988_7766_5544_3322u64.to_le_bytes().to_vec())
                .with_mem(X86_STACK_TOP, top_val.to_le_bytes().to_vec()),
        );
    }

    // Multi-instruction control flow: jcc (all 16 conds), call/ret, ret imm16, indirect jmp/call, loop
    let mut st = clean_state();
    st.set_gpr(reg::RAX, 10);
    st.set_gpr(reg::RBX, 0);
    cases.push(
        X86TestCase::asm(
            "gp_ctrl",
            "multi_sum_loop",
            "1:\nadd rbx, rax\ndec rax\njnz 1b\n",
            st,
        )
        .with_steps(64, true),
    );

    let st = clean_state();
    cases.push(
        X86TestCase::asm(
            "gp_ctrl",
            "multi_call_ret_imm16",
            concat!(
                "push 0x11223344\n",
                "call 1f\n",
                "jmp 2f\n",
                "1:\n",
                "mov rax, qword ptr [rsp + 8]\n",
                "add rax, 0x55\n",
                "ret 8\n",
                "2:\n",
                "inc rax\n",
            ),
            st,
        )
        .with_steps(32, true),
    );

    // Indirect call & indirect jmp via register and memory.
    let mut st = clean_state();
    st.set_gpr(reg::RDI, X86_DATA_BASE + 0x30);
    cases.push(
        X86TestCase::asm(
            "gp_ctrl",
            "multi_indirect_call_jmp",
            concat!(
                "lea rcx, [rip + 1f]\n",
                "mov qword ptr [rdi], rcx\n",
                "call qword ptr [rdi]\n",
                "lea rdx, [rip + 2f]\n",
                "jmp rdx\n",
                "1:\n",
                "mov rax, 0x42\n",
                "ret\n",
                "2:\n",
                "add rax, 0x100\n",
            ),
            st,
        )
        .with_steps(32, true),
    );

    // All 16 jcc conditions (taken & not-taken) in one mini-program per flag state.
    let conds = [
        "o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g",
    ];
    for &cc in &conds {
        for &(ftag, rf) in &[
            ("clear", RFLAGS_DEFAULT),
            ("set", RFLAGS_DEFAULT | RFLAGS_CF | RFLAGS_ZF | RFLAGS_SF | RFLAGS_OF | RFLAGS_PF),
            ("s_only", RFLAGS_DEFAULT | RFLAGS_SF),
        ] {
            let mut st = clean_state();
            st.rflags = rf;
            cases.push(
                X86TestCase::asm(
                    "gp_ctrl",
                    format!("j{cc}_{ftag}"),
                    format!("j{cc} 1f\nmov rax, 1\njmp 2f\n1:\nmov rax, 2\n2:\nnop\n"),
                    st,
                )
                .with_steps(8, true),
            );
        }
    }
}

fn add_gp_lock_rep_fs_nop_cases(cases: &mut Vec<X86TestCase>) {
    // xchg across 8/16/32/64 reg-reg & reg-mem
    let xchg_forms: &[(&str, &str)] = &[
        ("xchg_64_rr", "xchg rax, rbx"),
        ("xchg_32_rr", "xchg eax, ebx"),
        ("xchg_32_eax_eax", "xchg eax, eax"),
        ("xchg_16_rr", "xchg ax, bx"),
        ("xchg_8_al_ah", "xchg al, ah"),
        ("xchg_64_mr", "xchg qword ptr [rsi], rbx"),
        ("xchg_32_mr", "xchg dword ptr [rsi], ebx"),
        ("xchg_16_mr", "xchg word ptr [rsi], bx"),
        ("xchg_8_mr", "xchg byte ptr [rsi], bl"),
    ];
    for &(tag, asm) in xchg_forms {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x1122_3344_5566_7788);
        st.set_gpr(reg::RBX, 0xdead_beef_cafe_babe);
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm("gp_sys", tag, asm, st)
                .with_mem(X86_DATA_BASE + 0x10, 0x0123_4567_89ab_cdefu64.to_le_bytes().to_vec()),
        );
    }

    // LOCK atomics: cmpxchg (eq & neq), xadd, inc, dec, add, sub, and, or, xor, bts, btr, btc
    for &(wtag, ptr_ty, reg_s, init_rax) in &[
        ("8", "byte ptr", "bl", 0xefu64),
        ("16", "word ptr", "bx", 0xcdefu64),
        ("32", "dword ptr", "ebx", 0x89ab_cdefu64),
        ("64", "qword ptr", "rbx", 0x0123_4567_89ab_cdefu64),
    ] {
        // cmpxchg equal & not-equal
        for &(mtag, rax_val) in &[("eq", init_rax), ("neq", init_rax ^ 1)] {
            let mut st = clean_state();
            st.set_gpr(reg::RAX, rax_val);
            st.set_gpr(reg::RBX, 0xdead_beef_cafe_babe);
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            cases.push(
                X86TestCase::asm(
                    "gp_sys",
                    format!("lock_cmpxchg_{wtag}_{mtag}"),
                    format!("lock cmpxchg {ptr_ty} [rsi], {reg_s}"),
                    st,
                )
                .with_mem(X86_DATA_BASE + 0x10, 0x0123_4567_89ab_cdefu64.to_le_bytes().to_vec()),
            );
        }
        // lock xadd
        let mut st = clean_state();
        st.set_gpr(reg::RBX, 0x0000_0001_0001_0005);
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "gp_sys",
                format!("lock_xadd_{wtag}"),
                format!("lock xadd {ptr_ty} [rsi], {reg_s}"),
                st,
            )
            .with_mem(X86_DATA_BASE + 0x10, 0x0123_4567_89ab_cdefu64.to_le_bytes().to_vec()),
        );
        // lock inc, dec, add, sub, and, or, xor
        for &op in &["inc", "dec"] {
            let mut st = clean_state();
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            st.rflags |= RFLAGS_CF;
            cases.push(
                X86TestCase::asm(
                    "gp_sys",
                    format!("lock_{op}_{wtag}"),
                    format!("lock {op} {ptr_ty} [rsi]"),
                    st,
                )
                .with_mem(X86_DATA_BASE + 0x10, 0x7fff_ffff_ffff_ffffu64.to_le_bytes().to_vec()),
            );
        }
        for &op in &["add", "sub", "and", "or", "xor"] {
            let mut st = clean_state();
            st.set_gpr(reg::RBX, 0x0000_0000_00ff_00aa);
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            cases.push(
                X86TestCase::asm(
                    "gp_sys",
                    format!("lock_{op}_{wtag}"),
                    format!("lock {op} {ptr_ty} [rsi], {reg_s}"),
                    st,
                )
                .with_mem(X86_DATA_BASE + 0x10, 0x1234_5678_9abc_def0u64.to_le_bytes().to_vec()),
            );
        }
    }
    for &op in &["bts", "btr", "btc"] {
        let mut st = clean_state();
        st.set_gpr(reg::RBX, 13);
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm(
                "gp_sys",
                format!("lock_{op}_64"),
                format!("lock {op} qword ptr [rsi], rbx"),
                st,
            )
            .with_mem(X86_DATA_BASE + 0x10, 0x0000_0000_0000_2001u64.to_le_bytes().to_vec()),
        );

        // LOCK BTS/BTR/BTC with negative signed memory bit offsets across 16/32/64-bit operands!
        let mem_window: Vec<u8> = (0u8..64).map(|i| i.wrapping_mul(0x37).wrapping_add(0xa5)).collect();
        for &(wtag, ptr_ty, bit_reg, bit_off, otag) in &[
            ("16", "word ptr", "bx", (-1i64) as u64, "neg1"),
            ("16", "word ptr", "bx", (-17i64) as u64, "neg17"),
            ("32", "dword ptr", "ebx", (-1i64) as u64, "neg1"),
            ("32", "dword ptr", "ebx", (-33i64) as u64, "neg33"),
            ("64", "qword ptr", "rbx", (-1i64) as u64, "neg1"),
            ("64", "qword ptr", "rbx", (-65i64) as u64, "neg65"),
        ] {
            let mut st_neg = clean_state();
            st_neg.set_gpr(reg::RBX, bit_off);
            st_neg.set_gpr(reg::RSI, X86_DATA_BASE + 0x40);
            cases.push(
                X86TestCase::asm(
                    "gp_sys",
                    format!("lock_{op}_{wtag}_mem_{otag}"),
                    format!("lock {op} {ptr_ty} [rsi], {bit_reg}"),
                    st_neg,
                )
                .with_mem(X86_DATA_BASE + 0x20, mem_window.clone()),
            );
        }
    }

    // REP string operations: movsb/movsq/stosb/stosq (fwd DF=0, bwd DF=1, rcx=0, single-step, full)
    // Also cld / std.
    for &(tag, asm, df, rcx, steps, exit_end) in &[
        ("rep_movsb_fwd", "rep movsb", false, 12u64, 20usize, true),
        ("rep_movsb_bwd", "rep movsb", true, 6, 16, true),
        ("rep_movsb_zero", "rep movsb", false, 0, 1, false),
        ("rep_movsb_step1", "rep movsb", false, 5, 1, false),
        ("rep_movsq_fwd", "rep movsq", false, 3, 10, true),
        ("rep_movsq_bwd", "rep movsq", true, 2, 10, true),
        ("rep_stosb_fwd", "rep stosb", false, 10, 16, true),
        ("rep_stosb_bwd", "rep stosb", true, 5, 16, true),
        ("rep_stosb_zero", "rep stosb", false, 0, 1, false),
        ("rep_stosq_fwd", "rep stosq", false, 3, 10, true),
        ("rep_stosq_bwd", "rep stosq", true, 2, 10, true),
        ("repe_cmpsb_diff", "repe cmpsb", false, 8, 16, true),
        ("repne_scasb_find", "repne scasb", false, 8, 16, true),
        ("cld_from_1", "cld", true, 0, 1, false),
        ("std_from_0", "std", false, 0, 1, false),
    ] {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x4242_4242_4242_4258); // 'X' in al
        st.set_gpr(reg::RCX, rcx);
        let src_off = if df { 0x38 } else { 0x10 };
        let dst_off = if df { 0x88 } else { 0x60 };
        st.set_gpr(reg::RSI, X86_DATA_BASE + src_off);
        st.set_gpr(reg::RDI, X86_DATA_BASE + dst_off);
        if df {
            st.rflags |= RFLAGS_DF;
        }
        cases.push(
            X86TestCase::asm("gp_sys", tag, asm, st)
                .with_mem(X86_DATA_BASE + 0x10, b"0123456789abcdef0123456789abcdef0123456789abcdef".to_vec())
                .with_mem(X86_DATA_BASE + 0x60, b"0123X56789abcdef0123456789abcdef0123456789abcdef".to_vec())
                .with_steps(steps, exit_end),
        );
    }

    // fs: segment override load/store
    for &(tag, asm) in &[
        ("fs_load_disp", "mov rax, qword ptr fs:[0x28]"),
        ("fs_store_disp", "mov qword ptr fs:[0x10], rbx"),
        ("fs_load_base_idx", "mov eax, dword ptr fs:[rcx + 8]"),
        ("fs_add_mem", "add qword ptr fs:[0x28], rbx"),
    ] {
        let mut st = clean_state();
        st.set_gpr(reg::RBX, 0xdead_beef_cafe_babe);
        st.set_gpr(reg::RCX, 0x18);
        cases.push(
            X86TestCase::asm("gp_sys", tag, asm, st)
                .with_mem(X86_FS_BASE + 0x20, 0x1122_3344_5566_7788u64.to_le_bytes().to_vec())
                .with_mem(X86_FS_BASE + 0x28, 0x0102_0304_0506_0708u64.to_le_bytes().to_vec()),
        );
    }

    // Legacy null segment overrides (CS/DS/ES/SS) or GS before FS: FS is last and wins on both
    // Intel and AMD silicon (`mov rax, qword ptr [rsi]` with `RSI = 0x28`).
    for &(tag, bs) in &[
        ("seg_cs_then_fs", &[0x2eu8, 0x64, 0x48, 0x8b, 0x06][..]),
        ("seg_ds_then_fs", &[0x3eu8, 0x64, 0x48, 0x8b, 0x06][..]),
        ("seg_es_then_fs", &[0x26u8, 0x64, 0x48, 0x8b, 0x06][..]),
        ("seg_ss_then_fs", &[0x36u8, 0x64, 0x48, 0x8b, 0x06][..]),
        ("seg_gs_then_fs", &[0x65u8, 0x64, 0x48, 0x8b, 0x06][..]),
    ] {
        let mut st = clean_state();
        st.set_gpr(reg::RSI, 0x28);
        cases.push(
            X86TestCase::bytes("gp_sys", tag, bs.to_vec(), st)
                .with_mem(X86_FS_BASE + 0x28, 0x0102_0304_0506_0708u64.to_le_bytes().to_vec()),
        );
    }

    // Multi-byte NOPs (explicit raw bytes for exact coverage of all canonical 1..9-byte NOPs), pause, fences
    let nop_bytes: &[(&str, &[u8])] = &[
        ("nop_1", &[0x90]),
        ("nop_2_6690", &[0x66, 0x90]),
        ("nop_3", &[0x0f, 0x1f, 0x00]),
        ("nop_4", &[0x0f, 0x1f, 0x40, 0x00]),
        ("nop_5", &[0x0f, 0x1f, 0x44, 0x00, 0x00]),
        ("nop_6", &[0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00]),
        ("nop_7", &[0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00]),
        ("nop_8", &[0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]),
        ("nop_9", &[0x66, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00]),
        ("pause", &[0xf3, 0x90]),
        ("lfence", &[0x0f, 0xae, 0xe8]),
        ("sfence", &[0x0f, 0xae, 0xf8]),
        ("mfence", &[0x0f, 0xae, 0xf0]),
    ];
    for &(tag, bs) in nop_bytes {
        cases.push(X86TestCase::bytes("gp_sys", tag, bs.to_vec(), clean_state()));
    }

    // Architectural faults: ud2, int3, syscall, unmapped read/write
    cases.push(X86TestCase::asm("gp_sys", "fault_ud2", "ud2", clean_state()));
    cases.push(X86TestCase::asm("gp_sys", "fault_int3", "int3", clean_state()));
    cases.push(X86TestCase::asm("gp_sys", "fault_syscall", "syscall", clean_state()));
    let mut st_pf = clean_state();
    st_pf.set_gpr(reg::RSI, 0x0000_0000_0090_0000);
    cases.push(X86TestCase::asm("gp_sys", "fault_pf_read", "mov rax, qword ptr [rsi]", st_pf));
}

fn add_sse_int_cases(cases: &mut Vec<X86TestCase>) {
    let mem_a: u128 = 0x807f_00ff_dead_beef_0123_4567_89ab_cdef;
    let mem_b: u128 = 0x7f80_ff00_1122_3344_fedc_ba98_7654_3210;

    let sse_forms: &[(&str, &str)] = &[
        // 128-bit moves (aligned at DATA_BASE+0x10 and unaligned at DATA_BASE+0x13 for movups/movdqu)
        ("movups_rr", "movups xmm0, xmm1"),
        ("movups_load_unaligned", "movups xmm0, xmmword ptr [rsi + 3]"),
        ("movups_store_unaligned", "movups xmmword ptr [rdi + 5], xmm1"),
        ("movaps_rr", "movaps xmm0, xmm1"),
        ("movaps_load_aligned", "movaps xmm0, xmmword ptr [rsi]"),
        ("movaps_store_aligned", "movaps xmmword ptr [rdi], xmm1"),
        ("movdqu_rr", "movdqu xmm0, xmm1"),
        ("movdqu_load_unaligned", "movdqu xmm0, xmmword ptr [rsi + 1]"),
        ("movdqu_store_unaligned", "movdqu xmmword ptr [rdi + 7], xmm1"),
        ("movdqa_rr", "movdqa xmm0, xmm1"),
        ("movdqa_load_aligned", "movdqa xmm0, xmmword ptr [rsi]"),
        ("movdqa_store_aligned", "movdqa xmmword ptr [rdi], xmm1"),
        // movss/movsd/movd/movq
        ("movss_store", "movss dword ptr [rdi], xmm1"),
        ("movsd_store", "movsd qword ptr [rdi], xmm1"),
        ("movd_load", "movd xmm0, dword ptr [rsi]"),
        ("movd_store", "movd dword ptr [rdi], xmm1"),
        ("movq_store", "movq qword ptr [rdi], xmm1"),
        // Bitwise
        ("xorps_rr", "xorps xmm0, xmm1"),
        ("xorpd_rr", "xorpd xmm0, xmm1"),
        ("pxor_rr", "pxor xmm0, xmm1"),
        ("pxor_rm", "pxor xmm0, xmmword ptr [rsi]"),
        ("orps_rr", "orps xmm0, xmm1"),
        ("orpd_rr", "orpd xmm0, xmm1"),
        ("por_rr", "por xmm0, xmm1"),
        ("andps_rr", "andps xmm0, xmm1"),
        ("andpd_rr", "andpd xmm0, xmm1"),
        ("pand_rr", "pand xmm0, xmm1"),
        ("andnps_rr", "andnps xmm0, xmm1"),
        ("andnpd_rr", "andnpd xmm0, xmm1"),
        ("pandn_rr", "pandn xmm0, xmm1"),
        // Comparisons & mask
        ("pcmpeqb_rr", "pcmpeqb xmm0, xmm1"),
        ("pcmpeqw_rr", "pcmpeqw xmm0, xmm1"),
        ("pcmpeqd_rr", "pcmpeqd xmm0, xmm1"),
        ("pcmpgtb_rr", "pcmpgtb xmm0, xmm1"),
        ("pcmpgtw_rr", "pcmpgtw xmm0, xmm1"),
        ("pcmpgtd_rr", "pcmpgtd xmm0, xmm1"),
        ("pmovmskb_r8", "pmovmskb r8d, xmm1"),
        // Shuffles
        ("pshufd_1b", "pshufd xmm0, xmm1, 0x1b"),
        ("pshufd_4e", "pshufd xmm0, xmm1, 0x4e"),
        ("pshufd_rm", "pshufd xmm0, xmmword ptr [rsi], 0xb1"),
        ("pshuflw_1b", "pshuflw xmm0, xmm1, 0x1b"),
        ("pshufhw_4e", "pshufhw xmm0, xmm1, 0x4e"),
        // Unpacks
        ("punpcklbw", "punpcklbw xmm0, xmm1"),
        ("punpcklwd", "punpcklwd xmm0, xmm1"),
        ("punpckldq", "punpckldq xmm0, xmm1"),
        ("punpcklqdq", "punpcklqdq xmm0, xmm1"),
        ("punpckhbw", "punpckhbw xmm0, xmm1"),
        ("punpckhwd", "punpckhwd xmm0, xmm1"),
        ("punpckhdq", "punpckhdq xmm0, xmm1"),
        ("punpckhqdq", "punpckhqdq xmm0, xmm1"),
        // Packed add/sub
        ("paddb", "paddb xmm0, xmm1"),
        ("paddw", "paddw xmm0, xmm1"),
        ("paddd", "paddd xmm0, xmm1"),
        ("paddq", "paddq xmm0, xmm1"),
        ("psubb", "psubb xmm0, xmm1"),
        ("psubw", "psubw xmm0, xmm1"),
        ("psubd", "psubd xmm0, xmm1"),
        ("psubq", "psubq xmm0, xmm1"),
        // Packed shifts (imm8)
        ("psllw_0", "psllw xmm0, 0"),
        ("psllw_5", "psllw xmm0, 5"),
        ("psllw_16", "psllw xmm0, 16"),
        ("pslld_13", "pslld xmm0, 13"),
        ("pslld_32", "pslld xmm0, 32"),
        ("psllq_33", "psllq xmm0, 33"),
        ("psllq_64", "psllq xmm0, 64"),
        ("psrlw_5", "psrlw xmm0, 5"),
        ("psrlw_16", "psrlw xmm0, 16"),
        ("psrld_13", "psrld xmm0, 13"),
        ("psrld_32", "psrld xmm0, 32"),
        ("psrlq_33", "psrlq xmm0, 33"),
        ("psrlq_64", "psrlq xmm0, 64"),
        ("psraw_5", "psraw xmm0, 5"),
        ("psraw_16", "psraw xmm0, 16"),
        ("psrad_13", "psrad xmm0, 13"),
        ("psrad_32", "psrad xmm0, 32"),
        ("pslldq_0", "pslldq xmm0, 0"),
        ("pslldq_3", "pslldq xmm0, 3"),
        ("pslldq_15", "pslldq xmm0, 15"),
        ("pslldq_16", "pslldq xmm0, 16"),
        ("psrldq_0", "psrldq xmm0, 0"),
        ("psrldq_5", "psrldq xmm0, 5"),
        ("psrldq_15", "psrldq xmm0, 15"),
        ("psrldq_16", "psrldq xmm0, 16"),
        // Packed shifts (XMM register count — tests low 64-bit count with non-zero upper 64 bits!)
        ("psllw_xmm", "psllw xmm0, xmm2"),
        ("pslld_xmm", "pslld xmm0, xmm2"),
        ("psllq_xmm", "psllq xmm0, xmm2"),
        ("psrlw_xmm", "psrlw xmm0, xmm2"),
        ("psrld_xmm", "psrld xmm0, xmm2"),
        ("psrlq_xmm", "psrlq xmm0, xmm2"),
        ("psraw_xmm", "psraw xmm0, xmm2"),
        ("psrad_xmm", "psrad xmm0, xmm2"),
        ("psraw_xmm_big", "psraw xmm0, xmm3"),
        ("psrad_xmm_big", "psrad xmm0, xmm3"),
        ("psllq_xmm_big", "psllq xmm0, xmm3"),
        // pextrw / pinsrw (including imm8 >= 8 masking mod 8!)
        ("pextrw_0", "pextrw eax, xmm0, 0"),
        ("pextrw_7", "pextrw r9d, xmm0, 7"),
        ("pextrw_11", "pextrw eax, xmm0, 11"),
        ("pinsrw_0_r", "pinsrw xmm0, ebx, 0"),
        ("pinsrw_7_r", "pinsrw xmm0, ebx, 7"),
        ("pinsrw_9_r", "pinsrw xmm0, ebx, 9"),
        ("pinsrw_3_m", "pinsrw xmm0, word ptr [rsi], 3"),
        // pminub / pmaxub / pavgb
        ("pminub_rr", "pminub xmm0, xmm1"),
        ("pmaxub_rr", "pmaxub xmm0, xmm1"),
        ("pavgb_rr", "pavgb xmm0, xmm1"),
    ];

    for &(tag, asm) in sse_forms {
        let mut st = clean_state();
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        st.set_gpr(reg::RDI, X86_DATA_BASE + 0x40);
        st.set_gpr(reg::RBX, 0xdead_beef_cafe_1234);
        st.xmm[0] = mem_a;
        st.xmm[1] = mem_b;
        // xmm2 has low 64-bit count = 5, upper 64 bits non-zero (must be ignored by shift!).
        st.xmm[2] = (0xdead_beef_cafe_babe_u128 << 64) | 5u128;
        // xmm3 has low 64-bit count = 65 (overshift!).
        st.xmm[3] = 65u128;
        cases.push(
            X86TestCase::asm("sse_int", tag, asm, st)
                .with_mem(X86_DATA_BASE + 0x10, mem_a.to_le_bytes().to_vec())
                .with_mem(X86_DATA_BASE + 0x20, mem_b.to_le_bytes().to_vec()),
        );
    }

    // Unaligned 16-byte #GP fault tests on movaps & movdqa!
    for &(tag, asm) in &[
        ("movaps_unaligned_load_gp", "movaps xmm0, xmmword ptr [rsi + 4]"),
        ("movaps_unaligned_store_gp", "movaps xmmword ptr [rdi + 8], xmm1"),
        ("movdqa_unaligned_load_gp", "movdqa xmm0, xmmword ptr [rsi + 1]"),
        ("movdqa_unaligned_store_gp", "movdqa xmmword ptr [rdi + 2], xmm1"),
    ] {
        let mut st = clean_state();
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        st.set_gpr(reg::RDI, X86_DATA_BASE + 0x40);
        cases.push(X86TestCase::asm("sse_int", tag, asm, st).with_gp_sigsegv());
    }
}

fn add_sse_fp_cases(cases: &mut Vec<X86TestCase>) {
    // IEEE-754 f32 & f64 edge value palettes.
    let f32_vals: &[(&str, u32)] = &[
        ("pzero", 0x0000_0000),
        ("nzero", 0x8000_0000),
        ("pone", 0x3f80_0000),
        ("none", 0xbf80_0000),
        ("p1p5", 0x3fc0_0000),
        ("n2p5", 0xc020_0000),
        ("min_sub", 0x0000_0001),
        ("nmin_sub", 0x8000_0001),
        ("max_sub", 0x007f_ffff),
        ("max_fin", 0x7f7f_ffff),
        ("pinf", 0x7f80_0000),
        ("ninf", 0xff80_0000),
        ("qnan", 0x7fc0_0042),
        ("snan", 0x7f80_0013),
        ("nqnan", 0xffc0_0042),
        ("nsnan", 0xff80_0013),
    ];
    let f64_vals: &[(&str, u64)] = &[
        ("pzero", 0x0000_0000_0000_0000),
        ("nzero", 0x8000_0000_0000_0000),
        ("pone", 0x3ff0_0000_0000_0000),
        ("none", 0xbff0_0000_0000_0000),
        ("p1p5", 0x3ff8_0000_0000_0000),
        ("n2p5", 0xc004_0000_0000_0000),
        ("min_sub", 0x0000_0000_0000_0001),
        ("nmin_sub", 0x8000_0000_0000_0001),
        ("max_sub", 0x000f_ffff_ffff_ffff),
        ("max_fin", 0x7fef_ffff_ffff_ffff),
        ("pinf", 0x7ff0_0000_0000_0000),
        ("ninf", 0xfff0_0000_0000_0000),
        ("qnan", 0x7ff8_0000_0000_0042),
        ("snan", 0x7ff0_0000_0000_0013),
        ("nqnan", 0xfff8_0000_0000_0042),
        ("nsnan", 0xfff0_0000_0000_0013),
    ];

    // Critical binary pairs covering all tricky IEEE-754 & x86 min/max/NaN/zero/subnormal cases.
    let bin_pair_indices: &[(usize, usize)] = &[
        (0, 0),   // +0, +0
        (0, 1),   // +0, -0
        (1, 0),   // -0, +0
        (1, 1),   // -0, -0
        (2, 3),   // +1, -1
        (4, 5),   // +1.5, -2.5
        (6, 7),   // +min_sub, -min_sub
        (6, 8),   // +min_sub, +max_sub
        (6, 0),   // +min_sub, +0 (subnormal + zero -> check DE!)
        (0, 6),   // +0, +min_sub
        (6, 10),  // +min_sub, +Inf (subnormal + Inf -> check DE!)
        (10, 6),  // +Inf, +min_sub
        (6, 12),  // +min_sub, QNaN (subnormal + QNaN -> check DE!)
        (12, 6),  // QNaN, +min_sub
        (6, 13),  // +min_sub, SNaN (subnormal + SNaN -> check DE!)
        (13, 6),  // SNaN, +min_sub
        (9, 9),   // max_fin, max_fin (overflow)
        (9, 2),   // max_fin, 1.0
        (2, 0),   // +1, +0 (div by zero)
        (3, 1),   // -1, -0
        (0, 10),  // +0, +Inf (0*Inf)
        (10, 10), // +Inf, +Inf (Inf-Inf, Inf/Inf)
        (10, 11), // +Inf, -Inf
        (12, 2),  // QNaN, +1 (x86 min/max returns 2nd!)
        (2, 12),  // +1, QNaN
        (13, 2),  // SNaN, +1
        (2, 13),  // +1, SNaN
        (12, 13), // QNaN, SNaN
        (14, 2),  // -QNaN, +1 (negative QNaN payload & sign preservation!)
        (2, 14),  // +1, -QNaN
        (15, 2),  // -SNaN, +1 (negative SNaN quieted with sign+payload preserved!)
        (2, 15),  // +1, -SNaN
        (14, 15), // -QNaN, -SNaN
        (15, 14), // -SNaN, -QNaN
    ];

    for &op in &["addss", "subss", "mulss", "divss", "minss", "maxss"] {
        for &(ia, ib) in bin_pair_indices {
            let (na, va) = f32_vals[ia];
            let (nb, vb) = f32_vals[ib];
            let mut st = clean_state();
            st.xmm[0] = (0xdead_beef_cafe_babe_1122_3344_u128 << 32) | (va as u128);
            st.xmm[1] = (0x5566_7788_99aa_bbcc_ddee_ff00_u128 << 32) | (vb as u128);
            cases.push(X86TestCase::asm(
                "sse_fp",
                format!("{op}_{na}_{nb}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
        }
    }
    for &op in &["addsd", "subsd", "mulsd", "divsd", "minsd", "maxsd"] {
        for &(ia, ib) in bin_pair_indices {
            let (na, va) = f64_vals[ia];
            let (nb, vb) = f64_vals[ib];
            let mut st = clean_state();
            st.xmm[0] = (0xdead_beef_cafe_babe_u128 << 64) | (va as u128);
            st.xmm[1] = (0x1122_3344_5566_7788_u128 << 64) | (vb as u128);
            cases.push(X86TestCase::asm(
                "sse_fp",
                format!("{op}_{na}_{nb}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
        }
    }

    // sqrtss / sqrtsd across all special values
    for &(name, va) in f32_vals {
        let mut st = clean_state();
        st.xmm[0] = 0xaaaa_bbbb_cccc_dddd_eeee_ffff_0000_0000u128;
        st.xmm[1] = va as u128;
        cases.push(X86TestCase::asm(
            "sse_fp",
            format!("sqrtss_{name}"),
            "sqrtss xmm0, xmm1",
            st,
        ));
    }
    for &(name, va) in f64_vals {
        let mut st = clean_state();
        st.xmm[0] = 0xaaaa_bbbb_cccc_dddd_0000_0000_0000_0000u128;
        st.xmm[1] = va as u128;
        cases.push(X86TestCase::asm(
            "sse_fp",
            format!("sqrtsd_{name}"),
            "sqrtsd xmm0, xmm1",
            st,
        ));
    }

    // ucomiss / comiss / ucomisd / comisd
    let cmp_pairs: &[(usize, usize)] = &[
        (0, 1),   // +0 == -0
        (2, 2),   // 1 == 1
        (3, 2),   // -1 < 1
        (2, 3),   // 1 > -1
        (11, 10), // -Inf < +Inf
        (6, 0),   // min_sub > +0 (subnormal DE!)
        (6, 10),  // min_sub < +Inf
        (6, 12),  // min_sub vs QNaN
        (12, 6),  // QNaN vs min_sub
        (6, 13),  // min_sub vs SNaN
        (12, 2),  // QNaN unordered
        (2, 12),  // QNaN unordered
        (13, 2),  // SNaN unordered
        (12, 12), // QNaN, QNaN
        (14, 2),  // -QNaN unordered
        (15, 2),  // -SNaN unordered
    ];
    for &op in &["ucomiss", "comiss"] {
        for &(ia, ib) in cmp_pairs {
            let (na, va) = f32_vals[ia];
            let (nb, vb) = f32_vals[ib];
            let mut st = clean_state();
            st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK; // Ensure cleared flags are verified!
            st.xmm[0] = va as u128;
            st.xmm[1] = vb as u128;
            cases.push(X86TestCase::asm(
                "sse_fp",
                format!("{op}_{na}_{nb}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
        }
    }
    for &op in &["ucomisd", "comisd"] {
        for &(ia, ib) in cmp_pairs {
            let (na, va) = f64_vals[ia];
            let (nb, vb) = f64_vals[ib];
            let mut st = clean_state();
            st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK;
            st.xmm[0] = va as u128;
            st.xmm[1] = vb as u128;
            cases.push(X86TestCase::asm(
                "sse_fp",
                format!("{op}_{na}_{nb}"),
                format!("{op} xmm0, xmm1"),
                st,
            ));
        }
    }

    // Conversions: cvtsi2ss/sd, cvttss2si/sd2si, cvtss2si/sd2si, cvtss2sd, cvtsd2ss
    let int_edges: &[u64] = &[
        0,
        1,
        u64::MAX,
        0x7fff_ffff,
        0x8000_0000,
        0x7fff_ffff_ffff_ffff,
        0x8000_0000_0000_0000,
        0x0100_0001, // 2^24 + 1: inexact in f32!
    ];
    for &(op, src) in &[
        ("cvtsi2ss_32", "cvtsi2ss xmm0, ebx"),
        ("cvtsi2ss_64", "cvtsi2ss xmm0, rbx"),
        ("cvtsi2sd_32", "cvtsi2sd xmm0, ebx"),
        ("cvtsi2sd_64", "cvtsi2sd xmm0, rbx"),
    ] {
        for (vi, &v) in int_edges.iter().enumerate() {
            let mut st = clean_state();
            st.set_gpr(reg::RBX, v);
            st.xmm[0] = 0xfeed_face_cafe_babe_1234_5678_0000_0000u128;
            cases.push(X86TestCase::asm("sse_fp", format!("{op}_v{vi}"), src, st));
        }
    }

    // Float-to-int conversions including INT_MIN/INT_MAX boundary overflows, NaN, Inf, half-way values!
    let f32_to_int_vals: &[(&str, u32)] = &[
        ("pzero", 0x0000_0000),
        ("nzero", 0x8000_0000),
        ("min_sub", 0x0000_0001),
        ("nmin_sub", 0x8000_0001),
        ("p0p5", 0x3f00_0000),
        ("n0p5", 0xbf00_0000),
        ("p1p5", 0x3fc0_0000),
        ("p2p5", 0x4020_0000),
        ("n2p5", 0xc020_0000),
        ("i32_min", 0xcf00_0000),     // -2^31 (exact!)
        ("i32_ovf_pos", 0x4f00_0000), // +2^31 (overflows i32 -> 0x80000000, fits i64!)
        ("i32_max_lt", 0x4eff_ffff),  // 2^31 - 128 (fits i32)
        ("i64_min", 0xdf00_0000),     // -2^63 (exact in f32!)
        ("i64_ovf_pos", 0x5f00_0000), // +2^63 (overflows i64!)
        ("pinf", 0x7f80_0000),
        ("ninf", 0xff80_0000),
        ("qnan", 0x7fc0_0001),
        ("snan", 0x7f80_0001),
    ];
    for &(tag, asm) in &[
        ("cvttss2si_32", "cvttss2si eax, xmm1"),
        ("cvttss2si_64", "cvttss2si rax, xmm1"),
        ("cvtss2si_32", "cvtss2si eax, xmm1"),
        ("cvtss2si_64", "cvtss2si rax, xmm1"),
    ] {
        for &(vn, bits) in f32_to_int_vals {
            let mut st = filled_state(true);
            st.xmm[1] = bits as u128;
            cases.push(X86TestCase::asm("sse_fp", format!("{tag}_{vn}"), asm, st));
        }
    }

    let f64_to_int_vals: &[(&str, u64)] = &[
        ("pzero", 0x0000_0000_0000_0000),
        ("nzero", 0x8000_0000_0000_0000),
        ("min_sub", 0x0000_0000_0000_0001),
        ("nmin_sub", 0x8000_0000_0000_0001),
        ("p0p5", 0x3fe0_0000_0000_0000),
        ("p1p5", 0x3ff8_0000_0000_0000),
        ("p2p5", 0x4004_0000_0000_0000),
        ("n2p5", 0xc004_0000_0000_0000),
        ("i32_min", 0xc1e0_0000_0000_0000),        // -2^31
        ("i32_max", 0x41df_ffff_ffc0_0000),        // 2^31 - 1
        ("i32_max_half", 0x41df_ffff_ffe0_0000),   // 2^31 - 0.5 (rounds to 2^31 -> ovf in RNE!)
        ("i32_ovf_pos", 0x41e0_0000_0000_0000),    // +2^31
        ("i32_ovf_neg", 0xc1e0_0000_0020_0000),    // -2^31 - 1
        ("i64_min", 0xc3e0_0000_0000_0000),        // -2^63
        ("i64_ovf_pos", 0x43e0_0000_0000_0000),    // +2^63
        ("i64_max_lt", 0x43df_ffff_ffff_ffff),     // 2^63 - 1024
        ("pinf", 0x7ff0_0000_0000_0000),
        ("ninf", 0xfff0_0000_0000_0000),
        ("qnan", 0x7ff8_0000_0000_0001),
        ("snan", 0x7ff0_0000_0000_0001),
    ];
    for &(tag, asm) in &[
        ("cvttsd2si_32", "cvttsd2si eax, xmm1"),
        ("cvttsd2si_64", "cvttsd2si rax, xmm1"),
        ("cvtsd2si_32", "cvtsd2si eax, xmm1"),
        ("cvtsd2si_64", "cvtsd2si rax, xmm1"),
    ] {
        for &(vn, bits) in f64_to_int_vals {
            let mut st = filled_state(true);
            st.xmm[1] = bits as u128;
            cases.push(X86TestCase::asm("sse_fp", format!("{tag}_{vn}"), asm, st));
        }
    }

    // cvtss2sd / cvtsd2ss
    for &(vn, bits) in f32_vals {
        let mut st = clean_state();
        st.xmm[0] = 0x1122_3344_5566_7788_0000_0000_0000_0000u128;
        st.xmm[1] = bits as u128;
        cases.push(X86TestCase::asm(
            "sse_fp",
            format!("cvtss2sd_{vn}"),
            "cvtss2sd xmm0, xmm1",
            st,
        ));
    }
    for &(vn, bits) in f64_vals {
        let mut st = clean_state();
        st.xmm[0] = 0x1122_3344_5566_7788_99aa_bbcc_0000_0000u128;
        st.xmm[1] = bits as u128;
        cases.push(X86TestCase::asm(
            "sse_fp",
            format!("cvtsd2ss_{vn}"),
            "cvtsd2ss xmm0, xmm1",
            st,
        ));
    }

    // All 4 MXCSR rounding modes (RN=0, RD=1, RU=2, RZ=3) + stmxcsr / ldmxcsr
    for (rm, rtag) in [(0u32, "rn"), (1, "rd"), (2, "ru"), (3, "rz")] {
        let mxcsr = MXCSR_DEFAULT | (rm << 13);
        let mut st = clean_state();
        st.mxcsr = mxcsr;
        st.xmm[0] = 0x3f80_0000u128; // +1.0f
        st.xmm[1] = 0x4040_0000u128; // +3.0f -> 1/3 inexact!
        cases.push(X86TestCase::asm(
            "sse_fp",
            format!("divss_mode_{rtag}"),
            "divss xmm0, xmm1",
            st.clone(),
        ));
        st.xmm[0] = 0xbf80_0000u128; // -1.0f / 3.0f
        cases.push(X86TestCase::asm(
            "sse_fp",
            format!("divss_neg_mode_{rtag}"),
            "divss xmm0, xmm1",
            st,
        ));
    }
    let mut st_mx = clean_state();
    st_mx.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
    st_mx.set_gpr(reg::RDI, X86_DATA_BASE + 0x20);
    st_mx.mxcsr = MXCSR_DEFAULT | 0x2001; // RD + IE set
    cases.push(
        X86TestCase::asm("sse_fp", "stmxcsr", "stmxcsr dword ptr [rdi]", st_mx.clone()),
    );
    cases.push(
        X86TestCase::asm("sse_fp", "ldmxcsr", "ldmxcsr dword ptr [rsi]", st_mx)
            .with_mem(X86_DATA_BASE + 0x10, (MXCSR_DEFAULT | 0x6000).to_le_bytes().to_vec()),
    );
}

fn add_extra_corner_cases(cases: &mut Vec<X86TestCase>) {
    // 1. `41 90` is `xchg r8d, eax` (NOT nop!), while `48 90` is `nop`!
    let mut st = filled_state(true);
    st.set_gpr(reg::RAX, 0x1122_3344_5566_7788);
    st.set_gpr(reg::R8, 0xdead_beef_cafe_babe);
    cases.push(X86TestCase::bytes("corner", "rex_b_90_xchg_r8d_eax", vec![0x41, 0x90], st.clone()));
    cases.push(X86TestCase::bytes("corner", "rex_w_90_nop", vec![0x48, 0x90], st.clone()));
    cases.push(X86TestCase::bytes("corner", "rex_wb_90_xchg_r8_rax", vec![0x49, 0x90], st));

    // 2. `pop qword ptr [rsp]` and `pop qword ptr [rsp + 8]` (RSP increments BEFORE EA computation!)
    for &(tag, asm) in &[
        ("pop_mem_rsp", "pop qword ptr [rsp]"),
        ("pop_mem_rsp_disp8", "pop qword ptr [rsp + 8]"),
        ("push_mem_rsp_disp8", "push qword ptr [rsp + 8]"),
    ] {
        let st = clean_state();
        cases.push(
            X86TestCase::asm("corner", tag, asm, st)
                .with_mem(X86_STACK_TOP, 0x1111_2222_3333_4444u64.to_le_bytes().to_vec())
                .with_mem(X86_STACK_TOP + 8, 0x5555_6666_7777_8888u64.to_le_bytes().to_vec()),
        );
    }

    // 3. `rcl`/`rcr` modulo-9 (8-bit) and modulo-17 (16-bit) counts: 9, 17, 18, 33, 65
    for &op in &["rcl", "rcr"] {
        for &(wtag, dst) in &[("8", "al"), ("16", "ax"), ("32", "eax"), ("64", "rax")] {
            for &cnt in &[9u8, 17, 18, 33, 65] {
                for &cf in &[false, true] {
                    let mut st = clean_state();
                    st.set_gpr(reg::RAX, 0x8000_0000_dead_be81);
                    st.set_gpr(reg::RCX, cnt as u64);
                    if cf {
                        st.rflags |= RFLAGS_CF;
                    }
                    cases.push(X86TestCase::asm(
                        "corner",
                        format!("{op}_{wtag}_cnt{cnt}_cf{}", cf as u8),
                        format!("{op} {dst}, cl"),
                        st,
                    ));
                }
            }
        }
    }

    // 4. `bt`/`bts`/`btr`/`btc` on 16-bit and 32-bit memory operands with negative signed indices!
    for &op in &["bt", "bts", "btr", "btc"] {
        for &(wtag, ptr_ty, r, bit_val) in &[
            ("m16_neg", "word ptr", "bx", (-3i16 as u16) as u64),
            ("m16_neg20", "word ptr", "bx", (-20i16 as u16) as u64),
            ("m32_neg", "dword ptr", "ebx", (-33i32 as u32) as u64),
            ("m32_pos40", "dword ptr", "ebx", 40u64),
        ] {
            let mut st = clean_state();
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x40);
            st.set_gpr(reg::RBX, bit_val);
            cases.push(
                X86TestCase::asm(
                    "corner",
                    format!("{op}_{wtag}"),
                    format!("{op} {ptr_ty} [rsi], {r}"),
                    st,
                )
                .with_mem(X86_DATA_BASE + 0x30, vec![0xa5; 0x30]),
            );
        }
    }

    // 5. Non-LOCK `cmpxchg` and `xadd` (reg-reg and mem-reg) across 8/16/32/64-bit
    for &(tag, asm) in &[
        ("cmpxchg_r64_eq", "cmpxchg rbx, rcx"),
        ("cmpxchg_r64_neq", "cmpxchg rdx, rcx"),
        ("cmpxchg_r32_eq", "cmpxchg ebx, ecx"),
        ("cmpxchg_r32_neq", "cmpxchg edx, ecx"),
        ("cmpxchg_r8_eq", "cmpxchg bl, cl"),
        ("cmpxchg_m64_eq", "cmpxchg qword ptr [rsi], rcx"),
        ("xadd_r64", "xadd rbx, rcx"),
        ("xadd_r32", "xadd ebx, ecx"),
        ("xadd_r16", "xadd bx, cx"),
        ("xadd_r8", "xadd bl, cl"),
        ("xadd_m64", "xadd qword ptr [rsi], rcx"),
        ("xadd_self_r64", "xadd rax, rax"),
        ("xadd_self_r32", "xadd eax, eax"),
        ("xadd_mem_alias_rax", "xadd qword ptr [rax], rax"),
        ("lock_xadd_mem_alias_rax", "lock xadd qword ptr [rax], rax"),
        ("xadd_mem_alias_r32", "xadd dword ptr [rax], eax"),
    ] {
        let mut st = clean_state();
        let alias_addr = X86_DATA_BASE + 0x10;
        let rax_init = if tag.contains("alias") {
            alias_addr
        } else {
            0x1122_3344_5566_7788
        };
        st.set_gpr(reg::RAX, rax_init);
        st.set_gpr(reg::RBX, 0x1122_3344_5566_7788);
        st.set_gpr(reg::RCX, 0xdead_beef_cafe_babe);
        st.set_gpr(reg::RDX, 0x1122_3344_5566_7789);
        st.set_gpr(reg::RSI, alias_addr);
        cases.push(
            X86TestCase::asm("corner", tag, asm, st)
                .with_mem(alias_addr, 0x1122_3344_5566_7788u64.to_le_bytes().to_vec()),
        );
    }

    // 6. SSE scalar FP with memory operands & high XMM regs (xmm8..xmm15)
    for &(tag, asm) in &[
        ("addss_mem", "addss xmm8, dword ptr [rsi]"),
        ("subsd_mem", "subsd xmm9, qword ptr [rsi]"),
        ("mulss_mem", "mulss xmm10, dword ptr [rsi]"),
        ("divsd_mem", "divsd xmm11, qword ptr [rsi]"),
        ("sqrtss_mem", "sqrtss xmm12, dword ptr [rsi]"),
        ("ucomiss_mem", "ucomiss xmm8, dword ptr [rsi]"),
        ("ucomisd_mem", "ucomisd xmm9, qword ptr [rsi]"),
        ("cvtsi2ss_mem32", "cvtsi2ss xmm8, dword ptr [rsi]"),
        ("cvtsi2sd_mem64", "cvtsi2sd xmm9, qword ptr [rsi]"),
        ("cvttss2si_mem32", "cvttss2si r8d, dword ptr [rsi]"),
        ("cvttsd2si_mem64", "cvttsd2si r9, qword ptr [rsi]"),
        ("cvtss2sd_mem", "cvtss2sd xmm8, dword ptr [rsi]"),
        ("cvtsd2ss_mem", "cvtsd2ss xmm9, qword ptr [rsi]"),
    ] {
        let mut st = clean_state();
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        st.xmm[8] = 0xdead_beef_0000_0000_0000_0000_4040_0000u128; // 3.0f
        st.xmm[9] = 0xdead_beef_0000_0000_4008_0000_0000_0000u128; // 3.0d
        st.xmm[10] = 0x3fc0_0000u128; // 1.5f
        st.xmm[11] = 0x4010_0000_0000_0000u128; // 4.0d
        cases.push(
            X86TestCase::asm("corner", tag, asm, st)
                .with_mem(X86_DATA_BASE + 0x10, 0x4000_0000_3f80_0000u64.to_le_bytes().to_vec()),
        );
    }

    // 7. `movsx`/`movzx` from memory operands
    for &(tag, asm) in &[
        ("movzx_r64_m8", "movzx rax, byte ptr [rsi]"),
        ("movzx_r64_m16", "movzx rax, word ptr [rsi]"),
        ("movsx_r64_m8", "movsx rax, byte ptr [rsi]"),
        ("movsx_r64_m16", "movsx rax, word ptr [rsi]"),
        ("movsxd_r64_m32", "movsxd rax, dword ptr [rsi]"),
    ] {
        let mut st = filled_state(true);
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        cases.push(
            X86TestCase::asm("corner", tag, asm, st)
                .with_mem(X86_DATA_BASE + 0x10, 0x8001_8081u32.to_le_bytes().to_vec()),
        );
    }
}

/// Result of running the static x86-64 ELF differential test (`x86_diff_eval --run-elf` vs native host).
#[derive(Debug)]
pub struct ElfDiffResult {
    pub cases_run: usize,
    pub passed: usize,
    pub failures: Vec<String>,
}

/// Compile a real `-O2` static x86-64 `ET_EXEC` CLI binary (`upper_cli_x86_64.elf`) into a temporary
/// directory, execute it both natively on Linux x86-64 and under `x86_diff_eval --run-elf`, and
/// verify identical exit code, stdout, and stderr across multiple inputs.
pub fn run_static_elf_differential_test(repo_root: &Path, x86_diff_eval: &Path) -> Result<ElfDiffResult> {
    let tmp = tempfile::tempdir().context("create tempdir for static ELF test")?;
    let c_path = tmp.path().join("upper_cli.c");
    let elf_path = tmp.path().join("upper_cli_x86_64.elf");

    // Self-contained freestanding static ET_EXEC C program compiled at -O2 by GCC, exercising
    // real compiler-generated x86-64 GP + SSE2 code, stack frames, loops, read/write/exit_group.
    let c_src = r#"
typedef long ssize_t;
typedef unsigned long size_t;

static inline ssize_t sys_read(int fd, void *buf, size_t len) {
    ssize_t ret;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(0L), "D"((long)fd), "S"(buf), "d"(len)
        : "rcx", "r11", "memory");
    return ret;
}

static inline ssize_t sys_write(int fd, const void *buf, size_t len) {
    ssize_t ret;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(1L), "D"((long)fd), "S"(buf), "d"(len)
        : "rcx", "r11", "memory");
    return ret;
}

static inline __attribute__((noreturn)) void sys_exit_group(int code) {
    __asm__ volatile ("syscall"
        :
        : "a"(231L), "D"((long)code)
        : "rcx", "r11", "memory");
    __builtin_unreachable();
}

static void write_u32_hex(int fd, unsigned int v) {
    static const char hex[16] = "0123456789abcdef";
    char out[9];
    for (int i = 7; i >= 0; --i) {
        out[i] = hex[v & 0xfu];
        v >>= 4;
    }
    out[8] = '\n';
    (void)sys_write(fd, out, 9);
}

void _start(void) {
    unsigned char buf[128];
    unsigned int cksum = 0x12345678u;
    size_t total = 0;
    for (;;) {
        ssize_t n = sys_read(0, buf, sizeof(buf));
        if (n <= 0) break;
        for (ssize_t i = 0; i < n; ++i) {
            unsigned char c = buf[i];
            if (c >= 'a' && c <= 'z') c = (unsigned char)(c - ('a' - 'A'));
            buf[i] = c;
            cksum = (cksum * 33u) ^ (unsigned int)c;
        }
        (void)sys_write(1, buf, (size_t)n);
        total += (size_t)n;
    }
    write_u32_hex(2, cksum);
    sys_exit_group(total == 0 ? 7 : 0);
}
"#;
    fs::write(&c_path, c_src).context("write upper_cli.c")?;

    let cc_out = Command::new("gcc")
        .args([
            "-O2",
            "-mno-avx",
            "-mno-sse3",
            "-nostdlib",
            "-static",
            "-no-pie",
            "-fno-stack-protector",
            "-o",
        ])
        .arg(&elf_path)
        .arg(&c_path)
        .output()
        .context("invoke gcc to build upper_cli_x86_64.elf")?;
    if !cc_out.status.success() {
        bail!(
            "gcc failed building upper_cli_x86_64.elf:\n{}",
            String::from_utf8_lossy(&cc_out.stderr)
        );
    }

    // Also test any checked-in `upper_cli_x86_64.elf` if one exists in the repo.
    let mut elfs_to_test: Vec<(String, PathBuf, Vec<(&str, &str)>)> = vec![(
        "upper_cli_x86_64.elf".to_string(),
        elf_path,
        vec![
            ("mixed_ascii", "Hello, x86-64 world! 0123456789 xyz.\n"),
            ("empty_nonzero_exit", ""),
            ("multiline", "abc\ndef\nGHI_jkl_123!\n"),
        ],
    )];
    let maybe_checked_in = repo_root.join("CaseStudies/UpperCli/Implementation/upper_cli_x86_64.elf");
    if maybe_checked_in.is_file() {
        elfs_to_test.push((
            "repo_static_musl_x86_64.elf".to_string(),
            maybe_checked_in,
            vec![
                ("basic", "hello x86-64\n"),
                ("empty", ""),
                ("mixed_ascii", "Hello, x86-64 World! 0123456789 xyz.\n"),
            ],
        ));
    }

    let mut res = ElfDiffResult {
        cases_run: 0,
        passed: 0,
        failures: Vec::new(),
    };

    for (elf_label, bin, inputs) in elfs_to_test {
        for (in_label, stdin_text) in inputs {
            res.cases_run += 1;
            // 1. Run natively on host x86-64 Linux.
            let mut nat_cmd = Command::new(&bin)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .with_context(|| format!("spawn native {}", bin.display()))?;
            if let Some(mut s) = nat_cmd.stdin.take() {
                s.write_all(stdin_text.as_bytes())?;
            }
            let nat_out = nat_cmd.wait_with_output()?;
            let nat_code = nat_out.status.code().unwrap_or(-1);
            let nat_stdout = String::from_utf8_lossy(&nat_out.stdout).to_string();
            let nat_stderr = String::from_utf8_lossy(&nat_out.stderr).to_string();

            // 2. Run under Lean `x86_diff_eval --run-elf`.
            let lean_out = Command::new(x86_diff_eval)
                .arg("--run-elf")
                .arg(&bin)
                .arg("--stdin")
                .arg(stdin_text)
                .arg("--max-steps")
                .arg("500000")
                .output()
                .with_context(|| format!("invoke {} --run-elf", x86_diff_eval.display()))?;
            let lean_code = lean_out.status.code().unwrap_or(-1);
            let lean_raw = String::from_utf8_lossy(&lean_out.stdout).to_string();
            let (lean_stdout, lean_stderr) = parse_run_elf_output(&lean_raw);

            if nat_code == lean_code && nat_stdout == lean_stdout && nat_stderr == lean_stderr {
                res.passed += 1;
            } else {
                res.failures.push(format!(
                    "{elf_label}[{in_label}]: exit native={nat_code} lean={lean_code} | \
                     stdout native={nat_stdout:?} lean={lean_stdout:?} | \
                     stderr native={nat_stderr:?} lean={lean_stderr:?}\n  raw lean output:\n{lean_raw}"
                ));
            }
        }
    }

    Ok(res)
}

/// Parse `stdout:` and `stderr:` sections emitted by `x86_diff_eval --run-elf`.
pub(crate) fn parse_run_elf_output(raw: &str) -> (String, String) {
    let mut stdout = String::new();
    let mut stderr = String::new();
    enum Section {
        Header,
        Stdout,
        Stderr,
    }
    let mut sec = Section::Header;
    for line in raw.lines() {
        match sec {
            Section::Header => {
                if line == "stdout:" {
                    sec = Section::Stdout;
                } else if line == "stdout: <empty>" {
                    // stays empty
                } else if line == "stderr:" {
                    sec = Section::Stderr;
                }
            }
            Section::Stdout => {
                if line == "stderr:" {
                    sec = Section::Stderr;
                } else {
                    stdout.push_str(line);
                    stdout.push('\n');
                }
            }
            Section::Stderr => {
                stderr.push_str(line);
                stderr.push('\n');
            }
        }
    }
    (stdout, stderr)
}

/// Convenience helper: run the full structured x86-64 differential suite and ELF test.
pub fn run_full_x86_suite(
    repo_root: &Path,
    x86_diff_eval_override: Option<&Path>,
    filter: Option<&str>,
) -> Result<(X86DiffReport, ElfDiffResult)> {
    let bin = ensure_x86_diff_eval_bin(repo_root, x86_diff_eval_override)?;
    let asm = X86Assembler::discover()?;
    let mut lean = LeanX86Oracle::spawn(&bin).map_err(|e| anyhow!(e))?;
    let mut native = NativeX86Oracle::new().map_err(|e| anyhow!(e))?;
    let mut unicorn = UnicornX86Oracle::new().map_err(|e| anyhow!(e))?;

    let cases = build_x86_suite();
    let suite_report = run_x86_cases(&cases, &asm, &mut lean, &mut native, &mut unicorn, filter)?;
    let elf_report = if filter.is_none() {
        run_static_elf_differential_test(repo_root, &bin)?
    } else {
        ElfDiffResult {
            cases_run: 0,
            passed: 0,
            failures: Vec::new(),
        }
    };
    Ok((suite_report, elf_report))
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;

    #[test]
    fn test_x86_3way_differential_suite_and_elf() {
        let repo_root = crate::default_repo_root();
        let (report, elf) = run_full_x86_suite(&repo_root, None, None)
            .expect("x86 3-way differential suite execution");
        if !report.mismatches.is_empty() {
            let mut msg = format!(
                "{} / {} x86-64 differential suite mismatches:\n",
                report.mismatches.len(),
                report.total_cases
            );
            for m in report.mismatches.iter().take(20) {
                msg.push_str(&format!(
                    "  [{}] {} | asm=`{}` bytes={:02x?}\n    native={} lean={} unicorn={}\n    diffs={:?}\n",
                    m.family, m.case_name, m.asm, m.bytes, m.native_outcome, m.lean_outcome, m.unicorn_outcome, m.diffs
                ));
            }
            panic!("{msg}");
        }
        assert!(
            elf.failures.is_empty(),
            "static ELF differential failures:\n{}",
            elf.failures.join("\n")
        );
        assert!(report.total_cases >= 500, "expected >= 500 structured cases");
        assert!(elf.cases_run >= 3, "expected >= 3 ELF test cases");
    }

    #[test]
    fn test_x86_fail_closed_soundness_guards() {
        let repo_root = crate::default_repo_root();
        let bin = ensure_x86_diff_eval_bin(&repo_root, None).expect("x86_diff_eval bin");
        let mut lean = LeanX86Oracle::spawn(&bin).expect("spawn LeanX86Oracle");
        let asm = X86Assembler::discover().expect("discover llvm-mc");

        // 1. Decoder fail-closed: string ops with 0x67 (addr32) or 0x64/0x65 (fs:/gs:) return unmodeled,
        // and legacy null segment overrides (2E/3E/26/36) after FS/GS (64/65) fail closed because
        // Intel (cancels FS/GS) and AMD (keeps FS/GS) silicon diverge.
        for &(label, bytes) in &[
            ("addr32_rep_movsb", &[0x67u8, 0xf3, 0xa4][..]),
            ("addr32_stosq", &[0x67u8, 0x48, 0xab][..]),
            ("addr32_cmpsb", &[0x67u8, 0xa6][..]),
            ("addr32_scasb", &[0x67u8, 0xae][..]),
            ("fs_movsb", &[0x64u8, 0xa4][..]),
            ("gs_rep_stosb", &[0x65u8, 0xf3, 0xaa][..]),
            ("fs_cmpsb", &[0x64u8, 0xa6][..]),
            ("gs_scasb", &[0x65u8, 0xae][..]),
            ("fs_then_cs_mov", &[0x64u8, 0x2e, 0x48, 0x8b, 0x06][..]),
            ("fs_then_ds_mov", &[0x64u8, 0x3e, 0x48, 0x8b, 0x06][..]),
            ("fs_then_es_mov", &[0x64u8, 0x26, 0x48, 0x8b, 0x06][..]),
            ("fs_then_ss_mov", &[0x64u8, 0x36, 0x48, 0x8b, 0x06][..]),
            ("gs_then_cs_mov", &[0x65u8, 0x2e, 0x48, 0x8b, 0x06][..]),
            ("gs_then_ds_mov", &[0x65u8, 0x3e, 0x48, 0x8b, 0x06][..]),
            ("gs_then_es_mov", &[0x65u8, 0x26, 0x48, 0x8b, 0x06][..]),
            ("gs_then_ss_mov", &[0x65u8, 0x36, 0x48, 0x8b, 0x06][..]),
            // Conflicting Group-1 repeat prefixes (F2 + F3 together) are reserved/undefined
            // across Intel SDM Vol. 2A §2.1.1 and AMD APM Vol. 3 §1.2.1 -> fail closed.
            ("ambiguous_f2_f3_addsd", &[0xf2u8, 0xf3, 0x0f, 0x58, 0xc1][..]),
            ("ambiguous_f3_f2_addss", &[0xf3u8, 0xf2, 0x0f, 0x58, 0xc1][..]),
            ("ambiguous_f2_f3_movss", &[0xf2u8, 0xf3, 0x0f, 0x10, 0xc1][..]),
            ("ambiguous_f2_f3_cmpsb", &[0xf2u8, 0xf3, 0xa6][..]),
        ] {
            let decoded = lean.decode(bytes).expect("decode RPC");
            assert!(
                decoded.is_none(),
                "expected {label} ({bytes:02x?}) to fail closed (unmodeled), got {decoded:?}"
            );
        }

        // 1b. Privileged `HLT` (0xF4) at CPL=3 must fault `#GP(0)` rather than cleanly halting.
        {
            let hlt_case = X86TestCase::bytes("soundness", "hlt_cpl3_gp", vec![0xf4], clean_state());
            let inp = build_test_input(&hlt_case, vec![0xf4]);
            let out = lean.run(&inp);
            assert!(
                matches!(out, X86Outcome::Fault(X86FaultKind::Other)),
                "expected HLT (0xF4) at CPL=3 to fault Fault(Other/#GP), got {out:?}"
            );
        }

        // 2. Evaluator fail-closed: `ldmxcsr` rejects FTZ (0x8000), DAZ (0x0040), unmasked #XM, and reserved bits.
        let ldmxcsr_bytes = asm
            .assemble_batch(&["ldmxcsr dword ptr [rsi]".to_string()])
            .expect("assemble ldmxcsr")
            .pop()
            .unwrap();
        for &(label, mxcsr_val, expect_ok) in &[
            ("valid_default", MXCSR_DEFAULT, true),
            ("valid_rtz_status", MXCSR_DEFAULT | 0x603f, true),
            ("reject_ftz", MXCSR_DEFAULT | 0x8000, false),
            ("reject_daz", MXCSR_DEFAULT | 0x0040, false),
            ("reject_unmasked_ie", MXCSR_DEFAULT & !0x0080, false),
            ("reject_reserved", MXCSR_DEFAULT | 0x0001_0000, false),
        ] {
            let mut st = clean_state();
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            let case = X86TestCase::bytes("soundness", label, ldmxcsr_bytes.clone(), st)
                .with_mem(X86_DATA_BASE + 0x10, mxcsr_val.to_le_bytes().to_vec());
            let inp = build_test_input(&case, ldmxcsr_bytes.clone());
            let out = lean.run(&inp);
            if expect_ok {
                assert!(
                    matches!(out, X86Outcome::Ok(_)),
                    "expected {label} (0x{mxcsr_val:08x}) to succeed, got {out:?}"
                );
            } else {
                assert!(
                    matches!(out, X86Outcome::Fault(_)),
                    "expected {label} (0x{mxcsr_val:08x}) to fail closed with Fault, got {out:?}"
                );
            }
        }

        // 3. Evaluator fail-closed: 16-bit memory `SHLD`/`SHRD` with `count > 16` must fault
        // (undefined memory writes cannot be represented in `undefGpr`), while `count <= 16` succeeds.
        let shld_shrd_snips = vec![
            "shld word ptr [rsi], bx, 16".to_string(),
            "shld word ptr [rsi], bx, 17".to_string(),
            "shld word ptr [rsi], bx, cl".to_string(),
            "shrd word ptr [rsi], bx, 16".to_string(),
            "shrd word ptr [rsi], bx, 19".to_string(),
            "shrd word ptr [rsi], bx, cl".to_string(),
        ];
        let shld_shrd_bytes = asm
            .assemble_batch(&shld_shrd_snips)
            .expect("assemble 16-bit memory shld/shrd");
        for &(label, idx, cl_val, expect_ok) in &[
            ("shld_m16_imm16_ok", 0usize, 0u64, true),
            ("shld_m16_imm17_fault", 1, 0, false),
            ("shld_m16_cl17_fault", 2, 17, false),
            ("shrd_m16_imm16_ok", 3, 0, true),
            ("shrd_m16_imm19_fault", 4, 0, false),
            ("shrd_m16_cl31_fault", 5, 31, false),
        ] {
            let mut st = clean_state();
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            st.set_gpr(reg::RBX, 0xabcd);
            st.set_gpr(reg::RCX, cl_val);
            let bs = shld_shrd_bytes[idx].clone();
            let case = X86TestCase::bytes("soundness", label, bs.clone(), st)
                .with_mem(X86_DATA_BASE + 0x10, 0x1234u16.to_le_bytes().to_vec());
            let inp = build_test_input(&case, bs);
            let out = lean.run(&inp);
            if expect_ok {
                assert!(
                    matches!(out, X86Outcome::Ok(_)),
                    "expected {label} to succeed, got {out:?}"
                );
            } else {
                assert!(
                    matches!(out, X86Outcome::Fault(_)),
                    "expected {label} to fail closed with Fault, got {out:?}"
                );
            }
        }
    }

    #[test]
    fn test_x86_arch_prctl_and_va_limit_elf() {
        // Compile a tiny freestanding static ELF testing:
        //  - arch_prctl(0xdeadbeef_00001002, &tls_slot) -> succeeds (code truncated to 32-bit ARCH_SET_FS!)
        //  - arch_prctl(ARCH_SET_FS, 0x7ffffffff000) -> returns -EPERM (-1) at TASK_SIZE_MAX guard page!
        let repo_root = crate::default_repo_root();
        let bin = ensure_x86_diff_eval_bin(&repo_root, None).expect("x86_diff_eval bin");
        let tmp = tempfile::tempdir().expect("tempdir");
        let c_path = tmp.path().join("prctl_test.c");
        let elf_path = tmp.path().join("prctl_test.elf");
        let c_src = r#"
static inline long sys2(long nr, long a0, long a1) {
    long ret;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0), "S"(a1)
        : "rcx", "r11", "memory");
    return ret;
}
static inline __attribute__((noreturn)) void sys_exit(long code) {
    __asm__ volatile ("syscall" : : "a"(231L), "D"(code) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
static unsigned long tls_area[4] = { 0, 0, 0x1122334455667788UL, 0 };
void _start(void) {
    // 1. High 32 bits of `code` are non-zero; Linux `int code` truncates to 0x1002 (ARCH_SET_FS).
    long r1 = sys2(158L, (long)0xdeadbeef00001002UL, (long)tls_area);
    if (r1 != 0) sys_exit(10);
    unsigned long v;
    __asm__ volatile ("mov %%fs:16, %0" : "=r"(v));
    if (v != 0x1122334455667788UL) sys_exit(11);
    // 2. 0x7ffffffff000 (TASK_SIZE_MAX guard page) must return -EPERM (-1).
    long r2 = sys2(158L, 0x1002L, (long)0x7ffffffff000UL);
    if (r2 != -1L) sys_exit(12);
    sys_exit(0);
}
"#;
        fs::write(&c_path, c_src).expect("write prctl_test.c");
        let cc = Command::new("gcc")
            .args(["-O2", "-nostdlib", "-static", "-no-pie", "-fno-stack-protector", "-o"])
            .arg(&elf_path)
            .arg(&c_path)
            .output()
            .expect("gcc prctl_test");
        assert!(
            cc.status.success(),
            "gcc failed: {}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let nat = Command::new(&elf_path).output().expect("run native prctl_test");
        assert_eq!(nat.status.code(), Some(0), "native prctl_test failed");
        let lean = Command::new(&bin)
            .args(["--run-elf"])
            .arg(&elf_path)
            .output()
            .expect("run lean prctl_test");
        assert_eq!(
            lean.status.code(),
            Some(0),
            "lean prctl_test failed:\n{}",
            String::from_utf8_lossy(&lean.stdout)
        );
    }

    /// Assert exact `(undef_flags_mask, undef_gpr_mask, undef_gpr_hi32_mask)` returned by
    /// `LeanX86Oracle` across shifts, rotates, `SHLD`/`SHRD`, `MUL`/`IMUL`/`DIV`/`IDIV`,
    /// `BT*`, `BSF`/`BSR`, `TZCNT`/`LZCNT`/`POPCNT`, `BMI1`/`BMI2`, and `CMPXCHG`.
    #[test]
    fn test_x86_exact_undef_masks() {
        let repo_root = crate::default_repo_root();
        let bin = ensure_x86_diff_eval_bin(&repo_root, None).expect("x86_diff_eval bin");
        let mut lean = LeanX86Oracle::spawn(&bin).expect("spawn LeanX86Oracle");
        let asm = X86Assembler::discover().expect("discover llvm-mc");

        const MUL_UNDEF: u64 = RFLAGS_SF | RFLAGS_ZF | RFLAGS_AF | RFLAGS_PF;
        const BT_UNDEF: u64 = RFLAGS_OF | RFLAGS_SF | RFLAGS_AF | RFLAGS_PF;
        const BSF_UNDEF: u64 = RFLAGS_CF | RFLAGS_OF | RFLAGS_SF | RFLAGS_AF | RFLAGS_PF;
        const BMI_AF_PF: u64 = RFLAGS_AF | RFLAGS_PF;
        const BEXTR_UNDEF: u64 = RFLAGS_AF | RFLAGS_SF | RFLAGS_PF;

        struct MaskCase {
            name: &'static str,
            asm: &'static str,
            rax: u64,
            rbx: u64,
            rcx: u64,
            rdx: u64,
            mem_u32: Option<u32>,
            exp_flags: u64,
            exp_gpr: u16,
            exp_gpr_hi32: u16,
        }

        let cases: &[MaskCase] = &[
            // Shifts: cnt=0, 1, 2, >=w
            MaskCase { name: "shl64_0", asm: "shl rax, 0", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shr32_0", asm: "shr eax, 0", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shl64_1", asm: "shl rax, 1", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_AF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shr32_1", asm: "shr eax, 1", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_AF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "sar32_1", asm: "sar eax, 1", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_AF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shl64_2", asm: "shl rax, 2", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_AF | RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shr32_2", asm: "shr eax, 2", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_AF | RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "sar32_2", asm: "sar eax, 2", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_AF | RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shl8_8_gew", asm: "shl al, 8", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_CF | RFLAGS_AF | RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shr16_16_gew", asm: "shr ax, 16", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_CF | RFLAGS_AF | RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "sar8_8_gew", asm: "sar al, 8", rax: 0x80, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_AF | RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            // Rotates: ROL/ROR/RCL/RCR cnt=0, 1, 2
            MaskCase { name: "rol32_0", asm: "rol eax, 0", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "ror64_0", asm: "ror rax, 0", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "rcl32_0", asm: "rcl eax, 0", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "rcr64_0", asm: "rcr rax, 0", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "rol32_1", asm: "rol eax, 1", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "ror64_1", asm: "ror rax, 1", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "rcl32_1", asm: "rcl eax, 1", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "rcr64_1", asm: "rcr rax, 1", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "rol32_2", asm: "rol eax, 2", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "ror64_2", asm: "ror rax, 2", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "rcl32_2", asm: "rcl eax, 2", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "rcr64_2", asm: "rcr rax, 2", rax: 0x1234, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            // SHLD / SHRD: cnt=0, 1, 2, 17 (16-bit reg > width)
            MaskCase { name: "shld32_0", asm: "shld eax, ebx, 0", rax: 0x1234, rbx: 0x5678, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shrd64_0", asm: "shrd rax, rbx, 0", rax: 0x1234, rbx: 0x5678, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shld32_1", asm: "shld eax, ebx, 1", rax: 0x1234, rbx: 0x5678, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_AF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shrd64_1", asm: "shrd rax, rbx, 1", rax: 0x1234, rbx: 0x5678, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_AF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shld32_2", asm: "shld eax, ebx, 2", rax: 0x1234, rbx: 0x5678, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_AF | RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shrd64_2", asm: "shrd rax, rbx, 2", rax: 0x1234, rbx: 0x5678, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_AF | RFLAGS_OF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "shld16_17_reg", asm: "shld ax, bx, 17", rax: 0x1234, rbx: 0x5678, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_STATUS_MASK, exp_gpr: 1u16 << reg::RAX, exp_gpr_hi32: 0 },
            MaskCase { name: "shrd16_17_reg", asm: "shrd ax, bx, 17", rax: 0x1234, rbx: 0x5678, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_STATUS_MASK, exp_gpr: 1u16 << reg::RAX, exp_gpr_hi32: 0 },
            // MUL / IMUL / DIV / IDIV
            MaskCase { name: "mul64", asm: "mul rbx", rax: 7, rbx: 9, rcx: 0, rdx: 0, mem_u32: None, exp_flags: MUL_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "imul64_1op", asm: "imul rbx", rax: 7, rbx: 9, rcx: 0, rdx: 0, mem_u32: None, exp_flags: MUL_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "imul64_2op", asm: "imul rax, rbx", rax: 7, rbx: 9, rcx: 0, rdx: 0, mem_u32: None, exp_flags: MUL_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "imul64_3op", asm: "imul rax, rbx, 3", rax: 7, rbx: 9, rcx: 0, rdx: 0, mem_u32: None, exp_flags: MUL_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "div64", asm: "div rbx", rax: 100, rbx: 7, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_STATUS_MASK, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "idiv64", asm: "idiv rbx", rax: 100, rbx: 7, rcx: 0, rdx: 0, mem_u32: None, exp_flags: RFLAGS_STATUS_MASK, exp_gpr: 0, exp_gpr_hi32: 0 },
            // BT / BTS / BTR / BTC
            MaskCase { name: "bt64", asm: "bt rax, rbx", rax: 0xaa55, rbx: 3, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BT_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "bts64", asm: "bts rax, 3", rax: 0xaa55, rbx: 3, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BT_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "btr64", asm: "btr rax, 3", rax: 0xaa55, rbx: 3, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BT_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "btc64", asm: "btc rax, 3", rax: 0xaa55, rbx: 3, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BT_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            // BSF / BSR (16/32/64 src=0 vs nonzero)
            MaskCase { name: "bsf16_zero", asm: "bsf ax, bx", rax: 0xdead_beef_1111_2222, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BSF_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "bsf16_nz", asm: "bsf ax, bx", rax: 0xdead_beef_1111_2222, rbx: 0x10, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BSF_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "bsf32_zero", asm: "bsf eax, ebx", rax: 0xdead_beef_1111_2222, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BSF_UNDEF, exp_gpr: 0, exp_gpr_hi32: 1u16 << reg::RAX },
            MaskCase { name: "bsf32_nz", asm: "bsf eax, ebx", rax: 0xdead_beef_1111_2222, rbx: 0x10, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BSF_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "bsr32_zero", asm: "bsr eax, ebx", rax: 0xdead_beef_1111_2222, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BSF_UNDEF, exp_gpr: 0, exp_gpr_hi32: 1u16 << reg::RAX },
            MaskCase { name: "bsr32_nz", asm: "bsr eax, ebx", rax: 0xdead_beef_1111_2222, rbx: 0x10, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BSF_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "bsf64_zero", asm: "bsf rax, rbx", rax: 0xdead_beef_1111_2222, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BSF_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "bsr64_zero", asm: "bsr rax, rbx", rax: 0xdead_beef_1111_2222, rbx: 0, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BSF_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            // TZCNT / LZCNT / POPCNT
            MaskCase { name: "tzcnt64", asm: "tzcnt rax, rbx", rax: 0, rbx: 0x80, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BT_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "lzcnt32", asm: "lzcnt eax, ebx", rax: 0, rbx: 0x80, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BT_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "popcnt64", asm: "popcnt rax, rbx", rax: 0, rbx: 0x55aa, rcx: 0, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            // BMI1 / BMI2
            MaskCase { name: "andn64", asm: "andn rax, rbx, rcx", rax: 0, rbx: 0x0f, rcx: 0xff, rdx: 0, mem_u32: None, exp_flags: BMI_AF_PF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "bextr64", asm: "bextr rax, rbx, rcx", rax: 0, rbx: 0x1234, rcx: 0x0804, rdx: 0, mem_u32: None, exp_flags: BEXTR_UNDEF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "blsi64", asm: "blsi rax, rbx", rax: 0, rbx: 0x1230, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BMI_AF_PF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "blsmsk64", asm: "blsmsk rax, rbx", rax: 0, rbx: 0x1230, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BMI_AF_PF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "blsr64", asm: "blsr rax, rbx", rax: 0, rbx: 0x1230, rcx: 0, rdx: 0, mem_u32: None, exp_flags: BMI_AF_PF, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "bzhi64", asm: "bzhi rax, rbx, rcx", rax: 0, rbx: 0xffff, rcx: 8, rdx: 0, mem_u32: None, exp_flags: BMI_AF_PF, exp_gpr: 0, exp_gpr_hi32: 0 },
            // CMPXCHG (32-bit reg mismatch vs match, 64-bit reg mismatch, 32-bit mem mismatch)
            MaskCase { name: "cmpxchg32_reg_mismatch", asm: "cmpxchg ebx, ecx", rax: 0x1111_1111, rbx: 0xdead_beef_2222_2222, rcx: 0x3333_3333, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 1u16 << reg::RBX },
            MaskCase { name: "cmpxchg32_reg_match", asm: "cmpxchg ebx, ecx", rax: 0x2222_2222, rbx: 0xdead_beef_2222_2222, rcx: 0x3333_3333, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "cmpxchg64_reg_mismatch", asm: "cmpxchg rbx, rcx", rax: 0x1111, rbx: 0x2222, rcx: 0x3333, rdx: 0, mem_u32: None, exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
            MaskCase { name: "cmpxchg32_mem_mismatch", asm: "cmpxchg dword ptr [rsi], ecx", rax: 0x1111_1111, rbx: 0, rcx: 0x3333_3333, rdx: 0, mem_u32: Some(0x2222_2222), exp_flags: 0, exp_gpr: 0, exp_gpr_hi32: 0 },
        ];

        let snips: Vec<String> = cases.iter().map(|c| c.asm.to_string()).collect();
        let assembled = asm.assemble_batch(&snips).expect("assemble undef mask cases");
        let inputs: Vec<X86TestInput> = cases
            .iter()
            .zip(assembled.iter())
            .map(|(c, bytes)| {
                let mut st = clean_state();
                st.set_gpr(reg::RAX, c.rax);
                st.set_gpr(reg::RBX, c.rbx);
                st.set_gpr(reg::RCX, c.rcx);
                st.set_gpr(reg::RDX, c.rdx);
                st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
                let mut tc = X86TestCase::bytes("undef_masks", c.name, bytes.clone(), st)
                    .with_cpu_profile("x86_64_v3_crypto");
                if let Some(mval) = c.mem_u32 {
                    tc = tc.with_mem(X86_DATA_BASE + 0x10, mval.to_le_bytes().to_vec());
                }
                build_test_input(&tc, bytes.clone())
            })
            .collect();

        let outs = lean.run_batch(&inputs);
        for (c, out) in cases.iter().zip(outs.iter()) {
            match out {
                X86Outcome::Ok(step) => {
                    assert_eq!(
                        step.undef_flags_mask, c.exp_flags,
                        "{} (`{}`): undef_flags_mask mismatch (got 0x{:x}, expected 0x{:x})",
                        c.name, c.asm, step.undef_flags_mask, c.exp_flags
                    );
                    assert_eq!(
                        step.undef_gpr_mask, c.exp_gpr,
                        "{} (`{}`): undef_gpr_mask mismatch (got 0x{:x}, expected 0x{:x})",
                        c.name, c.asm, step.undef_gpr_mask, c.exp_gpr
                    );
                    assert_eq!(
                        step.undef_gpr_hi32_mask, c.exp_gpr_hi32,
                        "{} (`{}`): undef_gpr_hi32_mask mismatch (got 0x{:x}, expected 0x{:x})",
                        c.name, c.asm, step.undef_gpr_hi32_mask, c.exp_gpr_hi32
                    );
                }
                other => panic!(
                    "{} (`{}`): expected Ok, got {}",
                    c.name,
                    c.asm,
                    other.summary()
                ),
            }
        }
    }

    /// Regression guards for:
    /// 1. Fail-closed FP evaluation when `MXCSR` has `DAZ=1` (`0x1FC0`), `FTZ=1` (`0x9F80`), or
    ///    any unmasked `#XM` exception bit (`0x1F00`, `0x1E80`) across scalar SSE, packed SSE,
    ///    VEX FP, FMA3, and F16C instructions.
    /// 2. `STMXCSR` masking reserved bits `[31:16]` to `0`.
    /// 3. `VCVT[T]S{S,D}2SI` rejecting `VEX.L = 1` at decode time (`Unmodeled` / `decode == None`).
    #[test]
    fn test_x86_fp_mxcsr_fail_closed_and_stmxcsr_guards() {
        let repo_root = crate::default_repo_root();
        let bin = ensure_x86_diff_eval_bin(&repo_root, None).expect("x86_diff_eval bin");
        let mut lean = LeanX86Oracle::spawn(&bin).expect("spawn LeanX86Oracle");
        let asm = X86Assembler::discover().expect("discover llvm-mc");

        // 1. Fail-closed MXCSR modes across all 5 FP families.
        let fp_probes: &[(&str, &str)] = &[
            ("sse_addss", "addss xmm0, xmm1"),
            ("sse_addsd", "addsd xmm0, xmm1"),
            ("sse_ucomiss", "ucomiss xmm0, xmm1"),
            ("sse_cvtss2si", "cvtss2si eax, xmm1"),
            ("sse_cvtsi2sd", "cvtsi2sd xmm0, eax"),
            ("sse_cvtsd2ss", "cvtsd2ss xmm0, xmm1"),
            ("packed_addps", "addps xmm0, xmm1"),
            ("packed_mulpd", "mulpd xmm0, xmm1"),
            ("packed_cmpps", "cmpps xmm0, xmm1, 0"),
            ("packed_roundss", "roundss xmm0, xmm1, 0"),
            ("packed_cvtps2dq", "cvtps2dq xmm0, xmm1"),
            ("vex_vaddss", "vaddss xmm0, xmm1, xmm2"),
            ("vex_vmulpd256", "vmulpd ymm0, ymm1, ymm2"),
            ("vex_vcvtss2si", "vcvtss2si eax, xmm1"),
            ("vex_vroundpd256", "vroundpd ymm0, ymm1, 0"),
            ("fma3_vfmadd213ss", "vfmadd213ss xmm0, xmm1, xmm2"),
            ("fma3_vfmadd213pd256", "vfmadd213pd ymm0, ymm1, ymm2"),
            ("f16c_vcvtph2ps", "vcvtph2ps xmm0, xmm1"),
            ("f16c_vcvtps2ph", "vcvtps2ph xmm0, xmm1, 0"),
        ];
        let snips: Vec<String> = fp_probes.iter().map(|&(_, s)| s.to_string()).collect();
        let assembled = asm.assemble_batch(&snips).expect("assemble FP MXCSR probes");

        let bad_mxcsrs: &[(&str, u32)] = &[
            ("daz", 0x1fc0),
            ("ftz", 0x9f80),
            ("unmasked_im", 0x1f00),
            ("unmasked_dm", 0x1e80),
        ];
        for (i, &(op_tag, op_asm)) in fp_probes.iter().enumerate() {
            for &(mtag, mxcsr) in bad_mxcsrs {
                let mut st = clean_state();
                st.mxcsr = mxcsr;
                st.xmm[0] = 0x3f80_0000u128;
                st.xmm[1] = 0x3f80_0000u128;
                st.xmm[2] = 0x3f80_0000u128;
                let tc = X86TestCase::bytes(
                    "mxcsr_fail_closed",
                    format!("{op_tag}_{mtag}"),
                    assembled[i].clone(),
                    st,
                )
                .with_cpu_profile("x86_64_v3_crypto");
                let inp = build_test_input(&tc, assembled[i].clone());
                let full_out = lean.run_full(&crate::x86_lean::X86FullTestInput::from_input(inp));
                match full_out {
                    crate::x86_lean::X86FullOutcome::Fault(X86FaultKind::Other, ref msg)
                        if msg.contains("unmodeled MXCSR mode") => {}
                    other => panic!(
                        "expected Fault(Other, 'unmodeled MXCSR mode...') for {op_tag} (`{op_asm}`) with {mtag} (0x{mxcsr:04x}), got {}",
                        other.summary()
                    ),
                }
            }
        }

        // 2. STMXCSR masks reserved bits [31:16] to 0.
        let stmxcsr_bytes = asm
            .assemble_batch(&["stmxcsr dword ptr [rsi]".to_string()])
            .expect("assemble stmxcsr")
            .pop()
            .unwrap();
        let mut st_mx = clean_state();
        st_mx.set_gpr(reg::RSI, X86_DATA_BASE + 0x20);
        st_mx.mxcsr = 0xdead_1f85;
        let tc_mx = X86TestCase::bytes("stmxcsr_mask", "stmxcsr_reserved_zero", stmxcsr_bytes.clone(), st_mx)
            .with_mem(X86_DATA_BASE + 0x20, vec![0xff; 4]);
        let inp_mx = build_test_input(&tc_mx, stmxcsr_bytes);
        match lean.run(&inp_mx) {
            X86Outcome::Ok(step) => {
                let stored_bytes = step
                    .state
                    .mem_bytes(X86_DATA_BASE + 0x20, 4)
                    .expect("watched stmxcsr bytes");
                let stored = u32::from_le_bytes(stored_bytes.try_into().unwrap());
                assert_eq!(
                    stored, 0x0000_1f85,
                    "STMXCSR must mask reserved bits [31:16] to 0 (got 0x{stored:08x})"
                );
            }
            other => panic!("expected Ok on STMXCSR, got {}", other.summary()),
        }

        // 3. VCVT[T]S{S,D}2SI with VEX.L=1 must be rejected at decode time (`Unmodeled`).
        let vex_l1_cvt: &[(&str, &[u8])] = &[
            ("vcvttss2si_vex2_l1_w0", &[0xc5, 0xfe, 0x2c, 0xc1]),
            ("vcvttss2si_vex3_l1_w1", &[0xc4, 0xe1, 0xfe, 0x2c, 0xc1]),
            ("vcvttsd2si_vex2_l1_w0", &[0xc5, 0xff, 0x2c, 0xc1]),
            ("vcvttsd2si_vex3_l1_w1", &[0xc4, 0xe1, 0xff, 0x2c, 0xc1]),
            ("vcvtss2si_vex2_l1_w0", &[0xc5, 0xfe, 0x2d, 0xc1]),
            ("vcvtss2si_vex3_l1_w1", &[0xc4, 0xe1, 0xfe, 0x2d, 0xc1]),
            ("vcvtsd2si_vex2_l1_w0", &[0xc5, 0xff, 0x2d, 0xc1]),
            ("vcvtsd2si_vex3_l1_w1", &[0xc4, 0xe1, 0xff, 0x2d, 0xc1]),
        ];
        for &(tag, raw) in vex_l1_cvt {
            let dec = lean.decode(raw).expect("decode RPC");
            assert!(
                dec.is_none(),
                "expected {tag} ({raw:02x?}) to fail closed at decode, got {dec:?}"
            );
            let tc = X86TestCase::bytes("vex_l1_cvt", tag, raw.to_vec(), clean_state())
                .with_cpu_profile("x86_64_v3_crypto");
            let out = lean.run(&build_test_input(&tc, raw.to_vec()));
            assert!(
                matches!(out, X86Outcome::Unmodeled(_)),
                "expected Unmodeled for {tag}, got {}",
                out.summary()
            );
        }
    }

    /// Native-silicon architectural property tests for hardware-nondeterministic instructions
    /// (`RDRAND`, `RDSEED`, `RDTSC`, `RDTSCP`, `CPUID`, `XGETBV`) on `NativeX86Oracle`, plus
    /// Lean consistency checks for `CPUID`/`XGETBV`.
    #[test]
    fn test_x86_native_hw_nondet_invariants() {
        let asm = X86Assembler::discover().expect("discover llvm-mc");
        let mut native = NativeX86Oracle::new().expect("init NativeX86Oracle");

        let run_one = |oracle: &mut dyn X86Oracle, bytes: &[u8], st: X86State, profile: Option<&str>| {
            let mut tc = X86TestCase::bytes("hw_nondet", "probe", bytes.to_vec(), st);
            if let Some(p) = profile {
                tc = tc.with_cpu_profile(p);
            }
            oracle.run(&build_test_input(&tc, bytes.to_vec()))
        };

        // 1. RDRAND (16/32/64-bit) architectural invariants on physical silicon.
        if std::is_x86_feature_detected!("rdrand") {
            let snips = vec![
                "rdrand ax".to_string(),
                "rdrand eax".to_string(),
                "rdrand rax".to_string(),
            ];
            let assembled = asm.assemble_batch(&snips).expect("assemble rdrand");
            for (idx, width) in [(0usize, 16u32), (1, 32), (2, 64)] {
                let mut st = clean_state();
                st.set_gpr(reg::RAX, 0xdead_beef_cafe_babe);
                st.set_gpr(reg::RBX, 0x1122_3344_5566_7788);
                st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK | RFLAGS_DF;
                match run_one(&mut native, &assembled[idx], st.clone(), None) {
                    X86Outcome::Ok(out) => {
                        let non_cf = RFLAGS_OF | RFLAGS_SF | RFLAGS_ZF | RFLAGS_AF | RFLAGS_PF;
                        assert_eq!(
                            out.state.rflags & non_cf,
                            0,
                            "rdrand{width} must clear OF/SF/ZF/AF/PF"
                        );
                        assert_eq!(out.state.rflags & RFLAGS_DF, RFLAGS_DF, "rdrand{width} preserves DF");
                        assert_eq!(out.state.gpr(reg::RBX), st.gpr(reg::RBX), "rdrand{width} preserves RBX");
                        let rax = out.state.gpr(reg::RAX);
                        let cf = (out.state.rflags & RFLAGS_CF) != 0;
                        match width {
                            16 => {
                                assert_eq!(
                                    rax & !0xffffu64,
                                    0xdead_beef_cafe_0000,
                                    "rdrand16 must preserve RAX[63:16]"
                                );
                                if !cf {
                                    assert_eq!(rax & 0xffff, 0, "rdrand16 CF=0 must zero AX");
                                }
                            }
                            32 => {
                                assert_eq!(rax >> 32, 0, "rdrand32 must zero-extend RAX[63:32]");
                                if !cf {
                                    assert_eq!(rax, 0, "rdrand32 CF=0 must write 0");
                                }
                            }
                            64 => {
                                if !cf {
                                    assert_eq!(rax, 0, "rdrand64 CF=0 must write 0");
                                }
                            }
                            _ => unreachable!(),
                        }
                    }
                    other => panic!("rdrand{width} unexpected native outcome: {}", other.summary()),
                }
            }
        }

        // 2. RDSEED (16/32/64-bit) architectural invariants on physical silicon.
        if std::is_x86_feature_detected!("rdseed") {
            let snips = vec![
                "rdseed ax".to_string(),
                "rdseed eax".to_string(),
                "rdseed rax".to_string(),
            ];
            let assembled = asm.assemble_batch(&snips).expect("assemble rdseed");
            for (idx, width) in [(0usize, 16u32), (1, 32), (2, 64)] {
                let mut st = clean_state();
                st.set_gpr(reg::RAX, 0xdead_beef_cafe_babe);
                st.set_gpr(reg::RCX, 0x9988_7766_5544_3322);
                st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK;
                match run_one(&mut native, &assembled[idx], st.clone(), None) {
                    X86Outcome::Ok(out) => {
                        let non_cf = RFLAGS_OF | RFLAGS_SF | RFLAGS_ZF | RFLAGS_AF | RFLAGS_PF;
                        assert_eq!(
                            out.state.rflags & non_cf,
                            0,
                            "rdseed{width} must clear OF/SF/ZF/AF/PF"
                        );
                        assert_eq!(out.state.gpr(reg::RCX), st.gpr(reg::RCX));
                        let rax = out.state.gpr(reg::RAX);
                        let cf = (out.state.rflags & RFLAGS_CF) != 0;
                        match width {
                            16 => {
                                assert_eq!(rax & !0xffffu64, 0xdead_beef_cafe_0000);
                                if !cf {
                                    assert_eq!(rax & 0xffff, 0);
                                }
                            }
                            32 => {
                                assert_eq!(rax >> 32, 0);
                                if !cf {
                                    assert_eq!(rax, 0);
                                }
                            }
                            64 => {
                                if !cf {
                                    assert_eq!(rax, 0);
                                }
                            }
                            _ => unreachable!(),
                        }
                    }
                    other => panic!("rdseed{width} unexpected native outcome: {}", other.summary()),
                }
            }
        }

        // 3. RDTSC & RDTSCP: 32-bit zero-extension into RAX/RDX(/RCX) + flag preservation + monotonicity.
        let rdtsc_bytes = [0x0fu8, 0x31];
        let mut st_tsc = clean_state();
        st_tsc.set_gpr(reg::RAX, u64::MAX);
        st_tsc.set_gpr(reg::RDX, u64::MAX);
        st_tsc.rflags = RFLAGS_DEFAULT | RFLAGS_CF | RFLAGS_ZF | RFLAGS_OF;
        let tsc1 = match run_one(&mut native, &rdtsc_bytes, st_tsc.clone(), None) {
            X86Outcome::Ok(o) => {
                assert_eq!(o.state.gpr(reg::RAX) >> 32, 0, "rdtsc RAX[63:32] must be 0");
                assert_eq!(o.state.gpr(reg::RDX) >> 32, 0, "rdtsc RDX[63:32] must be 0");
                assert_eq!(
                    o.state.rflags & RFLAGS_STATUS_MASK,
                    st_tsc.rflags & RFLAGS_STATUS_MASK,
                    "rdtsc preserves RFLAGS"
                );
                (o.state.gpr(reg::RDX) << 32) | o.state.gpr(reg::RAX)
            }
            other => panic!("rdtsc unexpected native outcome: {}", other.summary()),
        };
        let tsc2 = match run_one(&mut native, &rdtsc_bytes, st_tsc.clone(), None) {
            X86Outcome::Ok(o) => (o.state.gpr(reg::RDX) << 32) | o.state.gpr(reg::RAX),
            other => panic!("rdtsc#2 unexpected native outcome: {}", other.summary()),
        };
        assert!(tsc2 >= tsc1, "rdtsc must be non-decreasing ({tsc1} -> {tsc2})");

        let rdtscp_bytes = [0x0fu8, 0x01, 0xf9];
        let mut st_tscp = st_tsc;
        st_tscp.set_gpr(reg::RCX, u64::MAX);
        match run_one(&mut native, &rdtscp_bytes, st_tscp.clone(), None) {
            X86Outcome::Ok(o) => {
                assert_eq!(o.state.gpr(reg::RAX) >> 32, 0, "rdtscp RAX[63:32] must be 0");
                assert_eq!(o.state.gpr(reg::RDX) >> 32, 0, "rdtscp RDX[63:32] must be 0");
                assert_eq!(o.state.gpr(reg::RCX) >> 32, 0, "rdtscp RCX[63:32] must be 0");
                assert_eq!(
                    o.state.rflags & RFLAGS_STATUS_MASK,
                    st_tscp.rflags & RFLAGS_STATUS_MASK,
                    "rdtscp preserves RFLAGS"
                );
            }
            other => panic!("rdtscp unexpected native outcome: {}", other.summary()),
        }

        // 4. CPUID across leaves 0, 1, 7.0, 0x80000000, 0x80000001 on physical silicon.
        let cpuid_bytes = [0x0fu8, 0xa2];
        for &leaf in &[0u64, 1, 7, 0x8000_0000, 0x8000_0001] {
            let mut st = clean_state();
            st.set_gpr(reg::RAX, leaf);
            st.set_gpr(reg::RCX, 0);
            st.set_gpr(reg::RBX, u64::MAX);
            st.set_gpr(reg::RDX, u64::MAX);
            st.set_gpr(reg::RSI, 0x1234_5678_9abc_def0);
            match run_one(&mut native, &cpuid_bytes, st.clone(), None) {
                X86Outcome::Ok(o) => {
                    for &r in &[reg::RAX, reg::RBX, reg::RCX, reg::RDX] {
                        assert_eq!(
                            o.state.gpr(r) >> 32,
                            0,
                            "cpuid(0x{leaf:x}) must zero-extend upper 32 bits of reg {r}"
                        );
                    }
                    assert_eq!(o.state.gpr(reg::RSI), st.gpr(reg::RSI));
                    match leaf {
                        0 => {
                            assert!(
                                o.state.gpr(reg::RAX) >= 7,
                                "cpuid(0) max_leaf must be >= 7, got {}",
                                o.state.gpr(reg::RAX)
                            );
                            assert_ne!(o.state.gpr(reg::RBX), 0, "cpuid(0) vendor EBX non-zero");
                        }
                        1 => {
                            // SSE (bit 25) & SSE2 (bit 26) mandatory on x86-64.
                            assert_eq!(
                                o.state.gpr(reg::RDX) & ((1 << 25) | (1 << 26)),
                                (1 << 25) | (1 << 26),
                                "cpuid(1).EDX must advertise SSE & SSE2"
                            );
                            if std::is_x86_feature_detected!("avx") {
                                assert_ne!(o.state.gpr(reg::RCX) & (1 << 28), 0, "cpuid(1).ECX.AVX");
                                assert_ne!(o.state.gpr(reg::RCX) & (1 << 27), 0, "cpuid(1).ECX.OSXSAVE");
                            }
                        }
                        7 => {
                            if std::is_x86_feature_detected!("bmi1") {
                                assert_ne!(o.state.gpr(reg::RBX) & (1 << 3), 0, "cpuid(7.0).EBX.BMI1");
                            }
                            if std::is_x86_feature_detected!("avx2") {
                                assert_ne!(o.state.gpr(reg::RBX) & (1 << 5), 0, "cpuid(7.0).EBX.AVX2");
                            }
                            if std::is_x86_feature_detected!("bmi2") {
                                assert_ne!(o.state.gpr(reg::RBX) & (1 << 8), 0, "cpuid(7.0).EBX.BMI2");
                            }
                        }
                        0x8000_0000 => {
                            assert!(o.state.gpr(reg::RAX) >= 0x8000_0001);
                        }
                        0x8000_0001 => {
                            // Bit 29 = LM (64-bit long mode).
                            assert_ne!(o.state.gpr(reg::RDX) & (1 << 29), 0, "cpuid(0x80000001).EDX.LM");
                        }
                        _ => {}
                    }
                }
                other => panic!("cpuid(0x{leaf:x}) unexpected native outcome: {}", other.summary()),
            }
        }

        // 5. XGETBV (ECX=0) on physical silicon & Lean architectural consistency.
        let xgetbv_bytes = [0x0fu8, 0x01, 0xd0];
        if std::is_x86_feature_detected!("xsave") {
            let mut st = clean_state();
            st.set_gpr(reg::RCX, 0);
            st.set_gpr(reg::RAX, u64::MAX);
            st.set_gpr(reg::RDX, u64::MAX);
            match run_one(&mut native, &xgetbv_bytes, st, None) {
                X86Outcome::Ok(o) => {
                    assert_eq!(o.state.gpr(reg::RAX) >> 32, 0, "xgetbv RAX[63:32] must be 0");
                    assert_eq!(o.state.gpr(reg::RDX) >> 32, 0, "xgetbv RDX[63:32] must be 0");
                    let xcr0 = (o.state.gpr(reg::RDX) << 32) | o.state.gpr(reg::RAX);
                    assert_eq!(xcr0 & 0x03, 0x03, "xcr0 must have x87+SSE bits set");
                    if std::is_x86_feature_detected!("avx") {
                        assert_eq!(xcr0 & 0x07, 0x07, "xcr0 must have AVX state enabled");
                    }
                    if std::is_x86_feature_detected!("avx512f") {
                        assert_eq!(xcr0 & 0xe7, 0xe7, "xcr0 must have AVX-512 state enabled");
                    }
                }
                other => panic!("xgetbv unexpected native outcome: {}", other.summary()),
            }
        }

        // Cross-check Lean's deterministic CPUID & XGETBV witness invariants when binary is built.
        let repo_root = crate::default_repo_root();
        let x86_bin = repo_root
            .join("X86")
            .join("Testing")
            .join(".lake")
            .join("build")
            .join("bin")
            .join("x86_diff_eval");
        if x86_bin.is_file() {
            let mut lean = LeanX86Oracle::spawn(&x86_bin).expect("spawn LeanX86Oracle");
            let mut st0 = clean_state();
            st0.set_gpr(reg::RAX, 0);
            st0.set_gpr(reg::RCX, 0);
            match run_one(&mut lean, &cpuid_bytes, st0, Some("x86_64_v3_crypto")) {
                X86Outcome::Ok(o) => {
                    assert!(o.state.gpr(reg::RAX) >= 7, "Lean cpuid(0) max_leaf >= 7");
                    assert_eq!(o.state.gpr(reg::RAX) >> 32, 0);
                }
                other => panic!("Lean cpuid(0) failed: {}", other.summary()),
            }
            for &(profile, exp_mask) in &[("x86_64_v3_crypto", 0x07u64), ("x86_64_v4_crypto", 0xe7u64)] {
                let mut stx = clean_state();
                stx.set_gpr(reg::RCX, 0);
                stx.set_gpr(reg::RAX, u64::MAX);
                stx.set_gpr(reg::RDX, u64::MAX);
                match run_one(&mut lean, &xgetbv_bytes, stx, Some(profile)) {
                    X86Outcome::Ok(o) => {
                        let xcr0 = (o.state.gpr(reg::RDX) << 32) | o.state.gpr(reg::RAX);
                        assert_eq!(
                            xcr0 & exp_mask,
                            exp_mask,
                            "Lean xgetbv({profile}) xcr0=0x{xcr0:x} missing mask 0x{exp_mask:x}"
                        );
                    }
                    other => panic!("Lean xgetbv({profile}) failed: {}", other.summary()),
                }
            }
        }
    }
}
