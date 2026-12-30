// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Canonical x86-64 multi-oracle comparison, lockstep execution, and outcome classification
//! (`[TEST ONLY]`), mirroring ARM64's `compare.rs` and `lib.rs::run_suite_lockstep`.
//!
//! # Oracle × Compared-Fields Matrix
//!
//! | Oracle Pair | `RAX..R15` | `RIP` | `RFLAGS` (`status+DF`) | `FS_BASE` | `XMM0..15` | `YMM0..15_HI` | `MXCSR[15:6]` (ctrl) | `MXCSR[5:0]` (sticky) | Watch Mem | Faults |
//! |---|---|---|---|---|---|---|---|---|---|---|
//! | Lean vs Sail (`sail-x86`) | Exact (masked by `undef_gpr`) | Exact | Exact (masked by `undef_flags`) | Exact | Exact | Skipped (128-bit XMM only) | Exact | Skipped (`sail-x86` C++ externs omit sticky flags) | Exact | Exact `#PF/#GP/#DE/#UD/#BP/Syscall` (VEX `#UD` adjudicated by Native/Unicorn) |
//! | Lean vs Unicorn (`UC_ARCH_X86`) | Exact | Exact | Exact | Exact | Exact | Exact | Exact | Skipped (Unicorn QEMU 5.0 TCG omits sticky flags) | Exact | Exact (TCG quirks adjudicated by Sail/Native) |
//! | Lean vs Native (`ptrace` silicon) | Exact | Exact | Exact | Exact | Exact | Exact (`NT_X86_XSTATE`) | Exact | Exact (`IE/DE/ZE/OE/UE/PE`) | Exact | Exact (`#GP` mapped to `SIGSEGV`) |

use std::collections::BTreeMap;
use std::path::Path;

use anyhow::{Context, Result};
use isa_oracle::x86::{
    X86FaultKind, X86Oracle, X86Outcome, X86Policy, X86StepEffectTrace, X86TestInput,
    X86_NO_EXIT_RIP, diff_x86_step_effects, diff_x86_with_policy,
};
use isa_oracle::{FieldMismatch, TraceOracleKind};
use sail_x86::SailX86Oracle;
use serde::{Deserialize, Serialize};
use unicorn_x86::UnicornX86Oracle;
use x86_native_oracle::NativeX86Oracle;

use crate::x86_lean::{LeanX86Oracle, ensure_x86_diff_eval_bin};

/// Which external reference oracles to run alongside `LeanX86Oracle`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum X86OracleSelection {
    /// Auto-select: `All` (`Sail + Unicorn + Native`) when `NativeX86Oracle` is available on Linux
    /// x86-64 with `ptrace`, falling back cleanly to `SailUnicorn` on non-x86_64 hosts.
    #[default]
    Auto,
    /// Compare Lean against `SailX86Oracle` only.
    Sail,
    /// Compare Lean against `UnicornX86Oracle` only.
    Unicorn,
    /// Compare Lean against `NativeX86Oracle` (physical Linux x86-64 silicon) only.
    Native,
    /// Cross-platform 3-way comparison: Lean vs `SailX86Oracle` (authoritative) + `UnicornX86Oracle`.
    SailUnicorn,
    /// Full 4-way comparison: Lean vs `SailX86Oracle` + `UnicornX86Oracle` + `NativeX86Oracle`.
    All,
}

impl X86OracleSelection {
    pub fn parse(s: &str) -> Result<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "sail" => Ok(Self::Sail),
            "unicorn" => Ok(Self::Unicorn),
            "native" => Ok(Self::Native),
            "sail-unicorn" | "both" => Ok(Self::SailUnicorn),
            "all" => Ok(Self::All),
            other => anyhow::bail!(
                "invalid --oracle value `{other}` (expected: auto, sail, unicorn, native, sail-unicorn, all)"
            ),
        }
    }

    pub fn uses_sail(self) -> bool {
        matches!(self, Self::Auto | Self::Sail | Self::SailUnicorn | Self::All)
    }

    pub fn uses_unicorn(self) -> bool {
        matches!(
            self,
            Self::Auto | Self::Unicorn | Self::SailUnicorn | Self::All
        )
    }

    pub fn uses_native(self) -> bool {
        matches!(self, Self::Native | Self::All)
    }
}

/// Explicit outcome classification counts across x86-64 differential suites and fuzz campaigns
/// (mirroring ARM64's `compare::OutcomeCounts`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct X86OutcomeCounts {
    /// Total cases processed (executed + unmodeled + faults).
    pub total_cases: u64,
    /// Cases where Lean executed to `X86Outcome::Ok` and agreed with active reference oracles.
    pub executed_compared: u64,
    /// Cases where Lean raised an architectural `X86Outcome::Fault` matching reference oracles.
    pub fault_compared: u64,
    /// Cases where Lean failed closed (`X86Outcome::Unmodeled`) on an unmodeled encoding.
    pub unmodeled_decode: u64,
    /// Cases where Lean agreed with Sail/Native while Unicorn diverged (QEMU TCG quirk).
    pub unicorn_quirks_adjudicated: u64,
    /// Cases where Lean agreed with physical silicon (`NativeX86`) while Sail diverged.
    pub sail_quirks_adjudicated: u64,
    /// Cases where lockstep multi-instruction stepping verified every intermediate step.
    pub lockstep_steps_verified: u64,
    /// Cases where Sail vs Unicorn data memory-access effect traces matched.
    pub effect_traces_compared: u64,
}

/// Detailed mismatch diagnostic for one x86-64 differential case.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct X86CaseMismatch {
    pub family: String,
    pub case_name: String,
    pub bytes_hex: String,
    pub step_index: Option<usize>,
    pub lean_outcome: String,
    pub sail_outcome: Option<String>,
    pub unicorn_outcome: Option<String>,
    pub native_outcome: Option<String>,
    pub oracle_name: String,
    pub diffs: Vec<String>,
}

/// Unified handle owning `LeanX86Oracle` plus whichever external `X86Oracle`s are selected.
pub struct X86OracleBundle {
    pub selection: X86OracleSelection,
    pub lean: LeanX86Oracle,
    pub sail: Option<SailX86Oracle>,
    pub unicorn: Option<UnicornX86Oracle>,
    pub native: Option<NativeX86Oracle>,
}

impl X86OracleBundle {
    /// Spawn/initialize all selected x86-64 oracles behind the uniform [`X86Oracle`] trait.
    pub fn new(
        repo_root: &Path,
        x86_diff_eval_bin: Option<&Path>,
        selection: X86OracleSelection,
    ) -> Result<Self> {
        let bin = ensure_x86_diff_eval_bin(repo_root, x86_diff_eval_bin)?;
        let lean = LeanX86Oracle::spawn(&bin)
            .map_err(|e| anyhow::anyhow!("spawn LeanX86Oracle: {e}"))?;
        let sail = if selection.uses_sail() {
            Some(
                SailX86Oracle::new()
                    .map_err(|e| anyhow::anyhow!("init SailX86Oracle: {e}"))?,
            )
        } else {
            None
        };
        let unicorn = if selection.uses_unicorn() {
            Some(
                UnicornX86Oracle::new()
                    .map_err(|e| anyhow::anyhow!("init UnicornX86Oracle: {e}"))?,
            )
        } else {
            None
        };
        let (native, effective_selection) = match selection {
            X86OracleSelection::Auto => match NativeX86Oracle::new() {
                Ok(n) => (Some(n), X86OracleSelection::All),
                Err(_) => (None, X86OracleSelection::SailUnicorn),
            },
            _ if selection.uses_native() => (
                Some(
                    NativeX86Oracle::new()
                        .map_err(|e| anyhow::anyhow!("init NativeX86Oracle: {e}"))
                        .context("NativeX86Oracle requires Linux x86-64 with ptrace")?,
                ),
                selection,
            ),
            _ => (None, selection),
        };
        Ok(Self {
            selection: effective_selection,
            lean,
            sail,
            unicorn,
            native,
        })
    }
}

/// Format raw instruction bytes as lowercase hex for concise diagnostics.
pub fn format_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(s, "{b:02x}");
    }
    s
}

/// Build the comparison policy for Lean vs Sail (`sail-x86`).
///
/// `shina-lab/sail-x86` checks all GPRs, RIP, RFLAGS (including `DF`), `FS_BASE`, `XMM0..15`,
/// `MXCSR` control bits (`[15:6]`), watched memory, and exact fault vectors (`#GP` vs `#PF`),
/// but only models 128-bit XMM (no `ymm_hi`) and its C++ FP externals do not populate sticky
/// `MXCSR[5:0]` status flags.
pub fn sail_policy(base: &X86Policy) -> X86Policy {
    X86Policy {
        compare_mxcsr_status: false,
        compare_mxcsr_ctrl: true,
        compare_ymm_hi: false,
        allow_gp_as_unmapped: false,
        ..base.clone()
    }
}

/// Build the comparison policy for Lean vs Unicorn (`UnicornX86Oracle`).
///
/// Unicorn's QEMU 5.0 TCG backend exposes `MXCSR` control bits (`[15:6]`) written by `LDMXCSR`,
/// but does not update sticky `MXCSR[5:0]` exception status flags on SSE FP ops; sticky
/// `MXCSR[5:0]` flags are strictly verified against physical silicon (`NativeX86Oracle`).
pub fn unicorn_policy(base: &X86Policy) -> X86Policy {
    X86Policy {
        compare_mxcsr_status: false,
        compare_mxcsr_ctrl: true,
        allow_gp_as_unmapped: base.allow_gp_as_unmapped,
        ..base.clone()
    }
}

/// Build the comparison policy for Lean vs physical silicon (`NativeX86Oracle`).
pub fn native_policy(base: &X86Policy) -> X86Policy {
    X86Policy {
        compare_mxcsr_status: true,
        compare_mxcsr_ctrl: true,
        allow_gp_as_unmapped: base.allow_gp_as_unmapped,
        ..base.clone()
    }
}

/// Outcome of adjudicating Lean against all active external oracles on a single case/step.
#[derive(Debug, Clone)]
pub enum X86Adjudication {
    /// Lean failed closed (`Unmodeled`) on an unmodeled instruction encoding.
    Unmodeled,
    /// Lean matched all active external oracles (recording any adjudicated emulator quirks).
    Match {
        is_fault: bool,
        unicorn_quirk: Option<String>,
        sail_quirk: Option<String>,
    },
    /// Lean disagreed with an authoritative oracle.
    Mismatch {
        oracle_name: &'static str,
        diffs: Vec<FieldMismatch>,
    },
}

fn format_diffs(diffs: &[FieldMismatch], lhs: &str, rhs: &str) -> String {
    diffs
        .iter()
        .take(4)
        .map(|d| d.format_with_names(lhs, rhs))
        .collect::<Vec<_>>()
        .join("; ")
}

/// Returns `true` if `bytes` encodes a 2-byte (`0xC5`) or 3-byte (`0xC4`) VEX instruction
/// (optionally preceded by legacy segment or address-size override prefixes).
pub fn is_vex_encoding(bytes: &[u8]) -> bool {
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            0x26 | 0x2E | 0x36 | 0x3E | 0x64 | 0x65 | 0x67 => i += 1,
            _ => break,
        }
    }
    (i + 1 < bytes.len() && bytes[i] == 0xC5) || (i + 2 < bytes.len() && bytes[i] == 0xC4)
}

/// Returns `true` if `bytes` encodes a legacy-prefix Wave 1 (`ADX`: `ADCX`/`ADOX`), Wave 2A
/// (`SSE4.1 ROUND*`, `SSE4.2 PCMP*STR*`), or Wave 3A (`AES-NI`, `PCLMULQDQ`, `SHA-NI`, legacy
/// `GFNI`, `CLFLUSH`/`CLFLUSHOPT`/`CLWB`) extension instruction that `sail-x86` may not model
/// (adjudicated by `NativeX86Oracle` or `UnicornX86Oracle`).
pub fn is_wave3a_legacy_encoding(bytes: &[u8]) -> bool {
    let mut i = 0;
    let mut has_66 = false;
    let mut has_f2 = false;
    let mut has_f3 = false;
    while i < bytes.len() {
        match bytes[i] {
            0x66 => {
                has_66 = true;
                i += 1;
            }
            0xF2 => {
                has_f2 = true;
                i += 1;
            }
            0xF3 => {
                has_f3 = true;
                i += 1;
            }
            0x26 | 0x2E | 0x36 | 0x3E | 0x64 | 0x65 | 0x67 => i += 1,
            _ => break,
        }
    }
    if i >= bytes.len() {
        return false;
    }
    if (0x40..=0x4F).contains(&bytes[i]) {
        i += 1;
    }
    if i + 2 >= bytes.len() || bytes[i] != 0x0F {
        return false;
    }
    match bytes[i + 1] {
        // 0F 38 xx: ADX (66/F3 F6), SHA-NI (NP C8..CD), AES-NI (66 DB..DF), GFNI GF2P8MULB (66 CF)
        0x38 => {
            let op = bytes[i + 2];
            (!has_f2 && (has_66 ^ has_f3) && op == 0xF6)
                || (!has_66 && !has_f2 && !has_f3 && (0xC8..=0xCD).contains(&op))
                || (has_66 && !has_f2 && !has_f3 && ((0xDB..=0xDF).contains(&op) || op == 0xCF))
        }
        // 0F 3A xx: SHA1RNDS4 (NP CC), SSE4.1 ROUND* (66 08..0B), SSE4.2 PCMP*STR* (66 60..63),
        // PCLMULQDQ (66 44), GFNI affine (66 CE..CF), AESKEYGENASSIST (66 DF)
        0x3A => {
            let op = bytes[i + 2];
            (!has_66 && !has_f2 && !has_f3 && op == 0xCC)
                || (has_66
                    && !has_f2
                    && !has_f3
                    && ((0x08..=0x0B).contains(&op)
                        || (0x60..=0x63).contains(&op)
                        || matches!(op, 0x44 | 0xCE | 0xCF | 0xDF)))
        }
        // 0F AE /6 (66 CLWB), /7 (NP CLFLUSH, 66 CLFLUSHOPT) with memory operand (mod != 3)
        0xAE => {
            if has_f2 || has_f3 {
                return false;
            }
            let modrm = bytes[i + 2];
            let is_mem = (modrm >> 6) != 3;
            let reg_ext = (modrm >> 3) & 7;
            is_mem && ((!has_66 && reg_ext == 7) || (has_66 && matches!(reg_ext, 6 | 7)))
        }
        _ => false,
    }
}

/// Returns `true` if `bytes` encodes a `REP`/`REPE`/`REPNE` string operation (`F2`/`F3` + `A4..AF`).
pub fn is_rep_string_encoding(bytes: &[u8]) -> bool {
    let mut i = 0;
    let mut has_rep = false;
    while i < bytes.len() {
        match bytes[i] {
            0xF2 | 0xF3 => {
                has_rep = true;
                i += 1;
            }
            0x66 | 0xF0 | 0x2E | 0x36 | 0x3E | 0x26 | 0x64 | 0x65 | 0x67 => i += 1,
            _ => break,
        }
    }
    if !has_rep || i >= bytes.len() {
        return false;
    }
    if (0x40..=0x4F).contains(&bytes[i]) {
        i += 1;
    }
    i < bytes.len()
        && matches!(
            bytes[i],
            0xA4 | 0xA5 | 0xA6 | 0xA7 | 0xAA | 0xAB | 0xAC | 0xAD | 0xAE | 0xAF
        )
}

/// Adjudicate one Lean outcome against optional `sail`, `unicorn`, and `native` outcomes.
pub fn adjudicate_x86_outcomes(
    lean: &X86Outcome,
    sail: Option<&X86Outcome>,
    unicorn: Option<&X86Outcome>,
    native: Option<&X86Outcome>,
    base_policy: &X86Policy,
) -> X86Adjudication {
    adjudicate_x86_case(&[], false, lean, sail, unicorn, native, base_policy)
}

/// Adjudicate one Lean outcome against optional `sail`, `unicorn`, and `native` outcomes,
/// with instruction-byte and single-step context for documented cross-platform `sail-x86`
/// differences (single-iteration `REP` granularity, unmodeled VEX/extension `#UD`, and
/// non-canonical VA `#GP(0)` vs `#PF`).
pub fn adjudicate_x86_case(
    bytes: &[u8],
    single_step_no_exit: bool,
    lean: &X86Outcome,
    sail: Option<&X86Outcome>,
    unicorn: Option<&X86Outcome>,
    native: Option<&X86Outcome>,
    base_policy: &X86Policy,
) -> X86Adjudication {
    if matches!(lean, X86Outcome::Unmodeled(_)) {
        return X86Adjudication::Unmodeled;
    }
    if let X86Outcome::OracleError(msg) = lean {
        return X86Adjudication::Mismatch {
            oracle_name: "LeanX86",
            diffs: vec![FieldMismatch {
                field: "oracle_error".to_string(),
                lhs: msg.clone(),
                rhs: "Ok".to_string(),
            }],
        };
    }

    let is_fault = matches!(lean, X86Outcome::Fault(_));
    let mut sail_quirk: Option<String> = None;
    let mut unicorn_quirk: Option<String> = None;

    // 1. Check Native silicon first when present (physical ground truth for MXCSR + silicon).
    // Note: Linux x86-64 delivers `SIGBUS` (`Misaligned`) on non-canonical SS-segment (`RBP`/`RSP`)
    // memory accesses (`#SS(0)`), which `SailX86` reports as `Fault(Other)` and Lean reports as
    // `Fault(Unmapped)` when `allow_gp_as_unmapped` is enabled on adversarial decode-boundary probes.
    let native_agrees = if let Some(n_out) = native {
        let p = native_policy(base_policy);
        let diffs = diff_x86_with_policy(lean, n_out, &p);
        let linux_noncanonical_ss = base_policy.allow_gp_as_unmapped
            && matches!(lean, X86Outcome::Fault(X86FaultKind::Unmapped))
            && matches!(n_out, X86Outcome::Fault(X86FaultKind::Misaligned))
            && sail.is_some_and(|s| matches!(s, X86Outcome::Fault(X86FaultKind::Other)));
        if !diffs.is_empty() && !linux_noncanonical_ss {
            return X86Adjudication::Mismatch {
                oracle_name: "NativeX86",
                diffs,
            };
        }
        true
    } else {
        false
    };

    // Precompute whether Unicorn agrees with Lean so documented Sail-only granularity
    // differences (e.g. single-iteration `REP` stepping, non-canonical VA `#GP` vs `#PF`)
    // can be safely adjudicated even when Native silicon is absent.
    let unicorn_diffs = unicorn.map(|u_out| {
        let p = unicorn_policy(base_policy);
        diff_x86_with_policy(lean, u_out, &p)
    });
    let unicorn_agrees = unicorn_diffs.as_ref().is_some_and(Vec::is_empty);

    // 2. Check Sail x86-64 when present.
    let sail_agrees = if let Some(s_out) = sail {
        let p = sail_policy(base_policy);
        let diffs = diff_x86_with_policy(lean, s_out, &p);
        if !diffs.is_empty() {
            let documented_sail_diff =
                (single_step_no_exit && is_rep_string_encoding(bytes) && unicorn_agrees)
                || ((is_vex_encoding(bytes) || is_wave3a_legacy_encoding(bytes))
                    && matches!(
                        s_out,
                        X86Outcome::Unmodeled(_) | X86Outcome::Fault(X86FaultKind::Undefined)
                    )
                    && unicorn_agrees)
                || (matches!(lean, X86Outcome::Fault(X86FaultKind::Unmapped))
                    && matches!(s_out, X86Outcome::Fault(X86FaultKind::Other))
                    && unicorn.is_some_and(|u| matches!(u, X86Outcome::Fault(_))));
            if native_agrees || documented_sail_diff {
                sail_quirk = Some(format_diffs(&diffs, "Lean", "SailX86"));
                false
            } else {
                return X86Adjudication::Mismatch {
                    oracle_name: "SailX86",
                    diffs,
                };
            }
        } else {
            true
        }
    } else {
        false
    };

    // 3. Check Unicorn when present.
    if let (Some(_u_out), Some(diffs)) = (unicorn, unicorn_diffs)
        && !diffs.is_empty()
    {
        let can_adjudicate_unicorn =
            base_policy.sail_adjudicates_unicorn_quirks && (native_agrees || sail_agrees);
        if can_adjudicate_unicorn {
            unicorn_quirk = Some(format_diffs(&diffs, "Lean", "UnicornX86"));
        } else {
            return X86Adjudication::Mismatch {
                oracle_name: "UnicornX86",
                diffs,
            };
        }
    }

    X86Adjudication::Match {
        is_fault,
        unicorn_quirk,
        sail_quirk,
    }
}

/// Step a multi-instruction [`X86TestInput`] **in lockstep instruction by instruction** across all
/// active oracles in `bundle`, comparing architectural state after every single step!
pub fn run_x86_case_lockstep(
    bundle: &mut X86OracleBundle,
    input: &X86TestInput,
    base_policy: &X86Policy,
    family: &str,
    case_name: &str,
    bytes: &[u8],
    counts: &mut X86OutcomeCounts,
) -> std::result::Result<(), X86CaseMismatch> {
    let make_err = |step_idx: Option<usize>, oracle_name: &str, msg: String| X86CaseMismatch {
        family: family.to_string(),
        case_name: case_name.to_string(),
        bytes_hex: format_hex(bytes),
        step_index: step_idx,
        lean_outcome: "load_error".to_string(),
        sail_outcome: None,
        unicorn_outcome: None,
        native_outcome: None,
        oracle_name: oracle_name.to_string(),
        diffs: vec![msg],
    };

    bundle
        .lean
        .load(input)
        .map_err(|e| make_err(None, "LeanX86", e))?;
    if let Some(s) = bundle.sail.as_mut() {
        s.load(input).map_err(|e| make_err(None, "SailX86", e))?;
    }
    if let Some(u) = bundle.unicorn.as_mut() {
        u.load(input).map_err(|e| make_err(None, "UnicornX86", e))?;
    }
    if let Some(n) = bundle.native.as_mut() {
        n.load(input).map_err(|e| make_err(None, "NativeX86", e))?;
    }

    let mut accum_undef_flags = 0u64;
    let mut accum_undef_gpr = 0u16;
    let mut accum_undef_gpr_hi32 = 0u16;
    let mut cur_rip = input.initial.rip;
    for step_idx in 0..input.max_steps {
        let mut l_out = bundle.lean.step();
        if let X86Outcome::Ok(ref mut out) = l_out {
            accum_undef_flags |= out.undef_flags_mask;
            accum_undef_gpr |= out.undef_gpr_mask;
            accum_undef_gpr_hi32 |= out.undef_gpr_hi32_mask;
            out.undef_flags_mask = accum_undef_flags;
            out.undef_gpr_mask = accum_undef_gpr;
            out.undef_gpr_hi32_mask = accum_undef_gpr_hi32;
        }
        if matches!(l_out, X86Outcome::Unmodeled(_)) {
            counts.unmodeled_decode += 1;
            return Ok(());
        }
        let s_out = bundle.sail.as_mut().map(|s| s.step());
        let u_out = bundle.unicorn.as_mut().map(|u| u.step());
        let n_out = bundle.native.as_mut().map(|n| n.step());

        let code_base = input.code.first().map_or(input.initial.rip, |(b, _)| *b);
        let rip_offset = cur_rip.checked_sub(code_base).unwrap_or(0) as usize;
        let step_bytes = bytes.get(rip_offset..).unwrap_or(bytes);
        if let X86Outcome::Ok(out) = &l_out {
            cur_rip = out.state.rip;
        }
        match adjudicate_x86_case(
            step_bytes,
            true,
            &l_out,
            s_out.as_ref(),
            u_out.as_ref(),
            n_out.as_ref(),
            base_policy,
        ) {
            X86Adjudication::Unmodeled => {
                counts.unmodeled_decode += 1;
                return Ok(());
            }
            X86Adjudication::Match {
                is_fault,
                unicorn_quirk,
                sail_quirk,
            } => {
                counts.lockstep_steps_verified += 1;
                if unicorn_quirk.is_some() {
                    counts.unicorn_quirks_adjudicated += 1;
                }
                if sail_quirk.is_some() {
                    counts.sail_quirks_adjudicated += 1;
                }
                if is_fault {
                    counts.fault_compared += 1;
                    return Ok(());
                }
                if let X86Outcome::Ok(out) = &l_out
                    && input.exit_rip != X86_NO_EXIT_RIP
                    && out.state.rip == input.exit_rip
                {
                    counts.executed_compared += 1;
                    return Ok(());
                }
            }
            X86Adjudication::Mismatch { oracle_name, diffs } => {
                return Err(X86CaseMismatch {
                    family: family.to_string(),
                    case_name: case_name.to_string(),
                    bytes_hex: format_hex(bytes),
                    step_index: Some(step_idx),
                    lean_outcome: l_out.summary(),
                    sail_outcome: s_out.map(|o| o.summary()),
                    unicorn_outcome: u_out.map(|o| o.summary()),
                    native_outcome: n_out.map(|o| o.summary()),
                    oracle_name: oracle_name.to_string(),
                    diffs: diffs
                        .iter()
                        .map(|d| d.format_with_names("Lean", oracle_name))
                        .collect(),
                });
            }
        }
    }
    counts.executed_compared += 1;
    Ok(())
}

/// Returns `true` if `bytes` encodes `MOVSXD r16, m16` (`66 [REX.W=0] 63 /r` with memory operand).
///
/// Intel SDM Rev. 093 Vol. 2B 4-120 specifies a 2-byte memory read (`MOVSXD r16, r/m16`), which both
/// Lean and `sail-x86` perform; Unicorn's QEMU 5.0 TCG erroneously reads 4 bytes.
pub fn is_movsxd16_mem_encoding(bytes: &[u8]) -> bool {
    let mut i = 0;
    let mut has_66 = false;
    while i < bytes.len() {
        match bytes[i] {
            0x66 => {
                has_66 = true;
                i += 1;
            }
            0xF0 | 0xF2 | 0xF3 | 0x2E | 0x36 | 0x3E | 0x26 | 0x64 | 0x65 | 0x67 => i += 1,
            _ => break,
        }
    }
    if !has_66 || i >= bytes.len() {
        return false;
    }
    if (0x40..=0x4F).contains(&bytes[i]) {
        if (bytes[i] & 0x08) != 0 {
            return false; // REX.W=1 -> 64-bit MOVSXD r64, m32 (4-byte read)
        }
        i += 1;
    }
    i + 1 < bytes.len() && bytes[i] == 0x63 && (bytes[i + 1] >> 6) != 3
}

/// Returns `true` if `bytes` encodes a legacy SSE memory-source instruction whose architectural
/// load width is 4 or 8 bytes (`ROUNDSS` `66 0F 3A 0A` = 4B, `ROUNDSD` `66 0F 3A 0B` = 8B,
/// `CVTPS2PD` `NP 0F 5A` = 8B, `CVTDQ2PD` `F3 0F E6` = 8B), where Unicorn 2.1.3 (QEMU 5.x TCG)
/// over-reads a full 16-byte XMM word while Lean and `sail-x86` read the exact architectural width.
fn is_sse_sub128_mem_read_encoding(bytes: &[u8]) -> Option<u64> {
    let mut i = 0;
    let mut has_66 = false;
    let mut has_f2 = false;
    let mut has_f3 = false;
    while i < bytes.len() {
        match bytes[i] {
            0x66 => {
                has_66 = true;
                i += 1;
            }
            0xF2 => {
                has_f2 = true;
                i += 1;
            }
            0xF3 => {
                has_f3 = true;
                i += 1;
            }
            0xF0 | 0x2E | 0x36 | 0x3E | 0x26 | 0x64 | 0x65 | 0x67 => i += 1,
            _ => break,
        }
    }
    if i < bytes.len() && (0x40..=0x4F).contains(&bytes[i]) {
        i += 1;
    }
    if i + 2 < bytes.len() && bytes[i] == 0x0F {
        // CVTPS2PD: NP 0F 5A /r (8B)
        if !has_66 && !has_f2 && !has_f3 && bytes[i + 1] == 0x5A && (bytes[i + 2] >> 6) != 3 {
            return Some(8);
        }
        // CVTDQ2PD: F3 0F E6 /r (8B)
        if has_f3 && !has_f2 && bytes[i + 1] == 0xE6 && (bytes[i + 2] >> 6) != 3 {
            return Some(8);
        }
        // ROUNDSS / ROUNDSD: 66 0F 3A 0A|0B /r ib (4B / 8B)
        if i + 3 < bytes.len()
            && has_66
            && !has_f2
            && !has_f3
            && bytes[i + 1] == 0x3A
            && (bytes[i + 3] >> 6) != 3
        {
            if bytes[i + 2] == 0x0A {
                return Some(4);
            }
            if bytes[i + 2] == 0x0B {
                return Some(8);
            }
        }
    }
    None
}

/// Compare single-step memory-access effect traces between `SailX86Oracle` and `UnicornX86Oracle`.
///
/// Returns `(diffs, unicorn_trace_quirk)`: documented Unicorn TCG over-read quirks (`66 63`
/// `MOVSXD r16, m16` reading 4B instead of 2B, and `ROUNDSS`/`ROUNDSD`/`CVTPS2PD`/`CVTDQ2PD`
/// reading 16B instead of 4B/8B) are returned as `Ok(true)` rather than a hard failure.
pub fn compare_x86_step_traces(
    bytes: &[u8],
    sail_trace: &X86StepEffectTrace,
    unicorn_trace: &X86StepEffectTrace,
) -> (Vec<FieldMismatch>, bool) {
    let diffs = diff_x86_step_effects(sail_trace, unicorn_trace, TraceOracleKind::Unicorn);
    if !diffs.is_empty()
        && sail_trace.mem_writes == unicorn_trace.mem_writes
        && sail_trace.mem_reads.len() == 1
    {
        let sr = &sail_trace.mem_reads[0];
        if is_movsxd16_mem_encoding(bytes)
            && unicorn_trace.mem_reads.len() == 1
            && sr.addr == unicorn_trace.mem_reads[0].addr
            && sr.bytes == 2
            && unicorn_trace.mem_reads[0].bytes == 4
        {
            return (Vec::new(), true);
        }
        if let Some(expected_bytes) = is_sse_sub128_mem_read_encoding(bytes)
            && sr.bytes == expected_bytes
            && !unicorn_trace.mem_reads.is_empty()
            && unicorn_trace
                .mem_reads
                .iter()
                .all(|ur| ur.addr >= sr.addr && ur.addr + ur.bytes <= sr.addr + 16)
            && unicorn_trace.mem_reads.iter().map(|ur| ur.bytes).sum::<u64>() == 16
        {
            return (Vec::new(), true);
        }
    }
    (diffs, false)
}

/// Structured JSON report emitted by `--fuzz-report` (mirroring ARM64's `FuzzReport`).
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct X86CampaignReport {
    pub seed: String,
    pub oracle_mode: String,
    pub elapsed_secs: f64,
    pub counts: X86OutcomeCounts,
    pub family_counts: BTreeMap<String, u64>,
    pub unicorn_quirk_samples: Vec<String>,
    pub sail_quirk_samples: Vec<String>,
    pub mismatches: Vec<X86CaseMismatch>,
}
