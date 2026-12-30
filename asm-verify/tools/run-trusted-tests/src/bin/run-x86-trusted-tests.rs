// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! CLI binary `run-x86-trusted-tests`: multi-oracle x86-64 differential validator bridging
//! `LeanX86Oracle` (`x86_diff_eval --serve`), `SailX86Oracle` (`shina-lab/sail-x86`),
//! `UnicornX86Oracle`, and optional `NativeX86Oracle` (physical Linux x86-64 silicon) behind
//! the uniform [`isa_oracle::x86::X86Oracle`] trait (`[TEST ONLY]`).

use std::fs;
use std::path::PathBuf;
use std::process::{Command, ExitCode};
use std::time::Duration;

use clap::Parser;
use run_trusted_tests::x86_compare::{
    X86CampaignReport, X86OracleBundle, X86OracleSelection,
};
use run_trusted_tests::x86_fuzz::{
    DEFAULT_X86_FUZZ_SEED, X86ByteFuzzConfig, run_x86_byte_fuzz_campaign,
    run_x86_sdm_regression_suite,
};
use run_trusted_tests::x86_suite::x86_sail_corpus::build_sail_x86_corpus;
use run_trusted_tests::x86_suite::x86_wave1_suite::run_x86_cpu_profile_suite;
use run_trusted_tests::x86_suite::x86_wave2a_suite::run_x86_wave2a_profile_suite;
use run_trusted_tests::x86_suite::x86_wave2b_suite::run_x86_wave2b_profile_suite;
use run_trusted_tests::x86_suite::x86_wave3a_suite::run_x86_wave3a_profile_suite;
use run_trusted_tests::x86_suite::x86_wave3b_suite::run_x86_wave3b_suite;
use run_trusted_tests::x86_suite::{
    X86Assembler, build_x86_suite, run_x86_cases_with_bundle,
};
use run_trusted_tests::x86_syscall_diff::run_x86_syscall_diff_suite;

#[derive(Parser, Debug)]
#[command(
    name = "run-x86-trusted-tests",
    about = "Multi-oracle x86-64 differential validator comparing Lean 4 x86-64 semantics against Sail x86-64, Unicorn, and optional native x86-64 silicon."
)]
struct Cli {
    /// Repository root directory (defaults to the workspace root).
    #[arg(long)]
    repo_root: Option<PathBuf>,

    /// Explicit path to `x86_diff_eval` binary.
    #[arg(long)]
    x86_diff_eval_bin: Option<PathBuf>,

    /// External oracle set: `auto` (default: `all` when Linux x86-64 ptrace is available, else
    /// `sail-unicorn`), `sail`, `unicorn`, `native`, `sail-unicorn`, or `all`.
    #[arg(long, default_value = "auto")]
    oracle: String,

    /// Optional substring filter on structured suite case/family names.
    #[arg(long)]
    filter: Option<String>,

    /// Number of deterministic byte-level fuzz cases across all 40 families (0 to skip).
    #[arg(long, default_value_t = 4000)]
    fuzz_cases: usize,

    /// Optional timed fuzzing budget in seconds (overrides `--fuzz-cases` when > 0).
    #[arg(long, default_value_t = 0)]
    fuzz_secs: u64,

    /// Comma-separated list of byte-level fuzz families to run (default: all 40).
    #[arg(long)]
    families: Option<String>,

    /// Explicit 64-bit PRNG seed (hex `0x...`, decimal, or `head` for git HEAD SHA).
    #[arg(long)]
    seed: Option<String>,

    /// Skip structured suites and run only the byte-level fuzzer + SDM regression suite.
    #[arg(long, default_value_t = false)]
    fuzz_only: bool,

    /// Enable Sail vs Unicorn data memory-access effect-trace diffing during fuzzing.
    #[arg(long, default_value_t = false)]
    trace_diff: bool,

    /// Write structured JSON campaign report to this path.
    #[arg(long)]
    fuzz_report: Option<PathBuf>,

    /// Skip the native Linux syscall diff suite (useful on non-x86_64 hosts).
    #[arg(long, default_value_t = false)]
    skip_syscall_diff: bool,

    /// Maximum number of mismatch entries to print per phase.
    #[arg(long, default_value_t = 30)]
    max_print: usize,

    /// Run only the runtime host Linux kernel-config & hardware assumption preflight check, print
    /// the full diagnostic table + detected host x86-64 CPU profile, and exit (`0` clean, `1` mismatch).
    #[arg(long, default_value_t = false)]
    check_host_assumptions: bool,

    /// Fail if any host assumption config/sysfs path is unreadable in a restricted sandbox.
    #[arg(long, default_value_t = false)]
    strict_assumptions: bool,
}

fn head_sha_seed() -> Option<u64> {
    let out = Command::new("git")
        .args(["rev-parse", "HEAD"])
        .output()
        .ok()?;
    if !out.status.success() {
        return None;
    }
    let hex = String::from_utf8(out.stdout).ok()?;
    let prefix = hex.trim().get(..16)?;
    u64::from_str_radix(prefix, 16).ok()
}

fn parse_seed(raw: Option<&str>) -> u64 {
    if let Some(s) = raw {
        let t = s.trim();
        if t.eq_ignore_ascii_case("head") {
            return head_sha_seed().unwrap_or(DEFAULT_X86_FUZZ_SEED);
        }
        if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X"))
            && let Ok(v) = u64::from_str_radix(hex, 16)
        {
            return v;
        }
        if let Ok(v) = t.parse::<u64>() {
            return v;
        }
    }
    DEFAULT_X86_FUZZ_SEED
}

fn print_campaign_report(label: &str, report: &X86CampaignReport, max_print: usize) {
    let c = &report.counts;
    println!(
        "[{label}] oracle={} | total={} (exec={} fault={} unmodeled={}) | lockstep_steps={} traces={} | quirks(uc={} sail={}) | mismatches={} | {:.2}s",
        report.oracle_mode,
        c.total_cases,
        c.executed_compared,
        c.fault_compared,
        c.unmodeled_decode,
        c.lockstep_steps_verified,
        c.effect_traces_compared,
        c.unicorn_quirks_adjudicated,
        c.sail_quirks_adjudicated,
        report.mismatches.len(),
        report.elapsed_secs
    );
    if !report.unicorn_quirk_samples.is_empty() {
        println!("  Unicorn quirk samples (adjudicated):");
        for ex in report.unicorn_quirk_samples.iter().take(6) {
            println!("    - {ex}");
        }
    }
    if !report.sail_quirk_samples.is_empty() {
        println!("  Sail quirk samples (adjudicated by native silicon):");
        for ex in report.sail_quirk_samples.iter().take(6) {
            println!("    - {ex}");
        }
    }
    if !report.mismatches.is_empty() {
        eprintln!(
            "[{label}] FAILURES (showing up to {max_print} of {}):",
            report.mismatches.len()
        );
        for m in report.mismatches.iter().take(max_print) {
            eprintln!(
                "  [{}] {} | bytes={} step={:?} | vs={}",
                m.family, m.case_name, m.bytes_hex, m.step_index, m.oracle_name
            );
            eprintln!(
                "    lean={} | sail={:?} | unicorn={:?} | native={:?}",
                m.lean_outcome, m.sail_outcome, m.unicorn_outcome, m.native_outcome
            );
            for d in &m.diffs {
                eprintln!("    DIFF {d}");
            }
        }
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    let repo_root = cli
        .repo_root
        .unwrap_or_else(run_trusted_tests::default_repo_root);
    if cli.strict_assumptions {
        // SAFETY: Called once at single-threaded CLI startup before spawning any worker threads.
        unsafe { std::env::set_var("ASM_VERIFY_STRICT_ASSUMPTIONS", "1") };
    }
    if cli.check_host_assumptions {
        let report = run_trusted_tests::host_assumptions::probe_and_evaluate_host_assumptions(
            run_trusted_tests::host_assumptions::TargetArch::X86_64,
        );
        print!("{}", report.format_detailed());
        if let Ok(prof) = run_trusted_tests::host_assumptions::detect_native_x86_cpu_profile() {
            println!("[cpu-profile] native x86-64 host: {}", prof.summary());
        }
        return match report.ensure_valid(cli.strict_assumptions) {
            Ok(()) => ExitCode::SUCCESS,
            Err(err) => {
                eprintln!("error: {err:#}");
                ExitCode::from(1)
            }
        };
    }
    if let Err(err) = run_trusted_tests::host_assumptions::enforce_host_assumptions_once(
        run_trusted_tests::host_assumptions::TargetArch::X86_64,
    ) {
        eprintln!("error: {err:#}");
        return ExitCode::from(1);
    }
    if let Ok(prof) = run_trusted_tests::host_assumptions::detect_native_x86_cpu_profile() {
        eprintln!("[cpu-profile] native x86-64 host detected: {}", prof.summary());
    }
    let selection = match X86OracleSelection::parse(&cli.oracle) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("error: {err}");
            return ExitCode::from(2);
        }
    };
    let seed = parse_seed(cli.seed.as_deref());

    let mut bundle = match X86OracleBundle::new(
        &repo_root,
        cli.x86_diff_eval_bin.as_deref(),
        selection,
    ) {
        Ok(b) => b,
        Err(err) => {
            eprintln!("error initializing x86 oracle bundle: {err:#}");
            return ExitCode::from(2);
        }
    };

    let mut total_cases = 0u64;
    let mut total_mismatches = 0usize;
    let mut last_fuzz_report: Option<X86CampaignReport> = None;

    if !cli.fuzz_only {
        let asm = match X86Assembler::discover() {
            Ok(a) => a,
            Err(err) => {
                eprintln!("error discovering llvm-mc: {err:#}");
                return ExitCode::from(2);
            }
        };

        let suite_cases = build_x86_suite();
        match run_x86_cases_with_bundle(
            &suite_cases,
            &asm,
            &mut bundle,
            cli.filter.as_deref(),
        ) {
            Ok(rep) => {
                print_campaign_report("x86-suite", &rep, cli.max_print);
                total_cases += rep.counts.total_cases;
                total_mismatches += rep.mismatches.len();
            }
            Err(err) => {
                eprintln!("error running x86 structured suite: {err:#}");
                return ExitCode::from(2);
            }
        }

        match run_x86_cpu_profile_suite(&mut bundle.lean, &asm, cli.filter.as_deref()) {
            Ok(rep) => {
                if rep.counts.total_cases > 0 {
                    print_campaign_report("x86-cpu-profile", &rep, cli.max_print);
                    total_cases += rep.counts.total_cases;
                    total_mismatches += rep.mismatches.len();
                }
            }
            Err(err) => {
                eprintln!("error running x86 CpuProfile feature-gating suite: {err:#}");
                return ExitCode::from(2);
            }
        }

        match run_x86_wave2a_profile_suite(&mut bundle.lean, &asm, cli.filter.as_deref()) {
            Ok(rep) => {
                if rep.counts.total_cases > 0 {
                    print_campaign_report("x86-wave2a-cpu-profile", &rep, cli.max_print);
                    total_cases += rep.counts.total_cases;
                    total_mismatches += rep.mismatches.len();
                }
            }
            Err(err) => {
                eprintln!("error running x86 Wave 2A CpuProfile feature-gating suite: {err:#}");
                return ExitCode::from(2);
            }
        }

        match run_x86_wave2b_profile_suite(&mut bundle.lean, &asm, cli.filter.as_deref()) {
            Ok(rep) => {
                if rep.counts.total_cases > 0 {
                    print_campaign_report("x86-wave2b-cpu-profile", &rep, cli.max_print);
                    total_cases += rep.counts.total_cases;
                    total_mismatches += rep.mismatches.len();
                }
            }
            Err(err) => {
                eprintln!("error running x86 Wave 2B CpuProfile feature-gating suite: {err:#}");
                return ExitCode::from(2);
            }
        }

        match run_x86_wave3a_profile_suite(&mut bundle.lean, &asm, cli.filter.as_deref()) {
            Ok(rep) => {
                if rep.counts.total_cases > 0 {
                    print_campaign_report("x86-wave3a-cpu-profile", &rep, cli.max_print);
                    total_cases += rep.counts.total_cases;
                    total_mismatches += rep.mismatches.len();
                }
            }
            Err(err) => {
                eprintln!("error running x86 Wave 3A CpuProfile/QEMU-GFNI suite: {err:#}");
                return ExitCode::from(2);
            }
        }

        match run_x86_wave3b_suite(
            &mut bundle.lean,
            bundle.native.as_mut(),
            &asm,
            cli.filter.as_deref(),
        ) {
            Ok(rep) => {
                if rep.counts.total_cases > 0 {
                    print_campaign_report("x86-wave3b-evex-avx512", &rep, cli.max_print);
                    total_cases += rep.counts.total_cases;
                    total_mismatches += rep.mismatches.len();
                }
            }
            Err(err) => {
                eprintln!("error running x86 Wave 3B EVEX/AVX-512 suite: {err:#}");
                return ExitCode::from(2);
            }
        }

        let corpus_cases = build_sail_x86_corpus();
        match run_x86_cases_with_bundle(
            &corpus_cases,
            &asm,
            &mut bundle,
            cli.filter.as_deref(),
        ) {
            Ok(rep) => {
                print_campaign_report("sail-x86-corpus", &rep, cli.max_print);
                total_cases += rep.counts.total_cases;
                total_mismatches += rep.mismatches.len();
            }
            Err(err) => {
                eprintln!("error running sail-x86 corpus: {err:#}");
                return ExitCode::from(2);
            }
        }

        if !cli.skip_syscall_diff && cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            match run_x86_syscall_diff_suite(
                &repo_root,
                cli.x86_diff_eval_bin.as_deref(),
                cli.filter.as_deref(),
            ) {
                Ok(sys_rep) => {
                    if sys_rep.cases_run > 0 {
                        println!(
                            "[x86-syscall-diff] {}/{} native Linux x86-64 syscall probes passed",
                            sys_rep.passed, sys_rep.cases_run
                        );
                        total_cases += sys_rep.cases_run as u64;
                        total_mismatches += sys_rep.failures.len();
                        for f in &sys_rep.failures {
                            eprintln!("  SYSCALL DIFF FAILURE: {f}");
                        }
                    }
                }
                Err(err) => {
                    eprintln!("error running x86 native Linux SyscallDiff suite: {err:#}");
                    return ExitCode::from(2);
                }
            }
        }
    }

    if cli.filter.is_none() {
        match run_x86_sdm_regression_suite(&mut bundle) {
            Ok(rep) => {
                print_campaign_report("x86-sdm-regression", &rep, cli.max_print);
                total_cases += rep.counts.total_cases;
                total_mismatches += rep.mismatches.len();
            }
            Err(err) => {
                eprintln!("error running x86 SDM regression suite: {err:#}");
                return ExitCode::from(2);
            }
        }
    }

    if (cli.fuzz_cases > 0 || cli.fuzz_secs > 0) && cli.filter.is_none() {
        let families: Vec<String> = cli
            .families
            .as_deref()
            .map(|s| s.split(',').map(|x| x.trim().to_string()).collect())
            .unwrap_or_default();
        let cfg = X86ByteFuzzConfig {
            seed,
            num_cases: cli.fuzz_cases,
            duration: if cli.fuzz_secs > 0 {
                Some(Duration::from_secs(cli.fuzz_secs))
            } else {
                None
            },
            families,
            oracle_selection: selection,
            trace_diff: cli.trace_diff,
        };
        match run_x86_byte_fuzz_campaign(&mut bundle, &cfg) {
            Ok(rep) => {
                print_campaign_report(
                    &format!("x86-byte-fuzz seed=0x{seed:016x}"),
                    &rep,
                    cli.max_print,
                );
                total_cases += rep.counts.total_cases;
                total_mismatches += rep.mismatches.len();
                last_fuzz_report = Some(rep);
            }
            Err(err) => {
                eprintln!("error running x86 byte-level fuzz campaign: {err:#}");
                return ExitCode::from(2);
            }
        }
    }

    if let (Some(path), Some(rep)) = (cli.fuzz_report.as_ref(), last_fuzz_report.as_ref()) {
        match serde_json::to_string_pretty(rep) {
            Ok(json) => {
                if let Err(err) = fs::write(path, json) {
                    eprintln!("error writing fuzz report to {}: {err}", path.display());
                    return ExitCode::from(2);
                }
            }
            Err(err) => {
                eprintln!("error serializing fuzz report: {err}");
                return ExitCode::from(2);
            }
        }
    }

    println!("TOTAL: {total_cases} x86-64 cases checked | {total_mismatches} mismatches");
    if total_mismatches == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
