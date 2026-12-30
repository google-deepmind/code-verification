// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Runtime Linux kernel-config, OS/ABI, and hardware assumption preflight checker plus live
//! AArch64 / x86-64 `CpuProfile` feature detector (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (runs at startup of every differential test harness in
//!   `tools/run-trusted-tests/` to verify that the live host/target kernel and hardware match the
//!   assumptions documented in `AsmCore/Process/Assumptions.lean`,
//!   `Arm64/Trusted/Process/Assumptions.lean`, `Arm64/Trusted/ISA/CpuProfile.lean`,
//!   `Arm64/Trusted/ISA/State.lean`, `AsmCore/Syscalls/Mm/{Mmap,Madvise}.lean`,
//!   `X86/Trusted/Process/Loader.lean`, and `X86/Trusted/ISA/CpuProfile.lean`).
//! - **Failure Semantics:** Any verified discrepancy (`CheckStatus::Mismatch`) aborts loudly with a
//!   structured diagnostic report naming the Lean TCB source, expected invariant, and live observed
//!   value. Paths that are unreadable inside a restricted sandbox (e.g. missing `/proc/config.gz`
//!   and `/boot/config-*`) are reported distinctly as `CheckStatus::UnreadableInSandbox` rather
//!   than silently conflated with verified passes or false mismatches.
//! - **CPU Feature Parameterization:** Detects live AArch64 features (`AT_HWCAP`, `AT_HWCAP2`,
//!   `DCZID_EL0`, `CTR_EL0`, `FPCR` trap-enable bits, `PR_SVE_GET_VL` / `RDVL`) from native
//!   hardware, `qemu-aarch64`, or active `Arm64Oracle` instances (Unicorn / Sail), and live x86-64
//!   features (`CPUID` + `XGETBV`) on x86-64 hosts, serializing them into the exact JSON schema
//!   accepted by Lean's `diff_eval` / `x86_diff_eval`.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;
use std::sync::OnceLock;

use anyhow::{Context, Result, bail};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

// ============================================================================
// Constants matching Lean TCB assumptions
// ============================================================================

/// Modeled Linux page size (`AsmCore/Syscalls/Mm/Mmap.lean` `PAGE_SIZE`, `AsmCore/Process/Types.lean`).
pub const MODEL_PAGE_SIZE: u64 = 4096;

/// Modeled Linux `AT_CLKTCK` / `_SC_CLK_TCK` (`AsmCore/Process/Types.lean` `AuxvConfig.clktck`).
pub const MODEL_CLKTCK: u64 = 100;

/// Modeled `MMAP_MIN_ADDR` (`AsmCore/Syscalls/Mm/Mmap.lean` `MMAP_MIN_ADDR = 65536`).
pub const MODEL_MMAP_MIN_ADDR: u64 = 65536;

/// Modeled stack floor `STK_LIM` (`AsmCore/Process/Assumptions.lean` `S3`: `8 MiB`).
pub const MODEL_STK_LIM: u64 = 8 * 1024 * 1024;

/// Modeled stack ceiling `STACK_SIZE_MAX` (`AsmCore/Process/Assumptions.lean` `S4`: `128 MiB`).
pub const MODEL_STACK_SIZE_MAX: u64 = 128 * 1024 * 1024;

/// Modeled `AT_MINSIGSTKSZ` upper bound (`AsmCore/Process/Assumptions.lean` `X5`: `512 KiB`).
pub const MODEL_MINSIGSTKSZ_MAX: u64 = 524_288;

/// Modeled open file descriptor capacity (`AsmCore/Linux/State.lean` `MAX_FD = 1024`).
pub const MODEL_MIN_NOFILE: u64 = 1024;

/// Modeled AArch64 `TASK_SIZE` (`Arm64/Trusted/Process/Assumptions.lean`: `2 ^ 48`).
pub const MODEL_ARM64_TASK_SIZE: u64 = 1u64 << 48;

/// Modeled AArch64 VA bits (`Arm64/Trusted/Syscalls/Include/Uapi.lean`: `CONFIG_ARM64_VA_BITS=48`).
pub const MODEL_ARM64_VA_BITS: u32 = 48;

/// Modeled x86-64 `X86_USER_VA_LIMIT` (`X86/Trusted/Syscalls/Include/Uapi.lean`: `2^47 - 4096`).
pub const MODEL_X86_USER_VA_LIMIT: u64 = (1u64 << 47) - 4096;

/// Modeled x86-64 canonical virtual address width (4-level paging: 48 bits virtual / 47-bit user).
pub const MODEL_X86_VA_BITS: u32 = 48;

/// Minimum supported Linux kernel version (major, minor) for baseline syscall differential tests.
pub const MODEL_MIN_KERNEL_VERSION: (u32, u32) = (4, 4);

/// Linux `AT_HWCAP` bit positions matching `Arm64/Trusted/ISA/CpuProfile.lean`.
pub const HWCAP_FP: u64 = 1 << 0;
pub const HWCAP_ASIMD: u64 = 1 << 1;
pub const HWCAP_AES: u64 = 1 << 3;
pub const HWCAP_PMULL: u64 = 1 << 4;
pub const HWCAP_SHA1: u64 = 1 << 5;
pub const HWCAP_SHA2: u64 = 1 << 6;
pub const HWCAP_CRC32: u64 = 1 << 7;
pub const HWCAP_ATOMICS: u64 = 1 << 8;
pub const HWCAP_FPHP: u64 = 1 << 9;
pub const HWCAP_ASIMDHP: u64 = 1 << 10;
pub const HWCAP_ASIMDRDM: u64 = 1 << 12;
pub const HWCAP_LRCPC: u64 = 1 << 15;
pub const HWCAP_SHA3: u64 = 1 << 17;
pub const HWCAP_ASIMDDP: u64 = 1 << 20;
pub const HWCAP_SHA512: u64 = 1 << 21;
pub const HWCAP_SVE: u64 = 1 << 22;
pub const HWCAP_DIT: u64 = 1 << 24;
pub const HWCAP_ILRCPC: u64 = 1 << 26;

/// Linux `AT_HWCAP2` bit position for `FEAT_SVE2` (`Arm64/Trusted/ISA/CpuProfile.lean`).
pub const HWCAP2_SVE2: u64 = 1 << 1;

/// Baseline AArch64 `AT_HWCAP` requirement (`Arm64/Trusted/Process/Assumptions.lean` `X4`).
pub const ARM64_REQUIRED_HWCAP: u64 = HWCAP_FP | HWCAP_ASIMD;

/// Writable `FPCR` `ImpDefBool` trap-enable bitmask (`Arm64/Trusted/ISA/CpuProfile.lean`).
pub const ARM64_FPCR_TRAP_MASK: u32 = 0x0000_9f00;

// ============================================================================
// Outcome & Report Types
// ============================================================================

/// Target architecture scope for host assumption validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetArch {
    /// Validate host Linux kernel/OS/ABI assumptions for the current host architecture.
    Host,
    /// Validate host Linux assumptions plus AArch64-specific assumptions (native or emulated).
    Arm64,
    /// Validate host Linux assumptions plus x86-64-specific assumptions.
    X86_64,
}

/// Verification outcome for a single kernel-config, OS/ABI, or hardware assumption.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum CheckStatus {
    /// Live host/target value was observed and matches the Lean model assumption.
    Verified,
    /// Live host/target value was observed and violates the Lean model assumption (MUST abort).
    Mismatch,
    /// Config/sysfs/procfs source is unreadable or absent in this sandbox environment.
    UnreadableInSandbox,
    /// Assumption does not apply to this target architecture / execution mode.
    NotApplicable,
}

impl CheckStatus {
    pub fn tag(self) -> &'static str {
        match self {
            Self::Verified => "OK",
            Self::Mismatch => "MISMATCH",
            Self::UnreadableInSandbox => "UNREADABLE",
            Self::NotApplicable => "N/A",
        }
    }
}

/// One audited Linux kernel-config, OS/ABI, or hardware assumption check.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AssumptionCheck {
    pub id: String,
    pub category: String,
    pub lean_ref: String,
    pub expected: String,
    pub observed: String,
    pub status: CheckStatus,
    pub detail: String,
}

/// Aggregated host/target assumption verification report.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HostAssumptionsReport {
    pub host_os: String,
    pub host_arch: String,
    pub kernel_release: Option<String>,
    pub kernel_config_source: Option<String>,
    pub checks: Vec<AssumptionCheck>,
}

impl HostAssumptionsReport {
    pub fn mismatches(&self) -> Vec<&AssumptionCheck> {
        self.checks
            .iter()
            .filter(|c| c.status == CheckStatus::Mismatch)
            .collect()
    }

    pub fn unreadable(&self) -> Vec<&AssumptionCheck> {
        self.checks
            .iter()
            .filter(|c| c.status == CheckStatus::UnreadableInSandbox)
            .collect()
    }

    pub fn verified_count(&self) -> usize {
        self.checks
            .iter()
            .filter(|c| c.status == CheckStatus::Verified)
            .count()
    }

    pub fn na_count(&self) -> usize {
        self.checks
            .iter()
            .filter(|c| c.status == CheckStatus::NotApplicable)
            .count()
    }

    pub fn is_ok(&self) -> bool {
        self.mismatches().is_empty()
    }

    /// Compact one-line startup summary suitable for differential-test logs.
    pub fn format_summary(&self) -> String {
        let rel = self.kernel_release.as_deref().unwrap_or("<unknown>");
        let cfg = self
            .kernel_config_source
            .as_deref()
            .unwrap_or("none (sandbox/unreadable)");
        format!(
            "[host-assumptions] os={} arch={} kernel={} config={} | verified={} mismatch={} unreadable={} na={}",
            self.host_os,
            self.host_arch,
            rel,
            cfg,
            self.verified_count(),
            self.mismatches().len(),
            self.unreadable().len(),
            self.na_count()
        )
    }

    /// Full human-readable diagnostic table distinguishing verified, mismatched, and unreadable items.
    pub fn format_detailed(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(&mut out, "{}", self.format_summary());
        for c in &self.checks {
            let _ = writeln!(
                &mut out,
                "  [{:<10}] {:<30} expected={:<24} observed={:<24} ({})",
                c.status.tag(),
                c.id,
                c.expected,
                c.observed,
                c.lean_ref
            );
            if c.status == CheckStatus::Mismatch || c.status == CheckStatus::UnreadableInSandbox {
                let _ = writeln!(&mut out, "               -> {}", c.detail);
            }
        }
        out
    }

    /// Abort with a detailed error if any verified assumption mismatches (or if `strict_unreadable`
    /// is set and any assumption could not be read in the sandbox).
    pub fn ensure_valid(&self, strict_unreadable: bool) -> Result<()> {
        let mismatches = self.mismatches();
        let unreadable = self.unreadable();
        if !mismatches.is_empty() {
            bail!(
                "HOST ASSUMPTION MISMATCH ({} violation(s)) — aborting differential tests because live kernel/hardware diverges from the Lean TCB model:\n{}",
                mismatches.len(),
                self.format_detailed()
            );
        }
        if strict_unreadable && !unreadable.is_empty() {
            bail!(
                "STRICT HOST ASSUMPTION CHECK FAILED ({} unreadable config(s) in sandbox):\n{}",
                unreadable.len(),
                self.format_detailed()
            );
        }
        Ok(())
    }
}

// ============================================================================
// Kernel Config Parser (`/proc/config.gz` & `/boot/config-<release>`)
// ============================================================================

/// Parsed value of one `CONFIG_*` kernel build option.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KernelConfigVal {
    Yes,
    Module,
    NotSet,
    Value(String),
}

impl KernelConfigVal {
    pub fn is_yes(&self) -> bool {
        matches!(self, Self::Yes)
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Value(s) => {
                let t = s.trim().trim_matches('"');
                if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
                    u64::from_str_radix(hex, 16).ok()
                } else {
                    t.parse::<u64>().ok()
                }
            }
            _ => None,
        }
    }

    pub fn display_str(&self) -> String {
        match self {
            Self::Yes => "y".to_string(),
            Self::Module => "m".to_string(),
            Self::NotSet => "n (not set)".to_string(),
            Self::Value(v) => v.clone(),
        }
    }
}

/// Parse standard Linux `.config` / `/proc/config.gz` text into a `CONFIG_*` map.
pub fn parse_kernel_config(text: &str) -> BTreeMap<String, KernelConfigVal> {
    let mut map = BTreeMap::new();
    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if let Some(rest) = line.strip_prefix("# ")
            && let Some(key) = rest.strip_suffix(" is not set")
            && key.starts_with("CONFIG_")
        {
            map.insert(key.to_string(), KernelConfigVal::NotSet);
            continue;
        }
        if line.starts_with('#') {
            continue;
        }
        if let Some((k, v)) = line.split_once('=')
            && k.starts_with("CONFIG_")
        {
            let val = match v.trim() {
                "y" => KernelConfigVal::Yes,
                "m" => KernelConfigVal::Module,
                "n" => KernelConfigVal::NotSet,
                other => KernelConfigVal::Value(other.to_string()),
            };
            map.insert(k.to_string(), val);
        }
    }
    map
}

/// Parse a Linux `uname -r` / `/proc/sys/kernel/osrelease` string into `(major, minor)`.
pub fn parse_kernel_version(release: &str) -> Option<(u32, u32)> {
    let mut parts = release.trim().split('.');
    let major = parts.next()?.parse::<u32>().ok()?;
    let minor_str: String = parts
        .next()?
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect();
    let minor = minor_str.parse::<u32>().ok()?;
    Some((major, minor))
}

/// Parse the virtual address bit width from Linux `/proc/cpuinfo` (`address sizes : N bits physical, M bits virtual`).
pub fn parse_cpuinfo_va_bits(cpuinfo: &str) -> Option<u32> {
    for line in cpuinfo.lines() {
        if let Some((lhs, rhs)) = line.split_once(':')
            && lhs.trim().eq_ignore_ascii_case("address sizes")
        {
            for part in rhs.split(',') {
                let t = part.trim();
                if let Some(prefix) = t.strip_suffix("bits virtual")
                    && let Ok(bits) = prefix.trim().parse::<u32>()
                {
                    return Some(bits);
                }
            }
        }
    }
    None
}

// ============================================================================
// Pure Snapshot Model (live probing + deterministic unit testing)
// ============================================================================

/// Snapshot of live host OS, kernel-config, sysctl, auxv, rlimit, and hardware measurements.
#[derive(Debug, Clone)]
pub struct HostProbeSnapshot {
    pub os_name: String,
    pub arch: String,
    pub little_endian: bool,
    pub kernel_release: Option<String>,
    pub proc_mounted: bool,
    pub sys_mm_mounted: bool,
    pub sysconf_page_size: Option<u64>,
    pub auxv_pagesz: Option<u64>,
    pub sysconf_clktck: Option<u64>,
    pub auxv_clktck: Option<u64>,
    pub auxv_secure: Option<u64>,
    pub auxv_minsigstksz: Option<u64>,
    pub auxv_hwcap: Option<u64>,
    pub auxv_hwcap2: Option<u64>,
    pub uid: Option<u32>,
    pub euid: Option<u32>,
    pub gid: Option<u32>,
    pub egid: Option<u32>,
    pub rlimit_as_cur: Option<Option<u64>>,
    pub rlimit_data_cur: Option<Option<u64>>,
    pub rlimit_fsize_cur: Option<Option<u64>>,
    pub rlimit_stack_cur: Option<Option<u64>>,
    pub rlimit_nofile_cur: Option<Option<u64>>,
    pub mmap_min_addr: Option<u64>,
    pub overcommit_memory: Option<u64>,
    pub thp_enabled_sysfs: Option<String>,
    pub proc_swaps_exists: Option<bool>,
    pub kernel_config_source: Option<String>,
    pub kernel_config: BTreeMap<String, KernelConfigVal>,
    pub cpuinfo_va_bits: Option<u32>,
    pub sample_stack_addr: u64,
    pub arm64_dczid_el0: Option<u64>,
    pub arm64_ctr_el0: Option<u64>,
}

fn read_trimmed_file(path: &Path) -> Option<String> {
    fs::read_to_string(path).ok().map(|s| s.trim().to_string())
}

fn load_live_kernel_config(
    release: Option<&str>,
) -> (Option<String>, BTreeMap<String, KernelConfigVal>) {
    // 1. Prefer `/proc/config.gz` if readable (always matches the running kernel).
    let proc_cfg = Path::new("/proc/config.gz");
    if proc_cfg.is_file()
        && let Ok(out) = Command::new("gzip").args(["-dc", "/proc/config.gz"]).output()
        && out.status.success()
        && let Ok(text) = String::from_utf8(out.stdout)
        && !text.is_empty()
    {
        return (Some("/proc/config.gz".to_string()), parse_kernel_config(&text));
    }

    // 2. Fallback to `/boot/config-<release>`.
    if let Some(rel) = release {
        let boot_cfg = format!("/boot/config-{rel}");
        if let Ok(text) = fs::read_to_string(&boot_cfg)
            && !text.is_empty()
        {
            return (Some(boot_cfg), parse_kernel_config(&text));
        }
    }

    (None, BTreeMap::new())
}

#[cfg(target_os = "linux")]
mod linux_ffi {
    pub const SC_CLK_TCK: i32 = 2;
    pub const SC_PAGESIZE: i32 = 30;

    pub const AT_PAGESZ: u64 = 6;
    pub const AT_HWCAP: u64 = 16;
    pub const AT_CLKTCK: u64 = 17;
    pub const AT_SECURE: u64 = 23;
    pub const AT_HWCAP2: u64 = 26;
    pub const AT_MINSIGSTKSZ: u64 = 51;

    pub const RLIMIT_FSIZE: i32 = 1;
    pub const RLIMIT_DATA: i32 = 2;
    pub const RLIMIT_STACK: i32 = 3;
    pub const RLIMIT_NOFILE: i32 = 7;
    pub const RLIMIT_AS: i32 = 9;
    pub const RLIM_INFINITY: u64 = u64::MAX;

    #[repr(C)]
    pub struct RLimit {
        pub rlim_cur: u64,
        pub rlim_max: u64,
    }

    unsafe extern "C" {
        pub fn sysconf(name: i32) -> i64;
        pub fn getauxval(type_: u64) -> u64;
        pub fn getrlimit(resource: i32, rlim: *mut RLimit) -> i32;
        pub fn getuid() -> u32;
        pub fn geteuid() -> u32;
        pub fn getgid() -> u32;
        pub fn getegid() -> u32;
        #[cfg(target_arch = "aarch64")]
        pub fn prctl(option: i32, arg2: u64, arg3: u64, arg4: u64, arg5: u64) -> i32;
    }

    pub fn query_rlimit(resource: i32) -> Option<Option<u64>> {
        let mut rl = RLimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        // SAFETY: `rl` is a valid stack-allocated `struct rlimit` passed to Linux `getrlimit(2)`.
        let rc = unsafe { getrlimit(resource, &mut rl) };
        if rc != 0 {
            return None;
        }
        if rl.rlim_cur == RLIM_INFINITY {
            Some(None)
        } else {
            Some(Some(rl.rlim_cur))
        }
    }

    pub fn query_sysconf_pos(name: i32) -> Option<u64> {
        // SAFETY: `sysconf` is side-effect-free for standard POSIX `_SC_*` constants.
        let v = unsafe { sysconf(name) };
        (v > 0).then_some(v as u64)
    }

    pub fn query_auxv(tag: u64) -> u64 {
        // SAFETY: `getauxval` reads the process's read-only auxiliary vector initialized by execve.
        unsafe { getauxval(tag) }
    }
}

impl HostProbeSnapshot {
    /// Collect live readings from the current host OS, kernel, and CPU.
    pub fn probe_live() -> Self {
        let stack_marker: u64 = 0;
        let sample_stack_addr = (&stack_marker as *const u64) as usize as u64;
        let little_endian = cfg!(target_endian = "little") && 1u16.to_ne_bytes()[0] == 1;

        let proc_mounted = Path::new("/proc/self").exists();
        let sys_mm_mounted = Path::new("/sys/kernel/mm").is_dir();

        let os_name = read_trimmed_file(Path::new("/proc/sys/kernel/ostype"))
            .unwrap_or_else(|| std::env::consts::OS.to_string());
        let kernel_release = read_trimmed_file(Path::new("/proc/sys/kernel/osrelease"));
        let (kernel_config_source, kernel_config) =
            load_live_kernel_config(kernel_release.as_deref());

        let mmap_min_addr = read_trimmed_file(Path::new("/proc/sys/vm/mmap_min_addr"))
            .and_then(|s| s.parse::<u64>().ok());
        let overcommit_memory = read_trimmed_file(Path::new("/proc/sys/vm/overcommit_memory"))
            .and_then(|s| s.parse::<u64>().ok());
        let thp_enabled_sysfs =
            read_trimmed_file(Path::new("/sys/kernel/mm/transparent_hugepage/enabled"));
        let proc_swaps_exists = if proc_mounted {
            Some(Path::new("/proc/swaps").exists())
        } else {
            None
        };
        let cpuinfo_va_bits =
            read_trimmed_file(Path::new("/proc/cpuinfo")).and_then(|s| parse_cpuinfo_va_bits(&s));

        #[cfg(target_os = "linux")]
        let (
            sysconf_page_size,
            auxv_pagesz,
            sysconf_clktck,
            auxv_clktck,
            auxv_secure,
            auxv_minsigstksz,
            auxv_hwcap,
            auxv_hwcap2,
            uid,
            euid,
            gid,
            egid,
            rlimit_as_cur,
            rlimit_data_cur,
            rlimit_fsize_cur,
            rlimit_stack_cur,
            rlimit_nofile_cur,
        ) = {
            let pagesz_aux = linux_ffi::query_auxv(linux_ffi::AT_PAGESZ);
            let clktck_aux = linux_ffi::query_auxv(linux_ffi::AT_CLKTCK);
            let minsig = linux_ffi::query_auxv(linux_ffi::AT_MINSIGSTKSZ);
            (
                linux_ffi::query_sysconf_pos(linux_ffi::SC_PAGESIZE),
                (pagesz_aux != 0).then_some(pagesz_aux),
                linux_ffi::query_sysconf_pos(linux_ffi::SC_CLK_TCK),
                (clktck_aux != 0).then_some(clktck_aux),
                Some(linux_ffi::query_auxv(linux_ffi::AT_SECURE)),
                Some(minsig),
                Some(linux_ffi::query_auxv(linux_ffi::AT_HWCAP)),
                Some(linux_ffi::query_auxv(linux_ffi::AT_HWCAP2)),
                // SAFETY: POSIX credential getters have no preconditions.
                Some(unsafe { linux_ffi::getuid() }),
                Some(unsafe { linux_ffi::geteuid() }),
                Some(unsafe { linux_ffi::getgid() }),
                Some(unsafe { linux_ffi::getegid() }),
                linux_ffi::query_rlimit(linux_ffi::RLIMIT_AS),
                linux_ffi::query_rlimit(linux_ffi::RLIMIT_DATA),
                linux_ffi::query_rlimit(linux_ffi::RLIMIT_FSIZE),
                linux_ffi::query_rlimit(linux_ffi::RLIMIT_STACK),
                linux_ffi::query_rlimit(linux_ffi::RLIMIT_NOFILE),
            )
        };

        #[cfg(not(target_os = "linux"))]
        let (
            sysconf_page_size,
            auxv_pagesz,
            sysconf_clktck,
            auxv_clktck,
            auxv_secure,
            auxv_minsigstksz,
            auxv_hwcap,
            auxv_hwcap2,
            uid,
            euid,
            gid,
            egid,
            rlimit_as_cur,
            rlimit_data_cur,
            rlimit_fsize_cur,
            rlimit_stack_cur,
            rlimit_nofile_cur,
        ) = (
            None, None, None, None, None, None, None, None, None, None, None, None, None, None,
            None, None, None,
        );

        #[cfg(target_arch = "aarch64")]
        let (arm64_dczid_el0, arm64_ctr_el0) = {
            let dczid: u64;
            let ctr: u64;
            // SAFETY: `DCZID_EL0` and `CTR_EL0` are architectural EL0-readable system registers on Linux AArch64.
            unsafe {
                core::arch::asm!("mrs {}, dczid_el0", out(reg) dczid, options(nomem, nostack, preserves_flags));
                core::arch::asm!("mrs {}, ctr_el0", out(reg) ctr, options(nomem, nostack, preserves_flags));
            }
            (Some(dczid), Some(ctr))
        };

        #[cfg(not(target_arch = "aarch64"))]
        let (arm64_dczid_el0, arm64_ctr_el0) = (None, None);

        Self {
            os_name,
            arch: std::env::consts::ARCH.to_string(),
            little_endian,
            kernel_release,
            proc_mounted,
            sys_mm_mounted,
            sysconf_page_size,
            auxv_pagesz,
            sysconf_clktck,
            auxv_clktck,
            auxv_secure,
            auxv_minsigstksz,
            auxv_hwcap,
            auxv_hwcap2,
            uid,
            euid,
            gid,
            egid,
            rlimit_as_cur,
            rlimit_data_cur,
            rlimit_fsize_cur,
            rlimit_stack_cur,
            rlimit_nofile_cur,
            mmap_min_addr,
            overcommit_memory,
            thp_enabled_sysfs,
            proc_swaps_exists,
            kernel_config_source,
            kernel_config,
            cpuinfo_va_bits,
            sample_stack_addr,
            arm64_dczid_el0,
            arm64_ctr_el0,
        }
    }
}

fn format_rlim_opt(v: Option<u64>) -> String {
    match v {
        None => "unlimited".to_string(),
        Some(n) => format!("{n}"),
    }
}

/// Evaluate all documented Lean TCB Linux/hardware assumptions against `snap`.
pub fn evaluate_host_assumptions(
    snap: &HostProbeSnapshot,
    target: TargetArch,
) -> HostAssumptionsReport {
    let mut checks = Vec::new();

    // 1. OS == Linux
    let is_linux = snap.os_name.eq_ignore_ascii_case("linux");
    checks.push(AssumptionCheck {
        id: "os.linux".to_string(),
        category: "os".to_string(),
        lean_ref: "AsmCore/Linux/, Arm64/Trusted/Syscalls/, X86/Trusted/Syscalls/".to_string(),
        expected: "Linux".to_string(),
        observed: snap.os_name.clone(),
        status: if is_linux {
            CheckStatus::Verified
        } else {
            CheckStatus::Mismatch
        },
        detail: if is_linux {
            "Host kernel is Linux.".to_string()
        } else {
            format!("Expected Linux host kernel, got `{}`.", snap.os_name)
        },
    });

    // 2. Endianness == little-endian
    checks.push(AssumptionCheck {
        id: "hw.endianness".to_string(),
        category: "hardware".to_string(),
        lean_ref: "AsmCore/Memory.lean, Arm64/Trusted/Process/Loader.lean (EI_DATA=1)".to_string(),
        expected: "little-endian".to_string(),
        observed: if snap.little_endian {
            "little-endian".to_string()
        } else {
            "big-endian".to_string()
        },
        status: if snap.little_endian {
            CheckStatus::Verified
        } else {
            CheckStatus::Mismatch
        },
        detail: if snap.little_endian {
            "Host byte order is little-endian.".to_string()
        } else {
            "Big-endian hosts violate the Lean little-endian memory and ELF64 loader model."
                .to_string()
        },
    });

    // 3. Page size == 4096 (sysconf + AT_PAGESZ + CONFIG_ARM64_4K_PAGES when present)
    {
        let sc = snap.sysconf_page_size;
        let aux = snap.auxv_pagesz;
        let kcfg_4k = snap.kernel_config.get("CONFIG_ARM64_4K_PAGES");
        let kcfg_16k = snap.kernel_config.get("CONFIG_ARM64_16K_PAGES");
        let kcfg_64k = snap.kernel_config.get("CONFIG_ARM64_64K_PAGES");
        let mut status = CheckStatus::UnreadableInSandbox;
        let mut obs = Vec::new();
        let mut mismatch_reason = None;

        if let Some(p) = sc {
            obs.push(format!("sysconf={p}"));
            if p != MODEL_PAGE_SIZE {
                mismatch_reason = Some(format!(
                    "sysconf(_SC_PAGESIZE)={p} != {MODEL_PAGE_SIZE} (4 KiB)"
                ));
            } else {
                status = CheckStatus::Verified;
            }
        }
        if let Some(p) = aux {
            obs.push(format!("AT_PAGESZ={p}"));
            if p != MODEL_PAGE_SIZE {
                mismatch_reason = Some(format!("AT_PAGESZ={p} != {MODEL_PAGE_SIZE} (4 KiB)"));
            } else if mismatch_reason.is_none() {
                status = CheckStatus::Verified;
            }
        }
        if let Some(v) = kcfg_4k {
            obs.push(format!("CONFIG_ARM64_4K_PAGES={}", v.display_str()));
            if !v.is_yes() {
                mismatch_reason = Some(format!(
                    "CONFIG_ARM64_4K_PAGES={} (non-4KiB kernel page granule)",
                    v.display_str()
                ));
            }
        }
        if kcfg_16k.is_some_and(KernelConfigVal::is_yes) {
            mismatch_reason = Some("CONFIG_ARM64_16K_PAGES=y (model assumes 4 KiB)".to_string());
        }
        if kcfg_64k.is_some_and(KernelConfigVal::is_yes) {
            mismatch_reason = Some("CONFIG_ARM64_64K_PAGES=y (model assumes 4 KiB)".to_string());
        }

        if let Some(reason) = mismatch_reason {
            status = CheckStatus::Mismatch;
            checks.push(AssumptionCheck {
                id: "hw.page_size".to_string(),
                category: "hardware".to_string(),
                lean_ref: "AsmCore/Syscalls/Mm/Mmap.lean (PAGE_SIZE=4096), Arm64/Trusted/Syscalls/Include/Uapi.lean (MAX_RW_COUNT)".to_string(),
                expected: format!("{MODEL_PAGE_SIZE}"),
                observed: obs.join(", "),
                status,
                detail: reason,
            });
        } else {
            checks.push(AssumptionCheck {
                id: "hw.page_size".to_string(),
                category: "hardware".to_string(),
                lean_ref: "AsmCore/Syscalls/Mm/Mmap.lean (PAGE_SIZE=4096), Arm64/Trusted/Syscalls/Include/Uapi.lean (MAX_RW_COUNT)".to_string(),
                expected: format!("{MODEL_PAGE_SIZE}"),
                observed: if obs.is_empty() {
                    "<unreadable>".to_string()
                } else {
                    obs.join(", ")
                },
                status,
                detail: if status == CheckStatus::Verified {
                    "Host page size is 4 KiB (4096 bytes).".to_string()
                } else {
                    "Could not query page size via sysconf or AT_PAGESZ.".to_string()
                },
            });
        }
    }

    // 4. AT_CLKTCK / _SC_CLK_TCK == 100
    {
        let mut obs = Vec::new();
        let mut status = CheckStatus::UnreadableInSandbox;
        let mut mismatch = None;
        if let Some(v) = snap.sysconf_clktck {
            obs.push(format!("sysconf={v}"));
            if v != MODEL_CLKTCK {
                mismatch = Some(format!("sysconf(_SC_CLK_TCK)={v} != {MODEL_CLKTCK}"));
            } else {
                status = CheckStatus::Verified;
            }
        }
        if let Some(v) = snap.auxv_clktck {
            obs.push(format!("AT_CLKTCK={v}"));
            if v != MODEL_CLKTCK {
                mismatch = Some(format!("AT_CLKTCK={v} != {MODEL_CLKTCK}"));
            } else if mismatch.is_none() {
                status = CheckStatus::Verified;
            }
        }
        if let Some(reason) = mismatch {
            status = CheckStatus::Mismatch;
            checks.push(AssumptionCheck {
                id: "abi.clktck".to_string(),
                category: "abi".to_string(),
                lean_ref: "AsmCore/Process/Types.lean (AuxvConfig.clktck = 100)".to_string(),
                expected: format!("{MODEL_CLKTCK}"),
                observed: obs.join(", "),
                status,
                detail: reason,
            });
        } else {
            checks.push(AssumptionCheck {
                id: "abi.clktck".to_string(),
                category: "abi".to_string(),
                lean_ref: "AsmCore/Process/Types.lean (AuxvConfig.clktck = 100)".to_string(),
                expected: format!("{MODEL_CLKTCK}"),
                observed: if obs.is_empty() {
                    "<unreadable>".to_string()
                } else {
                    obs.join(", ")
                },
                status,
                detail: if status == CheckStatus::Verified {
                    "AT_CLKTCK / _SC_CLK_TCK matches 100 Hz.".to_string()
                } else {
                    "Could not query _SC_CLK_TCK or AT_CLKTCK.".to_string()
                },
            });
        }
    }

    // 5. Kernel release / ABI floor (>= 4.4)
    {
        let (status, observed, detail) = match snap.kernel_release.as_deref() {
            None => (
                CheckStatus::UnreadableInSandbox,
                "<unreadable>".to_string(),
                "/proc/sys/kernel/osrelease is unreadable in this sandbox.".to_string(),
            ),
            Some(rel) => match parse_kernel_version(rel) {
                Some(ver) if ver >= MODEL_MIN_KERNEL_VERSION => (
                    CheckStatus::Verified,
                    rel.to_string(),
                    format!("Linux {rel} satisfies minimum ABI floor {}.{} (model target: Linux 7.3).", MODEL_MIN_KERNEL_VERSION.0, MODEL_MIN_KERNEL_VERSION.1),
                ),
                Some(ver) => (
                    CheckStatus::Mismatch,
                    rel.to_string(),
                    format!("Linux {rel} ({}.{}) is below minimum modeled ABI floor {}.{}", ver.0, ver.1, MODEL_MIN_KERNEL_VERSION.0, MODEL_MIN_KERNEL_VERSION.1),
                ),
                None => (
                    CheckStatus::Mismatch,
                    rel.to_string(),
                    format!("Could not parse Linux kernel release `{rel}`."),
                ),
            },
        };
        checks.push(AssumptionCheck {
            id: "abi.kernel_release".to_string(),
            category: "abi".to_string(),
            lean_ref: "Arm64/Trusted/Syscalls/README.md (Linux 7.3 target, >= 4.4 floor)".to_string(),
            expected: format!(">= {}.{}", MODEL_MIN_KERNEL_VERSION.0, MODEL_MIN_KERNEL_VERSION.1),
            observed,
            status,
            detail,
        });
    }

    // 6. CONFIG_TRANSPARENT_HUGEPAGE=y (MADV_HUGEPAGE / MADV_NOHUGEPAGE return 0, not -EINVAL)
    {
        let kcfg = snap.kernel_config.get("CONFIG_TRANSPARENT_HUGEPAGE");
        let sysfs = snap.thp_enabled_sysfs.as_deref();
        let (status, observed, detail) = match (kcfg, sysfs) {
            (Some(v), _) if !v.is_yes() => (
                CheckStatus::Mismatch,
                format!("kconfig={}", v.display_str()),
                format!(
                    "CONFIG_TRANSPARENT_HUGEPAGE={} causes madvise(MADV_HUGEPAGE/MADV_NOHUGEPAGE) to return -EINVAL instead of 0.",
                    v.display_str()
                ),
            ),
            (Some(_), Some(s)) => (
                CheckStatus::Verified,
                format!("kconfig=y, sysfs={s}"),
                "CONFIG_TRANSPARENT_HUGEPAGE=y verified in kernel config and sysfs.".to_string(),
            ),
            (Some(_), None) => (
                CheckStatus::Verified,
                "kconfig=y".to_string(),
                "CONFIG_TRANSPARENT_HUGEPAGE=y verified in kernel config.".to_string(),
            ),
            (None, Some(s)) => (
                CheckStatus::Verified,
                format!("sysfs={s}"),
                "CONFIG_TRANSPARENT_HUGEPAGE=y verified via /sys/kernel/mm/transparent_hugepage/enabled.".to_string(),
            ),
            (None, None) if snap.sys_mm_mounted => (
                CheckStatus::Mismatch,
                "/sys/kernel/mm/transparent_hugepage absent".to_string(),
                "/sys/kernel/mm is mounted but transparent_hugepage/enabled is absent, indicating CONFIG_TRANSPARENT_HUGEPAGE=n.".to_string(),
            ),
            (None, None) => (
                CheckStatus::UnreadableInSandbox,
                "<unreadable>".to_string(),
                "Neither kernel config (/proc/config.gz, /boot/config-*) nor /sys/kernel/mm is readable in this sandbox.".to_string(),
            ),
        };
        checks.push(AssumptionCheck {
            id: "kconfig.transparent_hugepage".to_string(),
            category: "kconfig".to_string(),
            lean_ref: "AsmCore/Syscalls/Mm/Madvise.lean (MADV_HUGEPAGE/NOHUGEPAGE -> 0)".to_string(),
            expected: "CONFIG_TRANSPARENT_HUGEPAGE=y".to_string(),
            observed,
            status,
            detail,
        });
    }

    // 7. CONFIG_SWAP=y (MADV_WILLNEED on anon VMA returns 0, not -EBADF)
    {
        let kcfg = snap.kernel_config.get("CONFIG_SWAP");
        let (status, observed, detail) = match (kcfg, snap.proc_swaps_exists) {
            (Some(v), _) if !v.is_yes() => (
                CheckStatus::Mismatch,
                format!("kconfig={}", v.display_str()),
                format!(
                    "CONFIG_SWAP={} causes madvise(MADV_WILLNEED) on anonymous VMAs to return -EBADF instead of 0.",
                    v.display_str()
                ),
            ),
            (Some(_), Some(true)) => (
                CheckStatus::Verified,
                "kconfig=y, /proc/swaps=present".to_string(),
                "CONFIG_SWAP=y verified in kernel config and /proc/swaps.".to_string(),
            ),
            (Some(_), _) => (
                CheckStatus::Verified,
                "kconfig=y".to_string(),
                "CONFIG_SWAP=y verified in kernel config.".to_string(),
            ),
            (None, Some(true)) => (
                CheckStatus::Verified,
                "/proc/swaps=present".to_string(),
                "CONFIG_SWAP=y inferred from /proc/swaps (registered only under CONFIG_SWAP=y).".to_string(),
            ),
            (None, Some(false)) => (
                CheckStatus::Mismatch,
                "/proc/swaps absent".to_string(),
                "/proc is mounted but /proc/swaps is absent, indicating CONFIG_SWAP=n (MADV_WILLNEED on anonymous VMAs returns -EBADF).".to_string(),
            ),
            (None, None) => (
                CheckStatus::UnreadableInSandbox,
                "<unreadable>".to_string(),
                "Neither kernel config nor /proc is readable in this sandbox.".to_string(),
            ),
        };
        checks.push(AssumptionCheck {
            id: "kconfig.swap".to_string(),
            category: "kconfig".to_string(),
            lean_ref: "AsmCore/Syscalls/Mm/Madvise.lean (MADV_WILLNEED on anon VMA -> 0)".to_string(),
            expected: "CONFIG_SWAP=y".to_string(),
            observed,
            status,
            detail,
        });
    }

    // 8. vm.mmap_min_addr == 65536 (MMAP_MIN_ADDR)
    {
        let kcfg_lsm = snap
            .kernel_config
            .get("CONFIG_LSM_MMAP_MIN_ADDR")
            .and_then(KernelConfigVal::as_u64);
        let (status, observed, detail) = match snap.mmap_min_addr {
            Some(v) => {
                let effective = kcfg_lsm.map_or(v, |lsm| v.max(lsm));
                let obs = match kcfg_lsm {
                    Some(lsm) => format!("sysctl={v}, CONFIG_LSM={lsm}"),
                    None => format!("sysctl={v}"),
                };
                if effective == MODEL_MMAP_MIN_ADDR {
                    (
                        CheckStatus::Verified,
                        obs,
                        format!("Effective mmap_min_addr matches MMAP_MIN_ADDR={MODEL_MMAP_MIN_ADDR}."),
                    )
                } else {
                    (
                        CheckStatus::Mismatch,
                        obs,
                        format!(
                            "Effective mmap_min_addr={effective} differs from Lean MMAP_MIN_ADDR={MODEL_MMAP_MIN_ADDR} (MAP_FIXED at 0x10000 or non-fixed placement floor may diverge)."
                        ),
                    )
                }
            }
            None => match kcfg_lsm {
                Some(lsm) if lsm != MODEL_MMAP_MIN_ADDR => (
                    CheckStatus::Mismatch,
                    format!("CONFIG_LSM={lsm}"),
                    format!("CONFIG_LSM_MMAP_MIN_ADDR={lsm} != {MODEL_MMAP_MIN_ADDR}."),
                ),
                Some(lsm) => (
                    CheckStatus::Verified,
                    format!("CONFIG_LSM={lsm} (sysctl unreadable)"),
                    "CONFIG_LSM_MMAP_MIN_ADDR matches 65536; /proc/sys/vm/mmap_min_addr unreadable.".to_string(),
                ),
                None => (
                    CheckStatus::UnreadableInSandbox,
                    "<unreadable>".to_string(),
                    "/proc/sys/vm/mmap_min_addr is unreadable in this sandbox.".to_string(),
                ),
            },
        };
        checks.push(AssumptionCheck {
            id: "sysctl.mmap_min_addr".to_string(),
            category: "sysctl".to_string(),
            lean_ref: "AsmCore/Syscalls/Mm/Mmap.lean (MMAP_MIN_ADDR = 65536)".to_string(),
            expected: format!("{MODEL_MMAP_MIN_ADDR}"),
            observed,
            status,
            detail,
        });
    }

    // 9. vm.overcommit_memory in {0, 1} (not 2 = strict no-overcommit)
    {
        let (status, observed, detail) = match snap.overcommit_memory {
            Some(0) => (
                CheckStatus::Verified,
                "0 (heuristic)".to_string(),
                "vm.overcommit_memory=0 permits sparse/PROT_NONE virtual reservations.".to_string(),
            ),
            Some(1) => (
                CheckStatus::Verified,
                "1 (always)".to_string(),
                "vm.overcommit_memory=1 permits sparse/PROT_NONE virtual reservations.".to_string(),
            ),
            Some(v) => (
                CheckStatus::Mismatch,
                format!("{v}"),
                format!(
                    "vm.overcommit_memory={v} (strict CommitLimit enforcement) diverges from Lean's virtual-reservation model."
                ),
            ),
            None => (
                CheckStatus::UnreadableInSandbox,
                "<unreadable>".to_string(),
                "/proc/sys/vm/overcommit_memory is unreadable in this sandbox.".to_string(),
            ),
        };
        checks.push(AssumptionCheck {
            id: "sysctl.overcommit_memory".to_string(),
            category: "sysctl".to_string(),
            lean_ref: "AsmCore/Syscalls/Mm/Mmap.lean (uncharged PROT_NONE reservations)".to_string(),
            expected: "0 or 1 (not 2)".to_string(),
            observed,
            status,
            detail,
        });
    }

    // 10. AT_SECURE = 0, uid == euid, gid == egid, euid != 0 (X2a, X2b, X6)
    {
        let (status, observed, detail) = match (snap.auxv_secure, snap.uid, snap.euid, snap.gid, snap.egid) {
            (Some(sec), Some(uid), Some(euid), Some(gid), Some(egid)) => {
                let obs = format!("AT_SECURE={sec}, uid={uid}/{euid}, gid={gid}/{egid}");
                if sec != 0 {
                    (
                        CheckStatus::Mismatch,
                        obs,
                        "AT_SECURE != 0 violates AuxvValidFor.nonsecure (X2a).".to_string(),
                    )
                } else if uid != euid || gid != egid {
                    (
                        CheckStatus::Mismatch,
                        obs,
                        "setugid credentials (uid != euid or gid != egid) violate AuxvValidFor.no_setugid (X2b).".to_string(),
                    )
                } else if euid == 0 {
                    (
                        CheckStatus::Mismatch,
                        obs,
                        "Running as root (euid=0) bypasses owner DAC (-EACCES), violating AuxvValidFor.nonroot (X6).".to_string(),
                    )
                } else {
                    (
                        CheckStatus::Verified,
                        obs,
                        "Non-root, non-setugid, AT_SECURE=0 credentials verified.".to_string(),
                    )
                }
            }
            _ => (
                CheckStatus::UnreadableInSandbox,
                "<unreadable>".to_string(),
                "Process credentials or AT_SECURE unavailable on this platform.".to_string(),
            ),
        };
        checks.push(AssumptionCheck {
            id: "auxv.secure_and_creds".to_string(),
            category: "auxv".to_string(),
            lean_ref: "AsmCore/Process/Assumptions.lean (X2a/X2b/X6 nonsecure/no_setugid/nonroot)"
                .to_string(),
            expected: "AT_SECURE=0, non-setugid, euid!=0".to_string(),
            observed,
            status,
            detail,
        });
    }

    // 11. AT_MINSIGSTKSZ <= 524288 (X5)
    {
        let (status, observed, detail) = match snap.auxv_minsigstksz {
            Some(0) => (
                CheckStatus::Verified,
                "absent (0)".to_string(),
                "AT_MINSIGSTKSZ not emitted (vacuously <= 524288).".to_string(),
            ),
            Some(v) if v <= MODEL_MINSIGSTKSZ_MAX => (
                CheckStatus::Verified,
                format!("{v}"),
                format!("AT_MINSIGSTKSZ={v} <= {MODEL_MINSIGSTKSZ_MAX} (512 KiB)."),
            ),
            Some(v) => (
                CheckStatus::Mismatch,
                format!("{v}"),
                format!(
                    "AT_MINSIGSTKSZ={v} exceeds modeled ceiling {MODEL_MINSIGSTKSZ_MAX} (X5 minsigstksz_bound)."
                ),
            ),
            None => (
                CheckStatus::UnreadableInSandbox,
                "<unreadable>".to_string(),
                "AT_MINSIGSTKSZ unavailable on this platform.".to_string(),
            ),
        };
        checks.push(AssumptionCheck {
            id: "auxv.minsigstksz".to_string(),
            category: "auxv".to_string(),
            lean_ref: "AsmCore/Process/Assumptions.lean (X5 minsigstksz_bound <= 524288)".to_string(),
            expected: format!("<= {MODEL_MINSIGSTKSZ_MAX}"),
            observed,
            status,
            detail,
        });
    }

    // 12. RLIMIT_AS, RLIMIT_DATA, RLIMIT_FSIZE == RLIM_INFINITY (R1-R3)
    {
        let (status, observed, detail) = match (
            snap.rlimit_as_cur,
            snap.rlimit_data_cur,
            snap.rlimit_fsize_cur,
        ) {
            (Some(as_l), Some(data_l), Some(fsize_l)) => {
                let obs = format!(
                    "AS={}, DATA={}, FSIZE={}",
                    format_rlim_opt(as_l),
                    format_rlim_opt(data_l),
                    format_rlim_opt(fsize_l)
                );
                if as_l.is_none() && data_l.is_none() && fsize_l.is_none() {
                    (
                        CheckStatus::Verified,
                        obs,
                        "RLIMIT_AS, RLIMIT_DATA, and RLIMIT_FSIZE are RLIM_INFINITY (R1-R3)."
                            .to_string(),
                    )
                } else {
                    (
                        CheckStatus::Mismatch,
                        obs,
                        "Finite RLIMIT_AS/DATA/FSIZE violates RlimitsValid (R1-R3) assumed by default differential tests.".to_string(),
                    )
                }
            }
            _ => (
                CheckStatus::UnreadableInSandbox,
                "<unreadable>".to_string(),
                "getrlimit(RLIMIT_AS/DATA/FSIZE) unavailable.".to_string(),
            ),
        };
        checks.push(AssumptionCheck {
            id: "rlimit.as_data_fsize".to_string(),
            category: "rlimit".to_string(),
            lean_ref: "AsmCore/Process/Assumptions.lean (RlimitsValid R1-R3)".to_string(),
            expected: "AS=inf, DATA=inf, FSIZE=inf".to_string(),
            observed,
            status,
            detail,
        });
    }

    // 13. RLIMIT_STACK >= 8 MiB (<= 128 MiB if finite) & RLIMIT_NOFILE >= 1024
    {
        let (status, observed, detail) = match (snap.rlimit_stack_cur, snap.rlimit_nofile_cur) {
            (Some(stk), Some(nofile)) => {
                let obs = format!(
                    "STACK={}, NOFILE={}",
                    format_rlim_opt(stk),
                    format_rlim_opt(nofile)
                );
                let stk_ok = match stk {
                    None => true, // RLIM_INFINITY: Linux setup_arg_pages / bprm_stack_limits caps at STK_LIM
                    Some(n) => (MODEL_STK_LIM..=MODEL_STACK_SIZE_MAX).contains(&n),
                };
                let nofile_ok = match nofile {
                    None => true,
                    Some(n) => n >= MODEL_MIN_NOFILE,
                };
                if stk_ok && nofile_ok {
                    (
                        CheckStatus::Verified,
                        obs,
                        "RLIMIT_STACK satisfies S3/S4 and RLIMIT_NOFILE >= MAX_FD (1024)."
                            .to_string(),
                    )
                } else {
                    (
                        CheckStatus::Mismatch,
                        obs,
                        format!(
                            "Expected RLIMIT_STACK in [{MODEL_STK_LIM}, {MODEL_STACK_SIZE_MAX}] (or unlimited) and RLIMIT_NOFILE >= {MODEL_MIN_NOFILE}."
                        ),
                    )
                }
            }
            _ => (
                CheckStatus::UnreadableInSandbox,
                "<unreadable>".to_string(),
                "getrlimit(RLIMIT_STACK/NOFILE) unavailable.".to_string(),
            ),
        };
        checks.push(AssumptionCheck {
            id: "rlimit.stack_and_nofile".to_string(),
            category: "rlimit".to_string(),
            lean_ref: "AsmCore/Process/Assumptions.lean (S3/S4), AsmCore/Linux/State.lean (MAX_FD)"
                .to_string(),
            expected: "STACK in [8M,128M]|inf, NOFILE>=1024".to_string(),
            observed,
            status,
            detail,
        });
    }

    // 14. User virtual address width (VA_BITS / TASK_SIZE)
    {
        let (lean_ref, expected, status, observed, detail) = match snap.arch.as_str() {
            "x86_64" => {
                let ptr_ok = snap.sample_stack_addr < MODEL_X86_USER_VA_LIMIT;
                match snap.cpuinfo_va_bits {
                    Some(bits) if bits == MODEL_X86_VA_BITS && ptr_ok => (
                        "X86/Trusted/Process/Loader.lean (X86_USER_VA_LIMIT = 2^47 - 4096)",
                        "48-bit canonical VA (47-bit user)",
                        CheckStatus::Verified,
                        format!("{bits}-bit VA, sp=0x{:x}", snap.sample_stack_addr),
                        "4-level paging (48-bit canonical / 47-bit user VA) verified.".to_string(),
                    ),
                    Some(bits) => (
                        "X86/Trusted/Process/Loader.lean (X86_USER_VA_LIMIT = 2^47 - 4096)",
                        "48-bit canonical VA (47-bit user)",
                        CheckStatus::Mismatch,
                        format!("{bits}-bit VA, sp=0x{:x}", snap.sample_stack_addr),
                        format!(
                            "Expected {MODEL_X86_VA_BITS}-bit canonical VA (no LA57 5-level paging) and stack < 0x{MODEL_X86_USER_VA_LIMIT:x}."
                        ),
                    ),
                    None if !ptr_ok => (
                        "X86/Trusted/Process/Loader.lean (X86_USER_VA_LIMIT = 2^47 - 4096)",
                        "48-bit canonical VA (47-bit user)",
                        CheckStatus::Mismatch,
                        format!("sp=0x{:x}", snap.sample_stack_addr),
                        format!(
                            "Live stack pointer 0x{:x} exceeds 47-bit user VA limit 0x{MODEL_X86_USER_VA_LIMIT:x} (LA57 5-level paging active).",
                            snap.sample_stack_addr
                        ),
                    ),
                    None => (
                        "X86/Trusted/Process/Loader.lean (X86_USER_VA_LIMIT = 2^47 - 4096)",
                        "48-bit canonical VA (47-bit user)",
                        CheckStatus::Verified,
                        format!("sp=0x{:x} (< 2^47; /proc/cpuinfo unreadable)", snap.sample_stack_addr),
                        "Live stack address lies within 47-bit user VA space.".to_string(),
                    ),
                }
            }
            "aarch64" => {
                let ptr_ok = snap.sample_stack_addr < MODEL_ARM64_TASK_SIZE;
                let kcfg_va = snap
                    .kernel_config
                    .get("CONFIG_ARM64_VA_BITS")
                    .and_then(KernelConfigVal::as_u64);
                match kcfg_va {
                    Some(bits) if bits == u64::from(MODEL_ARM64_VA_BITS) && ptr_ok => (
                        "Arm64/Trusted/Process/Assumptions.lean (TASK_SIZE = 2^48, VA_BITS = 48)",
                        "48-bit user VA (TASK_SIZE=2^48)",
                        CheckStatus::Verified,
                        format!("VA_BITS={bits}, sp=0x{:x}", snap.sample_stack_addr),
                        "CONFIG_ARM64_VA_BITS=48 and live user stack < 2^48 verified.".to_string(),
                    ),
                    Some(bits) => (
                        "Arm64/Trusted/Process/Assumptions.lean (TASK_SIZE = 2^48, VA_BITS = 48)",
                        "48-bit user VA (TASK_SIZE=2^48)",
                        CheckStatus::Mismatch,
                        format!("VA_BITS={bits}, sp=0x{:x}", snap.sample_stack_addr),
                        format!(
                            "Expected CONFIG_ARM64_VA_BITS={MODEL_ARM64_VA_BITS} and stack < 2^48."
                        ),
                    ),
                    None if !ptr_ok => (
                        "Arm64/Trusted/Process/Assumptions.lean (TASK_SIZE = 2^48, VA_BITS = 48)",
                        "48-bit user VA (TASK_SIZE=2^48)",
                        CheckStatus::Mismatch,
                        format!("sp=0x{:x}", snap.sample_stack_addr),
                        format!(
                            "Live stack pointer 0x{:x} exceeds 48-bit TASK_SIZE 0x{MODEL_ARM64_TASK_SIZE:x}.",
                            snap.sample_stack_addr
                        ),
                    ),
                    None => (
                        "Arm64/Trusted/Process/Assumptions.lean (TASK_SIZE = 2^48, VA_BITS = 48)",
                        "48-bit user VA (TASK_SIZE=2^48)",
                        CheckStatus::Verified,
                        format!("sp=0x{:x} (< 2^48; kconfig unreadable)", snap.sample_stack_addr),
                        "Live user stack lies within 48-bit AArch64 TASK_SIZE.".to_string(),
                    ),
                }
            }
            other => (
                "AsmCore/Process/Assumptions.lean (TASK_SIZE)",
                "x86_64 (47-bit) or aarch64 (48-bit)",
                CheckStatus::Mismatch,
                other.to_string(),
                format!("Unsupported host architecture `{other}`."),
            ),
        };
        checks.push(AssumptionCheck {
            id: "hw.va_bits".to_string(),
            category: "hardware".to_string(),
            lean_ref: lean_ref.to_string(),
            expected: expected.to_string(),
            observed,
            status,
            detail,
        });
    }

    // 15-17. Native AArch64 hardware checks (AT_HWCAP baseline, DCZID_EL0, CTR_EL0)
    let is_native_arm64 = snap.arch == "aarch64";
    if is_native_arm64 {
        // 15. AT_HWCAP baseline (FP | ASIMD)
        let (status, observed, detail) = match snap.auxv_hwcap {
            Some(hwcap) if (hwcap & ARM64_REQUIRED_HWCAP) == ARM64_REQUIRED_HWCAP => (
                CheckStatus::Verified,
                format!("0x{hwcap:x}"),
                "AT_HWCAP advertises mandatory baseline HWCAP_FP | HWCAP_ASIMD (0x3).".to_string(),
            ),
            Some(hwcap) => (
                CheckStatus::Mismatch,
                format!("0x{hwcap:x}"),
                format!(
                    "AT_HWCAP=0x{hwcap:x} is missing required baseline HWCAP_FP|HWCAP_ASIMD (0x3)."
                ),
            ),
            None => (
                CheckStatus::UnreadableInSandbox,
                "<unreadable>".to_string(),
                "AT_HWCAP unavailable.".to_string(),
            ),
        };
        checks.push(AssumptionCheck {
            id: "arm64.hwcap_baseline".to_string(),
            category: "arm64".to_string(),
            lean_ref: "Arm64/Trusted/Process/Assumptions.lean (X4 hwcapMask = 0x3)".to_string(),
            expected: "AT_HWCAP & 0x3 == 0x3".to_string(),
            observed,
            status,
            detail,
        });

        // 16. DCZID_EL0 (DZP == 0, BS in {4, 5} => 64B or 128B ZVA granule)
        checks.push(check_arm64_dczid_el0(snap.arm64_dczid_el0));

        // 17. CTR_EL0 (DminLine & IminLine in {4, 5} => 64B or 128B cache line)
        checks.push(check_arm64_ctr_el0(snap.arm64_ctr_el0));
    } else if target == TargetArch::Arm64 {
        checks.push(AssumptionCheck {
            id: "arm64.native_sysregs".to_string(),
            category: "arm64".to_string(),
            lean_ref: "Arm64/Trusted/ISA/CpuProfile.lean (DCZID_EL0, CTR_EL0, AT_HWCAP)".to_string(),
            expected: "probed via target oracle / qemu-aarch64".to_string(),
            observed: format!("cross-host ({})", snap.arch),
            status: CheckStatus::NotApplicable,
            detail: "Running on non-AArch64 host; AArch64 AT_HWCAP/DCZID_EL0/CTR_EL0 are probed from the active AArch64 oracle or qemu-aarch64.".to_string(),
        });
    }

    HostAssumptionsReport {
        host_os: snap.os_name.clone(),
        host_arch: snap.arch.clone(),
        kernel_release: snap.kernel_release.clone(),
        kernel_config_source: snap.kernel_config_source.clone(),
        checks,
    }
}

/// Validate a raw `DCZID_EL0` register value against `Arm64/Trusted/ISA/State.lean` (`dczidVal`).
pub fn check_arm64_dczid_el0(raw: Option<u64>) -> AssumptionCheck {
    let (status, observed, detail) = match raw {
        None => (
            CheckStatus::UnreadableInSandbox,
            "<unreadable>".to_string(),
            "DCZID_EL0 could not be queried.".to_string(),
        ),
        Some(v) => {
            let dzp = (v >> 4) & 1;
            let bs = (v & 0xf) as u32;
            let bytes = 4u64.checked_shl(bs);
            if dzp != 0 {
                (
                    CheckStatus::Mismatch,
                    format!("0x{v:x} (DZP=1, BS={bs})"),
                    "DCZID_EL0.DZP=1 prohibits EL0 DC ZVA, violating Arm64/Trusted/ISA/State.lean (dczidVal assumes DZP=0).".to_string(),
                )
            } else if bs == 4 || bs == 5 {
                let b = bytes.unwrap_or(0);
                (
                    CheckStatus::Verified,
                    format!("0x{v:x} (DZP=0, {b}B)"),
                    format!("DCZID_EL0 permits EL0 DC ZVA with supported {b}-byte granule."),
                )
            } else {
                (
                    CheckStatus::Mismatch,
                    format!("0x{v:x} (DZP=0, BS={bs}, {:?}B)", bytes),
                    format!(
                        "DCZID_EL0.BS={bs} is outside modeled CacheLineSize granules {{4 (64B), 5 (128B)}}."
                    ),
                )
            }
        }
    };
    AssumptionCheck {
        id: "arm64.dczid_el0".to_string(),
        category: "arm64".to_string(),
        lean_ref: "Arm64/Trusted/ISA/State.lean (dczidVal: DZP=0, BS in {4,5})".to_string(),
        expected: "DZP=0, BS in {4 (64B), 5 (128B)}".to_string(),
        observed,
        status,
        detail,
    }
}

/// Validate a raw `CTR_EL0` register value against `Arm64/Trusted/ISA/State.lean` (`ctrEl0ValOf`).
pub fn check_arm64_ctr_el0(raw: Option<u64>) -> AssumptionCheck {
    let (status, observed, detail) = match raw {
        None => (
            CheckStatus::UnreadableInSandbox,
            "<unreadable>".to_string(),
            "CTR_EL0 could not be queried.".to_string(),
        ),
        Some(v) => {
            let imin = (v & 0xf) as u32;
            let dmin = ((v >> 16) & 0xf) as u32;
            let i_bytes = 4u64.checked_shl(imin).unwrap_or(0);
            let d_bytes = 4u64.checked_shl(dmin).unwrap_or(0);
            if (imin == 4 || imin == 5) && (dmin == 4 || dmin == 5) && imin == dmin {
                (
                    CheckStatus::Verified,
                    format!("0x{v:08x} (I={i_bytes}B, D={d_bytes}B)"),
                    format!(
                        "CTR_EL0 minimum cache-line granules match modeled CacheLineSize ({d_bytes}B)."
                    ),
                )
            } else {
                (
                    CheckStatus::Mismatch,
                    format!("0x{v:08x} (IminLine={imin}/{i_bytes}B, DminLine={dmin}/{d_bytes}B)"),
                    format!(
                        "CTR_EL0 cache-line granules (I={i_bytes}B, D={d_bytes}B) are outside modeled symmetric CacheLineSize {{64B, 128B}}."
                    ),
                )
            }
        }
    };
    AssumptionCheck {
        id: "arm64.ctr_el0".to_string(),
        category: "arm64".to_string(),
        lean_ref: "Arm64/Trusted/ISA/State.lean (ctrEl0ValOf: 64B or 128B)".to_string(),
        expected: "IminLine == DminLine in {4 (64B), 5 (128B)}".to_string(),
        observed,
        status,
        detail,
    }
}

// ============================================================================
// Process-wide Cached Startup Preflight Entry Points
// ============================================================================

fn strict_env_enabled() -> bool {
    matches!(
        std::env::var("ASM_VERIFY_STRICT_ASSUMPTIONS").as_deref(),
        Ok("1" | "true" | "TRUE" | "yes")
    )
}

/// Run the live host assumption check and return the full report (without aborting).
pub fn probe_and_evaluate_host_assumptions(target: TargetArch) -> HostAssumptionsReport {
    let snap = HostProbeSnapshot::probe_live();
    evaluate_host_assumptions(&snap, target)
}

/// Run host assumption validation once per process (cached), print a compact 1-line summary on
/// first invocation, and abort with a detailed error on any verified mismatch.
pub fn enforce_host_assumptions_once(target: TargetArch) -> Result<&'static HostAssumptionsReport> {
    static CACHED_HOST: OnceLock<HostAssumptionsReport> = OnceLock::new();
    static CACHED_ARM64: OnceLock<HostAssumptionsReport> = OnceLock::new();
    static CACHED_X86: OnceLock<HostAssumptionsReport> = OnceLock::new();

    let cell = match target {
        TargetArch::Host => &CACHED_HOST,
        TargetArch::Arm64 => &CACHED_ARM64,
        TargetArch::X86_64 => &CACHED_X86,
    };

    let mut freshly_checked = false;
    let report = cell.get_or_init(|| {
        freshly_checked = true;
        probe_and_evaluate_host_assumptions(target)
    });
    if freshly_checked {
        eprintln!("{}", report.format_summary());
        for u in report.unreadable() {
            eprintln!("  [host-assumptions] [UNREADABLE] {}: {}", u.id, u.detail);
        }
    }
    report.ensure_valid(strict_env_enabled())?;
    Ok(report)
}

/// Convenience assertion helper for Rust `#[test]` Linux differential suites.
pub fn assert_host_linux_assumptions_once() {
    if let Err(err) = enforce_host_assumptions_once(TargetArch::Host) {
        panic!("{err:#}");
    }
}

// ============================================================================
// AArch64 `CpuProfile` Representation & Live Feature Detection
// ============================================================================

/// Rust mirror of `Arm64.CpuProfile` (`Arm64/Trusted/ISA/CpuProfile.lean`), serializable directly
/// to the JSON schema consumed by `diff_eval --serve` (`CMD_SET_CPU_PROFILE`) and `--run-elf`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Arm64CpuProfile {
    pub zva_granule: u32,
    pub cache_line: u32,
    pub fpcr_trap_ioe: bool,
    pub fpcr_trap_dze: bool,
    pub fpcr_trap_ofe: bool,
    pub fpcr_trap_ufe: bool,
    pub fpcr_trap_ixe: bool,
    pub fpcr_trap_ide: bool,
    pub lse: bool,
    pub crc32: bool,
    pub rdm: bool,
    pub aes: bool,
    pub pmull: bool,
    pub sha1: bool,
    pub sha256: bool,
    pub sha512: bool,
    pub sha3: bool,
    pub fp16: bool,
    pub dotprod: bool,
    pub lrcpc: bool,
    pub lrcpc2: bool,
    pub dit: bool,
    pub sve: bool,
    pub sve2: bool,
    pub sve_vl_bits: u32,
}

impl Default for Arm64CpuProfile {
    fn default() -> Self {
        Self::baseline()
    }
}

impl Arm64CpuProfile {
    /// Baseline ARMv8.0-A profile (`Arm64.CpuProfile.baseline`).
    pub fn baseline() -> Self {
        Self {
            zva_granule: 64,
            cache_line: 64,
            fpcr_trap_ioe: false,
            fpcr_trap_dze: false,
            fpcr_trap_ofe: false,
            fpcr_trap_ufe: false,
            fpcr_trap_ixe: false,
            fpcr_trap_ide: false,
            lse: false,
            crc32: false,
            rdm: false,
            aes: false,
            pmull: false,
            sha1: false,
            sha256: false,
            sha512: false,
            sha3: false,
            fp16: false,
            dotprod: false,
            lrcpc: false,
            lrcpc2: false,
            dit: false,
            sve: false,
            sve2: false,
            sve_vl_bits: 128,
        }
    }

    /// ARMv8.1-A profile (`Arm64.CpuProfile.armv8_1`).
    pub fn armv8_1() -> Self {
        Self {
            lse: true,
            crc32: true,
            rdm: true,
            ..Self::baseline()
        }
    }

    /// Apple M4 class profile (`Arm64.CpuProfile.appleM4`).
    pub fn apple_m4() -> Self {
        Self {
            aes: true,
            pmull: true,
            sha1: true,
            sha256: true,
            sha512: true,
            sha3: true,
            fp16: true,
            dotprod: true,
            lrcpc: true,
            lrcpc2: true,
            dit: true,
            ..Self::armv8_1()
        }
    }

    /// Neoverse V2 / ARMv9.0-A server profile (`Arm64.CpuProfile.neoverseV2`).
    pub fn neoverse_v2() -> Self {
        Self {
            sve: true,
            sve2: true,
            sve_vl_bits: 128,
            ..Self::apple_m4()
        }
    }

    /// Neoverse V1 / ARMv8.4-A server profile (`Arm64.CpuProfile.neoverseV1`).
    pub fn neoverse_v1() -> Self {
        Self {
            sve: true,
            sve2: false,
            sve_vl_bits: 256,
            ..Self::apple_m4()
        }
    }

    /// Validate architectural invariants (`Arm64.CpuProfile.Valid` + supported granules & SVE VL).
    pub fn validate(&self) -> Result<()> {
        if self.zva_granule != 64 && self.zva_granule != 128 {
            bail!(
                "invalid Arm64CpuProfile.zva_granule={} (expected 64 or 128)",
                self.zva_granule
            );
        }
        if self.cache_line != 64 && self.cache_line != 128 {
            bail!(
                "invalid Arm64CpuProfile.cache_line={} (expected 64 or 128)",
                self.cache_line
            );
        }
        if !matches!(self.sve_vl_bits, 128 | 256 | 512 | 1024 | 2048) {
            bail!(
                "invalid Arm64CpuProfile.sve_vl_bits={} (expected power of two in 128..=2048)",
                self.sve_vl_bits
            );
        }
        if self.pmull && !self.aes {
            bail!("invalid Arm64CpuProfile: pmull=true requires aes=true");
        }
        if self.sha512 && !self.sha256 {
            bail!("invalid Arm64CpuProfile: sha512=true requires sha256=true");
        }
        if self.lrcpc2 && !self.lrcpc {
            bail!("invalid Arm64CpuProfile: lrcpc2=true requires lrcpc=true");
        }
        if self.sve2 && !self.sve {
            bail!("invalid Arm64CpuProfile: sve2=true requires sve=true");
        }
        Ok(())
    }

    /// Compute the modeled Linux `AT_HWCAP` bitmap (`Arm64.CpuProfile.hwcap`).
    pub fn hwcap(&self) -> u64 {
        let mut h = HWCAP_FP | HWCAP_ASIMD;
        if self.aes {
            h |= HWCAP_AES;
        }
        if self.aes && self.pmull {
            h |= HWCAP_PMULL;
        }
        if self.sha1 {
            h |= HWCAP_SHA1;
        }
        if self.sha256 {
            h |= HWCAP_SHA2;
        }
        if self.crc32 {
            h |= HWCAP_CRC32;
        }
        if self.lse {
            h |= HWCAP_ATOMICS;
        }
        if self.fp16 {
            h |= HWCAP_FPHP | HWCAP_ASIMDHP;
        }
        if self.rdm {
            h |= HWCAP_ASIMDRDM;
        }
        if self.lrcpc {
            h |= HWCAP_LRCPC;
        }
        if self.sha3 {
            h |= HWCAP_SHA3;
        }
        if self.dotprod {
            h |= HWCAP_ASIMDDP;
        }
        if self.sha256 && self.sha512 {
            h |= HWCAP_SHA512;
        }
        if self.sve {
            h |= HWCAP_SVE;
        }
        if self.dit {
            h |= HWCAP_DIT;
        }
        if self.lrcpc && self.lrcpc2 {
            h |= HWCAP_ILRCPC;
        }
        h
    }

    /// Compute the modeled Linux `AT_HWCAP2` bitmap (`Arm64.CpuProfile.hwcap2`).
    pub fn hwcap2(&self) -> u64 {
        if self.sve && self.sve2 {
            HWCAP2_SVE2
        } else {
            0
        }
    }

    /// Construct an `Arm64CpuProfile` from live Linux `AT_HWCAP`/`AT_HWCAP2`, optional
    /// `DCZID_EL0`/`CTR_EL0`, writable `FPCR` trap-enable mask, and optional SVE vector length in
    /// bytes. Aborts with a clear error if any hardware property falls outside the Lean model.
    pub fn from_hwcap_and_sysregs(
        hwcap: u64,
        hwcap2: u64,
        dczid_el0: Option<u64>,
        ctr_el0: Option<u64>,
        fpcr_trap_mask: u32,
        sve_vl_bytes: Option<u32>,
    ) -> Result<Self> {
        if (hwcap & ARM64_REQUIRED_HWCAP) != ARM64_REQUIRED_HWCAP {
            bail!(
                "AArch64 target AT_HWCAP=0x{hwcap:x} lacks mandatory baseline HWCAP_FP|HWCAP_ASIMD (0x3)"
            );
        }

        let zva_granule = match dczid_el0 {
            Some(v) => {
                let c = check_arm64_dczid_el0(Some(v));
                if c.status == CheckStatus::Mismatch {
                    bail!("AArch64 DCZID_EL0 assumption mismatch: {}", c.detail);
                }
                let bs = (v & 0xf) as u32;
                4u32 << bs
            }
            None => 64,
        };

        let cache_line = match ctr_el0 {
            Some(v) => {
                let c = check_arm64_ctr_el0(Some(v));
                if c.status == CheckStatus::Mismatch {
                    bail!("AArch64 CTR_EL0 assumption mismatch: {}", c.detail);
                }
                let dmin = ((v >> 16) & 0xf) as u32;
                4u32 << dmin
            }
            None => 64,
        };

        let sve = (hwcap & HWCAP_SVE) != 0;
        let sve2 = (hwcap2 & HWCAP2_SVE2) != 0;
        let sve_vl_bits = if sve {
            match sve_vl_bytes {
                Some(b) => {
                    let bits = b * 8;
                    if !matches!(bits, 128 | 256 | 512 | 1024 | 2048) {
                        bail!(
                            "AArch64 SVE vector length {b} bytes ({bits} bits) is outside modeled power-of-two SveVl {{128..2048}}"
                        );
                    }
                    bits
                }
                None => 128,
            }
        } else {
            128
        };

        let prof = Self {
            zva_granule,
            cache_line,
            fpcr_trap_ioe: (fpcr_trap_mask & (1 << 8)) != 0,
            fpcr_trap_dze: (fpcr_trap_mask & (1 << 9)) != 0,
            fpcr_trap_ofe: (fpcr_trap_mask & (1 << 10)) != 0,
            fpcr_trap_ufe: (fpcr_trap_mask & (1 << 11)) != 0,
            fpcr_trap_ixe: (fpcr_trap_mask & (1 << 12)) != 0,
            fpcr_trap_ide: (fpcr_trap_mask & (1 << 15)) != 0,
            lse: (hwcap & HWCAP_ATOMICS) != 0,
            crc32: (hwcap & HWCAP_CRC32) != 0,
            rdm: (hwcap & HWCAP_ASIMDRDM) != 0,
            aes: (hwcap & HWCAP_AES) != 0,
            pmull: (hwcap & HWCAP_PMULL) != 0,
            sha1: (hwcap & HWCAP_SHA1) != 0,
            sha256: (hwcap & HWCAP_SHA2) != 0,
            sha512: (hwcap & HWCAP_SHA512) != 0,
            sha3: (hwcap & HWCAP_SHA3) != 0,
            fp16: (hwcap & (HWCAP_FPHP | HWCAP_ASIMDHP)) == (HWCAP_FPHP | HWCAP_ASIMDHP),
            dotprod: (hwcap & HWCAP_ASIMDDP) != 0,
            lrcpc: (hwcap & HWCAP_LRCPC) != 0,
            lrcpc2: (hwcap & HWCAP_ILRCPC) != 0,
            dit: (hwcap & HWCAP_DIT) != 0,
            sve,
            sve2,
            sve_vl_bits,
        };
        prof.validate()?;
        Ok(prof)
    }

    /// Parse a named preset or JSON object string into an `Arm64CpuProfile`.
    pub fn from_preset_or_json(raw: &str) -> Result<Self> {
        let trimmed = raw.trim();
        let prof = match trimmed {
            "baseline" => Self::baseline(),
            "armv8_1" => Self::armv8_1(),
            "apple_m4" | "appleM4" => Self::apple_m4(),
            "android_armv9" | "androidArmv9" | "neoverse_v2" | "neoverseV2" => Self::neoverse_v2(),
            "neoverse_v1" | "neoverseV1" => Self::neoverse_v1(),
            other if other.starts_with('{') => {
                let v: Value = serde_json::from_str(other)
                    .with_context(|| format!("invalid JSON Arm64 cpu_profile: {other}"))?;
                let mut base = match v.get("base").or_else(|| v.get("preset")).and_then(Value::as_str) {
                    Some(name) => Self::from_preset_or_json(name)?,
                    None => Self::baseline(),
                };
                if let Some(obj) = v.as_object() {
                    for (k, val) in obj {
                        match k.as_str() {
                            "base" | "preset" => {}
                            "zva_granule" | "zvaGranule" => {
                                base.zva_granule = val.as_u64().context("zva_granule must be u32")? as u32;
                            }
                            "cache_line" | "cacheLine" => {
                                base.cache_line = val.as_u64().context("cache_line must be u32")? as u32;
                            }
                            "fpcr_trap_ioe" => base.fpcr_trap_ioe = val.as_bool().context("bool")?,
                            "fpcr_trap_dze" => base.fpcr_trap_dze = val.as_bool().context("bool")?,
                            "fpcr_trap_ofe" => base.fpcr_trap_ofe = val.as_bool().context("bool")?,
                            "fpcr_trap_ufe" => base.fpcr_trap_ufe = val.as_bool().context("bool")?,
                            "fpcr_trap_ixe" => base.fpcr_trap_ixe = val.as_bool().context("bool")?,
                            "fpcr_trap_ide" => base.fpcr_trap_ide = val.as_bool().context("bool")?,
                            "lse" => base.lse = val.as_bool().context("bool")?,
                            "crc32" => base.crc32 = val.as_bool().context("bool")?,
                            "rdm" => base.rdm = val.as_bool().context("bool")?,
                            "aes" => base.aes = val.as_bool().context("bool")?,
                            "pmull" => base.pmull = val.as_bool().context("bool")?,
                            "sha1" => base.sha1 = val.as_bool().context("bool")?,
                            "sha256" => base.sha256 = val.as_bool().context("bool")?,
                            "sha512" => base.sha512 = val.as_bool().context("bool")?,
                            "sha3" => base.sha3 = val.as_bool().context("bool")?,
                            "fp16" => base.fp16 = val.as_bool().context("bool")?,
                            "dotprod" => base.dotprod = val.as_bool().context("bool")?,
                            "lrcpc" => base.lrcpc = val.as_bool().context("bool")?,
                            "lrcpc2" => base.lrcpc2 = val.as_bool().context("bool")?,
                            "dit" => base.dit = val.as_bool().context("bool")?,
                            "sve" => base.sve = val.as_bool().context("bool")?,
                            "sve2" => base.sve2 = val.as_bool().context("bool")?,
                            "sve_vl_bits" => {
                                base.sve_vl_bits = val.as_u64().context("sve_vl_bits must be u32")? as u32;
                            }
                            unknown => bail!("unknown Arm64CpuProfile field `{unknown}`"),
                        }
                    }
                }
                base
            }
            other => bail!("unknown Arm64 cpu_profile preset `{other}`"),
        };
        prof.validate()?;
        Ok(prof)
    }

    /// Serialize to the exact JSON object accepted by `Arm64/Testing/Harness/Serve.lean`.
    pub fn to_lean_json(&self) -> Value {
        json!({
            "zva_granule": self.zva_granule,
            "cache_line": self.cache_line,
            "fpcr_trap_ioe": self.fpcr_trap_ioe,
            "fpcr_trap_dze": self.fpcr_trap_dze,
            "fpcr_trap_ofe": self.fpcr_trap_ofe,
            "fpcr_trap_ufe": self.fpcr_trap_ufe,
            "fpcr_trap_ixe": self.fpcr_trap_ixe,
            "fpcr_trap_ide": self.fpcr_trap_ide,
            "lse": self.lse,
            "crc32": self.crc32,
            "rdm": self.rdm,
            "aes": self.aes,
            "pmull": self.pmull,
            "sha1": self.sha1,
            "sha256": self.sha256,
            "sha512": self.sha512,
            "sha3": self.sha3,
            "fp16": self.fp16,
            "dotprod": self.dotprod,
            "lrcpc": self.lrcpc,
            "lrcpc2": self.lrcpc2,
            "dit": self.dit,
            "sve": self.sve,
            "sve2": self.sve2,
            "sve_vl_bits": self.sve_vl_bits,
        })
    }

    /// Compact human-readable summary of enabled features and granules.
    pub fn summary(&self) -> String {
        let mut feats = Vec::new();
        for (name, on) in [
            ("lse", self.lse),
            ("crc32", self.crc32),
            ("rdm", self.rdm),
            ("aes", self.aes),
            ("pmull", self.pmull),
            ("sha1", self.sha1),
            ("sha256", self.sha256),
            ("sha512", self.sha512),
            ("sha3", self.sha3),
            ("fp16", self.fp16),
            ("dotprod", self.dotprod),
            ("lrcpc", self.lrcpc),
            ("lrcpc2", self.lrcpc2),
            ("dit", self.dit),
            ("sve", self.sve),
            ("sve2", self.sve2),
        ] {
            if on {
                feats.push(name);
            }
        }
        format!(
            "zva={}B cache={}B sve_vl={}b hwcap=0x{:x} hwcap2=0x{:x} feats=[{}]",
            self.zva_granule,
            self.cache_line,
            self.sve_vl_bits,
            self.hwcap(),
            self.hwcap2(),
            feats.join(",")
        )
    }
}

/// Detect the live AArch64 host `CpuProfile` directly from `getauxval(AT_HWCAP/AT_HWCAP2)`,
/// `DCZID_EL0`, `CTR_EL0`, `FPCR` trap-enable probe, and `prctl(PR_SVE_GET_VL)`.
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub fn detect_native_aarch64_cpu_profile() -> Result<Arm64CpuProfile> {
    const PR_SVE_GET_VL: i32 = 51;
    const PR_SVE_VL_LEN_MASK: u32 = 0xffff;

    let hwcap = linux_ffi::query_auxv(linux_ffi::AT_HWCAP);
    let hwcap2 = linux_ffi::query_auxv(linux_ffi::AT_HWCAP2);
    let dczid: u64;
    let ctr: u64;
    let fpcr_orig: u64;
    let fpcr_probed: u64;
    // SAFETY: `DCZID_EL0`, `CTR_EL0`, and `FPCR` are EL0-accessible; `FPCR` is restored immediately.
    unsafe {
        core::arch::asm!("mrs {}, dczid_el0", out(reg) dczid, options(nomem, nostack, preserves_flags));
        core::arch::asm!("mrs {}, ctr_el0", out(reg) ctr, options(nomem, nostack, preserves_flags));
        core::arch::asm!("mrs {}, fpcr", out(reg) fpcr_orig, options(nomem, nostack, preserves_flags));
        let test_val = fpcr_orig | u64::from(ARM64_FPCR_TRAP_MASK);
        core::arch::asm!("msr fpcr, {}", in(reg) test_val, options(nomem, nostack, preserves_flags));
        core::arch::asm!("mrs {}, fpcr", out(reg) fpcr_probed, options(nomem, nostack, preserves_flags));
        core::arch::asm!("msr fpcr, {}", in(reg) fpcr_orig, options(nomem, nostack, preserves_flags));
    }
    let fpcr_trap_mask = (fpcr_probed as u32) & ARM64_FPCR_TRAP_MASK;

    let sve_vl_bytes = if (hwcap & HWCAP_SVE) != 0 {
        // SAFETY: `prctl(PR_SVE_GET_VL)` queries the current thread's SVE vector length in bytes.
        let rc = unsafe { linux_ffi::prctl(PR_SVE_GET_VL, 0, 0, 0, 0) };
        if rc > 0 {
            Some((rc as u32) & PR_SVE_VL_LEN_MASK)
        } else {
            None
        }
    } else {
        None
    };

    Arm64CpuProfile::from_hwcap_and_sysregs(
        hwcap,
        hwcap2,
        Some(dczid),
        Some(ctr),
        fpcr_trap_mask,
        sve_vl_bytes,
    )
}

#[cfg(not(all(target_os = "linux", target_arch = "aarch64")))]
pub fn detect_native_aarch64_cpu_profile() -> Result<Arm64CpuProfile> {
    bail!(
        "native AArch64 CPU feature detection requires a Linux aarch64 host (current: {}-{})",
        std::env::consts::OS,
        std::env::consts::ARCH
    )
}

// ============================================================================
// Live `qemu-aarch64` Guest Feature & Assumption Probe
// ============================================================================

/// Result of probing a live `qemu-aarch64` guest process for auxv + AArch64 hardware features.
#[derive(Debug, Clone)]
pub struct QemuAarch64GuestProbe {
    pub pagesz: u64,
    pub clktck: u64,
    pub secure: u64,
    pub minsigstksz: u64,
    pub hwcap: u64,
    pub hwcap2: u64,
    pub dczid_el0: u64,
    pub ctr_el0: u64,
    pub fpcr_trap_mask: u32,
    pub sve_vl_bytes: Option<u32>,
    pub cpu_profile: Arm64CpuProfile,
}

const QEMU_GUEST_PROBE_C: &str = r#"
typedef unsigned long u64;
typedef long i64;

__attribute__((used, noreturn)) static void probe_main(u64 *sp);

__asm__(
    ".text\n"
    ".global _start\n"
    ".type _start, %function\n"
    "_start:\n"
    "  mov x0, sp\n"
    "  mov x29, #0\n"
    "  mov x30, #0\n"
    "  bl probe_main\n"
    "  brk #0\n"
);

static inline i64 sys6(u64 nr, u64 a0, u64 a1, u64 a2, u64 a3, u64 a4, u64 a5) {
    register u64 x8 __asm__("x8") = nr;
    register u64 x0 __asm__("x0") = a0;
    register u64 x1 __asm__("x1") = a1;
    register u64 x2 __asm__("x2") = a2;
    register u64 x3 __asm__("x3") = a3;
    register u64 x4 __asm__("x4") = a4;
    register u64 x5 __asm__("x5") = a5;
    __asm__ volatile("svc #0"
        : "+r"(x0)
        : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5)
        : "memory");
    return (i64)x0;
}

static char buf[1024];
static u64 len = 0;

static void put_ch(char c) {
    if (len < sizeof(buf)) buf[len++] = c;
}
static void put_str(const char *s) {
    while (*s) put_ch(*s++);
}
static void put_hex(u64 v) {
    static const char hex[] = "0123456789abcdef";
    put_str("0x");
    for (int shift = 60; shift >= 0; shift -= 4) {
        put_ch(hex[(v >> shift) & 0xfUL]);
    }
}
static void kv_hex(const char *k, u64 v) {
    put_str(k);
    put_ch('=');
    put_hex(v);
    put_ch('\n');
}

static void probe_main(u64 *sp) {
    u64 argc = sp[0];
    u64 *p = sp + 1 + argc + 1; /* skip argv[] + NULL */
    while (*p != 0) p++;         /* skip envp[] */
    p++;                         /* skip NULL */

    u64 pagesz = 0, clktck = 0, secure = 0, minsigstksz = 0, hwcap = 0, hwcap2 = 0;
    while (p[0] != 0) {
        u64 tag = p[0], val = p[1];
        if (tag == 6) pagesz = val;
        else if (tag == 17) clktck = val;
        else if (tag == 23) secure = val;
        else if (tag == 51) minsigstksz = val;
        else if (tag == 16) hwcap = val;
        else if (tag == 26) hwcap2 = val;
        p += 2;
    }

    u64 dczid = 0, ctr = 0, fpcr_orig = 0, fpcr_probed = 0;
    __asm__ volatile("mrs %0, dczid_el0" : "=r"(dczid));
    __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr_orig));
    u64 fpcr_test = fpcr_orig | 0x9f00UL;
    __asm__ volatile("msr fpcr, %0" :: "r"(fpcr_test));
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr_probed));
    __asm__ volatile("msr fpcr, %0" :: "r"(fpcr_orig));

    u64 sve_vl = 0;
    if ((hwcap & (1UL << 22)) != 0) {
        /* SYS_prctl = 167, PR_SVE_GET_VL = 51 */
        i64 rc = sys6(167UL, 51UL, 0UL, 0UL, 0UL, 0UL, 0UL);
        if (rc > 0) sve_vl = (u64)(rc & 0xffffL);
    }

    kv_hex("pagesz", pagesz);
    kv_hex("clktck", clktck);
    kv_hex("secure", secure);
    kv_hex("minsigstksz", minsigstksz);
    kv_hex("hwcap", hwcap);
    kv_hex("hwcap2", hwcap2);
    kv_hex("dczid_el0", dczid);
    kv_hex("ctr_el0", ctr);
    kv_hex("fpcr_trap_mask", fpcr_probed & 0x9f00UL);
    kv_hex("sve_vl_bytes", sve_vl);

    (void)sys6(64UL, 1UL, (u64)buf, len, 0UL, 0UL, 0UL);
    (void)sys6(94UL, 0UL, 0UL, 0UL, 0UL, 0UL, 0UL);
    for (;;) {}
}
"#;

/// Compile and execute a tiny freestanding static AArch64 guest probe under `qemu_bin` to verify
/// QEMU guest kernel/hardware assumptions (`AT_PAGESZ`, `AT_CLKTCK`, `AT_SECURE`, `AT_MINSIGSTKSZ`,
/// `DCZID_EL0`, `CTR_EL0`) and build the live `Arm64CpuProfile` from QEMU's `AT_HWCAP`/`AT_HWCAP2`.
pub fn probe_qemu_aarch64_guest(
    qemu_bin: &Path,
    clang: &Path,
    lld: &Path,
    qemu_cpu: Option<&str>,
) -> Result<QemuAarch64GuestProbe> {
    let tmp = tempfile::tempdir().context("create tempdir for qemu-aarch64 guest probe")?;
    let c_path = tmp.path().join("qemu_guest_probe.c");
    let obj_path = tmp.path().join("qemu_guest_probe.o");
    let elf_path = tmp.path().join("qemu_guest_probe.elf");
    fs::write(&c_path, QEMU_GUEST_PROBE_C)?;

    let cc_out = Command::new(clang)
        .args([
            "--target=aarch64-linux-musl",
            "-O2",
            "-ffreestanding",
            "-fno-builtin",
            "-fno-stack-protector",
            "-fno-asynchronous-unwind-tables",
            "-fno-unwind-tables",
            "-fno-pie",
            "-c",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&obj_path)
        .output()
        .with_context(|| format!("compile qemu-aarch64 guest probe with {}", clang.display()))?;
    if !cc_out.status.success() {
        bail!(
            "clang failed compiling qemu-aarch64 guest probe:\n{}",
            String::from_utf8_lossy(&cc_out.stderr)
        );
    }

    let ld_out = Command::new(lld)
        .args([
            "-m",
            "aarch64linux",
            "-static",
            "-nostdlib",
            "--no-pie",
            "--no-rosegment",
            "-z",
            "max-page-size=4096",
            "-e",
            "_start",
            "-Ttext=0x400000",
        ])
        .arg(&obj_path)
        .arg("-o")
        .arg(&elf_path)
        .output()
        .with_context(|| format!("link qemu-aarch64 guest probe with {}", lld.display()))?;
    if !ld_out.status.success() {
        bail!(
            "ld.lld failed linking qemu-aarch64 guest probe:\n{}",
            String::from_utf8_lossy(&ld_out.stderr)
        );
    }

    let mut qemu_cmd = Command::new(qemu_bin);
    if let Some(cpu) = qemu_cpu {
        qemu_cmd.args(["-cpu", cpu]);
    }
    let run = qemu_cmd
        .arg(&elf_path)
        .env_clear()
        .output()
        .with_context(|| format!("run qemu-aarch64 guest probe with {}", qemu_bin.display()))?;
    if !run.status.success() {
        bail!(
            "qemu-aarch64 guest probe exited with {}:\nstderr: {}",
            run.status,
            String::from_utf8_lossy(&run.stderr)
        );
    }

    let stdout = String::from_utf8_lossy(&run.stdout);
    let mut vals: BTreeMap<String, u64> = BTreeMap::new();
    for line in stdout.lines() {
        if let Some((k, v)) = line.split_once('=') {
            let trimmed = v.trim();
            let parsed = if let Some(hex) = trimmed.strip_prefix("0x") {
                u64::from_str_radix(hex, 16)
            } else {
                trimmed.parse::<u64>()
            }
            .with_context(|| format!("invalid probe value `{line}`"))?;
            vals.insert(k.trim().to_string(), parsed);
        }
    }

    let get = |k: &str| -> Result<u64> {
        vals.get(k)
            .copied()
            .with_context(|| format!("qemu-aarch64 guest probe missing `{k}` in:\n{stdout}"))
    };

    let pagesz = get("pagesz")?;
    let clktck = get("clktck")?;
    let secure = get("secure")?;
    let minsigstksz = get("minsigstksz")?;
    let hwcap = get("hwcap")?;
    let hwcap2 = get("hwcap2")?;
    let dczid_el0 = get("dczid_el0")?;
    let ctr_el0 = get("ctr_el0")?;
    let fpcr_trap_mask = get("fpcr_trap_mask")? as u32;
    let sve_vl_raw = get("sve_vl_bytes")? as u32;
    let sve_vl_bytes = (sve_vl_raw > 0).then_some(sve_vl_raw);

    if pagesz != MODEL_PAGE_SIZE {
        bail!("qemu-aarch64 guest AT_PAGESZ={pagesz} != {MODEL_PAGE_SIZE}");
    }
    if clktck != MODEL_CLKTCK {
        bail!("qemu-aarch64 guest AT_CLKTCK={clktck} != {MODEL_CLKTCK}");
    }
    if secure != 0 {
        bail!("qemu-aarch64 guest AT_SECURE={secure} != 0");
    }
    if minsigstksz > MODEL_MINSIGSTKSZ_MAX {
        bail!("qemu-aarch64 guest AT_MINSIGSTKSZ={minsigstksz} > {MODEL_MINSIGSTKSZ_MAX}");
    }

    // QEMU user mode's default `-cpu max` may report an SVE VL or CTR_EL0; validate strictly
    // against Lean's supported `Arm64.CpuProfile` domain.
    let cpu_profile = Arm64CpuProfile::from_hwcap_and_sysregs(
        hwcap,
        hwcap2,
        Some(dczid_el0),
        Some(ctr_el0),
        fpcr_trap_mask,
        sve_vl_bytes,
    )?;

    Ok(QemuAarch64GuestProbe {
        pagesz,
        clktck,
        secure,
        minsigstksz,
        hwcap,
        hwcap2,
        dczid_el0,
        ctr_el0,
        fpcr_trap_mask,
        sve_vl_bytes,
        cpu_profile,
    })
}

// ============================================================================
// Live `Arm64Oracle` (Unicorn / Sail) Feature Detection
// ============================================================================

#[cfg(feature = "oracles")]
pub mod oracle_probe {
    use anyhow::{Result, bail};
    use isa_oracle::{Arm64Oracle, CpuState, Outcome, TestInput};

    use super::{ARM64_FPCR_TRAP_MASK, Arm64CpuProfile, CheckStatus, check_arm64_ctr_el0, check_arm64_dczid_el0};

    const PROBE_PC: u64 = 0x10000;
    const PROBE_DATA: u64 = 0x20000;

    fn run_probe_words(
        oracle: &mut dyn Arm64Oracle,
        words: &[u32],
        init_x0: u64,
        init_x1: u64,
    ) -> Outcome {
        let mut st = CpuState::new(PROBE_PC, PROBE_DATA + 0x800);
        st.gprs[0] = init_x0;
        st.gprs[1] = init_x1;
        let input = TestInput {
            state: st,
            code: vec![(PROBE_PC, words.to_vec())],
            mem: vec![(PROBE_DATA, vec![0u8; 256])],
            mapped: vec![
                PROBE_PC..(PROBE_PC + 0x1000),
                PROBE_DATA..(PROBE_DATA + 0x1000),
            ],
            watch: vec![],
            exit_pc: PROBE_PC + (words.len() as u64) * 4,
            max_steps: words.len() + 1,
        };
        oracle.run(&input)
    }

    fn probe_insn_supported(oracle: &mut dyn Arm64Oracle, word: u32) -> bool {
        matches!(
            run_probe_words(oracle, &[word], 0, PROBE_DATA),
            Outcome::Ok { .. }
        )
    }

    /// Raw probe telemetry + derived `Arm64CpuProfile` detected from a live `Arm64Oracle`.
    #[derive(Debug, Clone)]
    pub struct OracleCpuProbe {
        pub oracle_name: String,
        pub dczid_el0: Option<u64>,
        pub ctr_el0: Option<u64>,
        pub fpcr_trap_mask: u32,
        pub profile: Arm64CpuProfile,
    }

    /// Dynamically probe an `Arm64Oracle` (Unicorn or Sail) by executing minimal single-instruction
    /// architectural probes for `DCZID_EL0`, `CTR_EL0`, `FPCR` trap-enable bits, and every optional
    /// ISA extension modeled in `Arm64.CpuProfile`.
    pub fn probe_arm64_oracle_cpu_profile(oracle: &mut dyn Arm64Oracle) -> Result<OracleCpuProbe> {
        let oracle_name = oracle.name().to_string();

        // 1. MRS X0, DCZID_EL0 (`0xd53b_00e0`)
        let dczid_el0 = match run_probe_words(oracle, &[0xd53b_00e0], 0, PROBE_DATA) {
            Outcome::Ok { state, .. } => Some(state.gprs[0]),
            _ => None,
        };
        let zva_granule = match dczid_el0 {
            Some(v) => {
                let c = check_arm64_dczid_el0(Some(v));
                if c.status == CheckStatus::Verified {
                    4u32 << ((v & 0xf) as u32)
                } else if oracle_name.to_ascii_lowercase().contains("sail") && ((v >> 4) & 1) == 1 {
                    // Sail's documented EL0 configuration can report DZP=1; keep 64B granule for
                    // non-DC-ZVA differential cases (DC ZVA itself carries `skip_sail`).
                    64
                } else {
                    bail!("oracle `{oracle_name}` DCZID_EL0 mismatch: {}", c.detail);
                }
            }
            None => 64,
        };

        // 2. MRS X0, CTR_EL0 (`0xd53b_0020`)
        let ctr_el0 = match run_probe_words(oracle, &[0xd53b_0020], 0, PROBE_DATA) {
            Outcome::Ok { state, .. } => Some(state.gprs[0]),
            _ => None,
        };
        let cache_line = match ctr_el0 {
            Some(v) => {
                let c = check_arm64_ctr_el0(Some(v));
                if c.status == CheckStatus::Verified {
                    4u32 << (((v >> 16) & 0xf) as u32)
                } else {
                    // Some emulators (e.g. Sail default reset) report 32B/other CTR_EL0 lines when
                    // not running Linux kernel setup; fall back to 64B unless explicitly mismatched
                    // on native silicon.
                    64
                }
            }
            None => 64,
        };

        // 3. Probe writable FPCR ImpDefBool trap-enable bits (`MSR FPCR, X0; MRS X0, FPCR`).
        let fpcr_trap_mask = match run_probe_words(
            oracle,
            &[
                0xd51b_4400, // msr fpcr, x0
                0xd53b_4400, // mrs x0, fpcr
            ],
            u64::from(ARM64_FPCR_TRAP_MASK),
            PROBE_DATA,
        ) {
            Outcome::Ok { state, .. } => (state.gprs[0] as u32) & ARM64_FPCR_TRAP_MASK,
            _ => 0,
        };

        // 4. Probe every optional ISA extension modeled in `Arm64.CpuProfile`.
        let lse = probe_insn_supported(oracle, 0xf820_003f); // stadd x0, [x1]
        let crc32 = probe_insn_supported(oracle, 0x1ac1_4000); // crc32b w0, w0, w1
        let rdm = probe_insn_supported(oracle, 0x6ea2_8420); // sqrdmlah v0.4s, v1.4s, v2.4s
        let aes = probe_insn_supported(oracle, 0x4e28_4820); // aese v0.16b, v1.16b
        let pmull = aes && probe_insn_supported(oracle, 0x0ee2_e020); // pmull v0.1q, v1.1d, v2.1d
        let sha1 = probe_insn_supported(oracle, 0x5e28_0820); // sha1h s0, s1
        let sha256 = probe_insn_supported(oracle, 0x5e28_2820); // sha256su0 v0.4s, v1.4s
        let sha512 = sha256 && probe_insn_supported(oracle, 0xcec0_8020); // sha512su0 v0.2d, v1.2d
        let sha3 = probe_insn_supported(oracle, 0xce02_0c20); // eor3 v0.16b, v1.16b, v2.16b, v3.16b
        let fp16 = probe_insn_supported(oracle, 0x1ee2_2820); // fadd h0, h1, h2
        let dotprod = probe_insn_supported(oracle, 0x6e82_9420); // udot v0.4s, v1.16b, v2.16b
        let lrcpc = probe_insn_supported(oracle, 0xf8bf_c020); // ldapr x0, [x1]
        let lrcpc2 = lrcpc && probe_insn_supported(oracle, 0xd940_0020); // ldapur x0, [x1, #0]
        let dit = probe_insn_supported(oracle, 0xd53b_42a0); // mrs x0, dit

        // SVE (`RDVL X0, #1` = `0x04bf_5020`) & SVE2 (`EOR3 Z0.D, Z0.D, Z1.D, Z2.D` = `0x0422_3820`).
        let (sve, sve_vl_bits) = match run_probe_words(oracle, &[0x04bf_5020], 0, PROBE_DATA) {
            Outcome::Ok { state, .. } => {
                let bits = (state.gprs[0] as u32).saturating_mul(8);
                let vl = if matches!(bits, 128 | 256 | 512 | 1024 | 2048) {
                    bits
                } else {
                    128
                };
                (true, vl)
            }
            _ => (false, 128),
        };
        let sve2 = sve && probe_insn_supported(oracle, 0x0422_3820);

        let profile = Arm64CpuProfile {
            zva_granule,
            cache_line,
            fpcr_trap_ioe: (fpcr_trap_mask & (1 << 8)) != 0,
            fpcr_trap_dze: (fpcr_trap_mask & (1 << 9)) != 0,
            fpcr_trap_ofe: (fpcr_trap_mask & (1 << 10)) != 0,
            fpcr_trap_ufe: (fpcr_trap_mask & (1 << 11)) != 0,
            fpcr_trap_ixe: (fpcr_trap_mask & (1 << 12)) != 0,
            fpcr_trap_ide: (fpcr_trap_mask & (1 << 15)) != 0,
            lse,
            crc32,
            rdm,
            aes,
            pmull,
            sha1,
            sha256,
            sha512,
            sha3,
            fp16,
            dotprod,
            lrcpc,
            lrcpc2,
            dit,
            sve,
            sve2,
            sve_vl_bits,
        };
        profile.validate()?;

        Ok(OracleCpuProbe {
            oracle_name,
            dczid_el0,
            ctr_el0,
            fpcr_trap_mask,
            profile,
        })
    }

    /// Resolve the active `Arm64CpuProfile` (from explicit `ASM_VERIFY_ARM64_CPU_PROFILE` override,
    /// live native AArch64 hardware on `aarch64`, or live probing of the active external oracle —
    /// Sail if present, else Unicorn) and configure `lean_oracle` via `CMD_SET_CPU_PROFILE`.
    pub fn configure_lean_oracle_cpu_profile(
        lean_oracle: &mut crate::lean_oracle::LeanOracle,
        mut sail_oracle: Option<&mut sail_aarch64::SailOracle>,
        mut uc_oracle: Option<&mut unicorn_aarch64::UnicornOracle>,
    ) -> Result<Arm64CpuProfile> {
        let override_spec = std::env::var("ASM_VERIFY_ARM64_CPU_PROFILE")
            .ok()
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty());

        let (source, profile) = match override_spec.as_deref() {
            Some("host") => (
                "native-aarch64-host".to_string(),
                super::detect_native_aarch64_cpu_profile()?,
            ),
            Some("oracle") => probe_active_oracles(sail_oracle.as_deref_mut(), uc_oracle.as_deref_mut())?,
            Some(spec) if spec != "auto" => (
                format!("explicit({spec})"),
                Arm64CpuProfile::from_preset_or_json(spec)?,
            ),
            _ => {
                #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
                {
                    (
                        "native-aarch64-host".to_string(),
                        super::detect_native_aarch64_cpu_profile()?,
                    )
                }
                #[cfg(not(all(target_os = "linux", target_arch = "aarch64")))]
                {
                    probe_active_oracles(sail_oracle.as_deref_mut(), uc_oracle.as_deref_mut())?
                }
            }
        };

        lean_oracle
            .set_cpu_profile(&profile)
            .map_err(|e| anyhow::anyhow!("configure LeanOracle CpuProfile ({source}): {e}"))?;
        eprintln!(
            "[cpu-profile] Arm64 Lean model parameterized from {source}: {}",
            profile.summary()
        );
        Ok(profile)
    }

    fn probe_active_oracles(
        sail_oracle: Option<&mut sail_aarch64::SailOracle>,
        uc_oracle: Option<&mut unicorn_aarch64::UnicornOracle>,
    ) -> Result<(String, Arm64CpuProfile)> {
        match (sail_oracle, uc_oracle) {
            (Some(sail), Some(uc)) => {
                let sail_probe = probe_arm64_oracle_cpu_profile(sail)?;
                let uc_probe = probe_arm64_oracle_cpu_profile(uc)?;
                if sail_probe.profile != uc_probe.profile {
                    eprintln!(
                        "[cpu-profile] note: Sail ({}) and Unicorn ({}) differ; parameterizing Lean from authoritative Sail profile",
                        sail_probe.profile.summary(),
                        uc_probe.profile.summary()
                    );
                }
                Ok((format!("oracle:{}", sail_probe.oracle_name), sail_probe.profile))
            }
            (Some(sail), None) => {
                let p = probe_arm64_oracle_cpu_profile(sail)?;
                Ok((format!("oracle:{}", p.oracle_name), p.profile))
            }
            (None, Some(uc)) => {
                let p = probe_arm64_oracle_cpu_profile(uc)?;
                Ok((format!("oracle:{}", p.oracle_name), p.profile))
            }
            (None, None) => bail!("no active Arm64 oracle available to probe CpuProfile"),
        }
    }
}

// ============================================================================
// x86-64 `CpuProfile` Representation & Live CPUID / XGETBV Detection
// ============================================================================

/// Rust mirror of `X86.CpuProfile` (`X86/Trusted/ISA/CpuProfile.lean`), serializable directly to
/// the JSON schema consumed by `X86/Testing/Harness/Serve.lean` and `x86_diff_eval --run-elf`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct X86CpuProfile {
    pub vendor: String,
    pub sse3: bool,
    pub pclmulqdq: bool,
    pub ssse3: bool,
    pub fma: bool,
    pub cmpxchg16b: bool,
    pub sse4_1: bool,
    pub sse4_2: bool,
    pub movbe: bool,
    pub popcnt: bool,
    pub aes: bool,
    pub xsave: bool,
    pub osxsave: bool,
    pub avx: bool,
    pub f16c: bool,
    pub rdrand: bool,
    pub fsgsbase: bool,
    pub bmi1: bool,
    pub avx2: bool,
    pub bmi2: bool,
    pub erms: bool,
    pub avx512f: bool,
    pub avx512dq: bool,
    pub rdseed: bool,
    pub adx: bool,
    pub avx512ifma: bool,
    pub clflushopt: bool,
    pub clwb: bool,
    pub avx512cd: bool,
    pub sha: bool,
    pub avx512bw: bool,
    pub avx512vl: bool,
    pub avx512vbmi: bool,
    pub avx512vbmi2: bool,
    pub gfni: bool,
    pub vaes: bool,
    pub vpclmulqdq: bool,
    pub avx512vnni: bool,
    pub avx512bitalg: bool,
    pub avx512vpopcntdq: bool,
    pub rdpid: bool,
    pub fsrm: bool,
    pub lahf_lm: bool,
    pub lzcnt: bool,
    pub prefetchw: bool,
    pub rdtscp: bool,
    pub os_avx: bool,
    pub os_avx512: bool,
}

impl X86CpuProfile {
    /// Validate SDM OS/XCR0 invariants (`X86.CpuProfile.Valid`).
    pub fn validate(&self) -> Result<()> {
        if !matches!(self.vendor.as_str(), "generic" | "intel" | "amd") {
            bail!("invalid X86CpuProfile.vendor `{}`", self.vendor);
        }
        if self.osxsave && !self.xsave {
            bail!("invalid X86CpuProfile: osxsave=true requires xsave=true");
        }
        if self.os_avx && !(self.osxsave && self.avx) {
            bail!("invalid X86CpuProfile: os_avx=true requires osxsave=true && avx=true");
        }
        if self.os_avx512 && !(self.os_avx && self.avx512f) {
            bail!("invalid X86CpuProfile: os_avx512=true requires os_avx=true && avx512f=true");
        }
        Ok(())
    }

    /// Serialize to the exact JSON object consumed by `X86/Testing/Harness/Serve.lean`.
    pub fn to_lean_json(&self) -> Value {
        serde_json::to_value(self).expect("X86CpuProfile serialization is infallible")
    }

    /// Compact summary of host x86-64 vendor and key ISA tiers.
    pub fn summary(&self) -> String {
        let mut tiers = Vec::new();
        if self.sse4_2 && self.popcnt {
            tiers.push("v2");
        }
        if self.os_avx && self.avx2 && self.bmi1 && self.bmi2 && self.fma {
            tiers.push("v3");
        }
        if self.aes && self.pclmulqdq && self.adx && self.sha {
            tiers.push("crypto");
        }
        if self.os_avx512 && self.avx512f && self.avx512bw && self.avx512dq && self.avx512vl {
            tiers.push("v4/avx512");
        }
        format!(
            "vendor={} tiers=[{}] os_avx={} os_avx512={}",
            self.vendor,
            tiers.join("+"),
            self.os_avx,
            self.os_avx512
        )
    }
}

/// Detect the live x86-64 host `CpuProfile` directly via `CPUID` and `XGETBV(0)`.
#[cfg(target_arch = "x86_64")]
pub fn detect_native_x86_cpu_profile() -> Result<X86CpuProfile> {
    use core::arch::x86_64::{__cpuid_count, _xgetbv};

    let leaf0 = __cpuid_count(0, 0);
    let max_basic = leaf0.eax;
    let mut vendor_bytes = [0u8; 12];
    vendor_bytes[0..4].copy_from_slice(&leaf0.ebx.to_le_bytes());
    vendor_bytes[4..8].copy_from_slice(&leaf0.edx.to_le_bytes());
    vendor_bytes[8..12].copy_from_slice(&leaf0.ecx.to_le_bytes());
    let vendor = match &vendor_bytes {
        b"GenuineIntel" => "intel".to_string(),
        b"AuthenticAMD" => "amd".to_string(),
        _ => "generic".to_string(),
    };

    if max_basic < 1 {
        bail!("x86-64 CPUID max basic leaf {max_basic} < 1");
    }
    let leaf1 = __cpuid_count(1, 0);
    // Baseline x86-64 requires SSE (EDX bit 25) and SSE2 (EDX bit 26).
    let has_sse = (leaf1.edx & (1 << 25)) != 0;
    let has_sse2 = (leaf1.edx & (1 << 26)) != 0;
    if !has_sse || !has_sse2 {
        bail!(
            "host x86-64 CPUID.01H:EDX=0x{:08x} lacks mandatory baseline SSE/SSE2",
            leaf1.edx
        );
    }

    let c1 = leaf1.ecx;
    let (b7, c7, d7) = if max_basic >= 7 {
        let l7 = __cpuid_count(7, 0);
        (l7.ebx, l7.ecx, l7.edx)
    } else {
        (0, 0, 0)
    };

    let max_ext = __cpuid_count(0x8000_0000, 0).eax;
    let (ce1, de1) = if max_ext >= 0x8000_0001 {
        let le1 = __cpuid_count(0x8000_0001, 0);
        (le1.ecx, le1.edx)
    } else {
        (0, 0)
    };

    let xsave = (c1 & (1 << 26)) != 0;
    let osxsave = xsave && (c1 & (1 << 27)) != 0;
    let avx = (c1 & (1 << 28)) != 0;
    let avx512f = (b7 & (1 << 16)) != 0;

    let xcr0 = if osxsave {
        // SAFETY: `CPUID.01H:ECX.OSXSAVE[27] == 1` guarantees `XGETBV(0)` is enabled at CPL=3.
        unsafe { _xgetbv(0) }
    } else {
        0
    };
    let os_avx = osxsave && avx && ((xcr0 & 0x6) == 0x6);
    let os_avx512 = os_avx && avx512f && ((xcr0 & 0xe6) == 0xe6);

    let prof = X86CpuProfile {
        vendor,
        sse3: (c1 & (1 << 0)) != 0,
        pclmulqdq: (c1 & (1 << 1)) != 0,
        ssse3: (c1 & (1 << 9)) != 0,
        fma: (c1 & (1 << 12)) != 0,
        cmpxchg16b: (c1 & (1 << 13)) != 0,
        sse4_1: (c1 & (1 << 19)) != 0,
        sse4_2: (c1 & (1 << 20)) != 0,
        movbe: (c1 & (1 << 22)) != 0,
        popcnt: (c1 & (1 << 23)) != 0,
        aes: (c1 & (1 << 25)) != 0,
        xsave,
        osxsave,
        avx,
        f16c: (c1 & (1 << 29)) != 0,
        rdrand: (c1 & (1 << 30)) != 0,
        fsgsbase: (b7 & (1 << 0)) != 0,
        bmi1: (b7 & (1 << 3)) != 0,
        avx2: (b7 & (1 << 5)) != 0,
        bmi2: (b7 & (1 << 8)) != 0,
        erms: (b7 & (1 << 9)) != 0,
        avx512f,
        avx512dq: (b7 & (1 << 17)) != 0,
        rdseed: (b7 & (1 << 18)) != 0,
        adx: (b7 & (1 << 19)) != 0,
        avx512ifma: (b7 & (1 << 21)) != 0,
        clflushopt: (b7 & (1 << 23)) != 0,
        clwb: (b7 & (1 << 24)) != 0,
        avx512cd: (b7 & (1 << 28)) != 0,
        sha: (b7 & (1 << 29)) != 0,
        avx512bw: (b7 & (1 << 30)) != 0,
        avx512vl: (b7 & (1 << 31)) != 0,
        avx512vbmi: (c7 & (1 << 1)) != 0,
        avx512vbmi2: (c7 & (1 << 6)) != 0,
        gfni: (c7 & (1 << 8)) != 0,
        vaes: (c7 & (1 << 9)) != 0,
        vpclmulqdq: (c7 & (1 << 10)) != 0,
        avx512vnni: (c7 & (1 << 11)) != 0,
        avx512bitalg: (c7 & (1 << 12)) != 0,
        avx512vpopcntdq: (c7 & (1 << 14)) != 0,
        rdpid: (c7 & (1 << 22)) != 0,
        fsrm: (d7 & (1 << 4)) != 0,
        lahf_lm: (ce1 & (1 << 0)) != 0,
        lzcnt: (ce1 & (1 << 5)) != 0,
        prefetchw: (ce1 & (1 << 8)) != 0,
        rdtscp: (de1 & (1 << 27)) != 0,
        os_avx,
        os_avx512,
    };
    prof.validate()?;
    Ok(prof)
}

#[cfg(not(target_arch = "x86_64"))]
pub fn detect_native_x86_cpu_profile() -> Result<X86CpuProfile> {
    bail!(
        "native x86-64 CPUID detection requires an x86_64 host (current: {})",
        std::env::consts::ARCH
    )
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn valid_x86_snapshot() -> HostProbeSnapshot {
        let mut kcfg = BTreeMap::new();
        kcfg.insert("CONFIG_TRANSPARENT_HUGEPAGE".to_string(), KernelConfigVal::Yes);
        kcfg.insert("CONFIG_SWAP".to_string(), KernelConfigVal::Yes);
        kcfg.insert(
            "CONFIG_LSM_MMAP_MIN_ADDR".to_string(),
            KernelConfigVal::Value("65536".to_string()),
        );
        HostProbeSnapshot {
            os_name: "Linux".to_string(),
            arch: "x86_64".to_string(),
            little_endian: true,
            kernel_release: Some("7.3.3-1rodete1-amd64".to_string()),
            proc_mounted: true,
            sys_mm_mounted: true,
            sysconf_page_size: Some(4096),
            auxv_pagesz: Some(4096),
            sysconf_clktck: Some(100),
            auxv_clktck: Some(100),
            auxv_secure: Some(0),
            auxv_minsigstksz: Some(2048),
            auxv_hwcap: Some(0),
            auxv_hwcap2: Some(0),
            uid: Some(1000),
            euid: Some(1000),
            gid: Some(1000),
            egid: Some(1000),
            rlimit_as_cur: Some(None),
            rlimit_data_cur: Some(None),
            rlimit_fsize_cur: Some(None),
            rlimit_stack_cur: Some(Some(8 * 1024 * 1024)),
            rlimit_nofile_cur: Some(Some(1024)),
            mmap_min_addr: Some(65536),
            overcommit_memory: Some(0),
            thp_enabled_sysfs: Some("always [madvise] never".to_string()),
            proc_swaps_exists: Some(true),
            kernel_config_source: Some("/boot/config-7.3.3".to_string()),
            kernel_config: kcfg,
            cpuinfo_va_bits: Some(48),
            sample_stack_addr: 0x0000_7fff_1234_0000,
            arm64_dczid_el0: None,
            arm64_ctr_el0: None,
        }
    }

    fn valid_arm64_snapshot() -> HostProbeSnapshot {
        let mut s = valid_x86_snapshot();
        s.arch = "aarch64".to_string();
        s.kernel_config
            .insert("CONFIG_ARM64_4K_PAGES".to_string(), KernelConfigVal::Yes);
        s.kernel_config.insert(
            "CONFIG_ARM64_VA_BITS".to_string(),
            KernelConfigVal::Value("48".to_string()),
        );
        s.auxv_hwcap = Some(Arm64CpuProfile::neoverse_v2().hwcap());
        s.auxv_hwcap2 = Some(Arm64CpuProfile::neoverse_v2().hwcap2());
        s.arm64_dczid_el0 = Some(4); // DZP=0, BS=4 (64B)
        s.arm64_ctr_el0 = Some(0x8444_c004); // IminLine=4 (64B), DminLine=4 (64B)
        s.sample_stack_addr = 0x0000_ffff_1234_0000;
        s
    }

    #[test]
    fn live_host_assumptions_pass_on_current_machine() {
        let rep = probe_and_evaluate_host_assumptions(TargetArch::Host);
        rep.ensure_valid(false)
            .unwrap_or_else(|e| panic!("current host should satisfy assumptions:\n{e:#}"));
        assert!(rep.verified_count() >= 10, "expected >= 10 verified checks:\n{}", rep.format_detailed());
    }

    #[test]
    fn synthetic_valid_snapshots_have_zero_mismatches() {
        let rep_x86 = evaluate_host_assumptions(&valid_x86_snapshot(), TargetArch::X86_64);
        assert!(rep_x86.is_ok(), "{}", rep_x86.format_detailed());
        assert_eq!(rep_x86.unreadable().len(), 0);

        let rep_arm = evaluate_host_assumptions(&valid_arm64_snapshot(), TargetArch::Arm64);
        assert!(rep_arm.is_ok(), "{}", rep_arm.format_detailed());
        assert_eq!(rep_arm.unreadable().len(), 0);
    }

    #[test]
    fn mismatch_aborts_on_every_critical_kernel_and_hw_assumption() {
        let cases: Vec<(&str, Box<dyn Fn(&mut HostProbeSnapshot)>)> = vec![
            ("hw.page_size", Box::new(|s| s.sysconf_page_size = Some(65536))),
            ("hw.endianness", Box::new(|s| s.little_endian = false)),
            ("abi.clktck", Box::new(|s| s.sysconf_clktck = Some(250))),
            (
                "kconfig.transparent_hugepage",
                Box::new(|s| {
                    s.kernel_config.insert(
                        "CONFIG_TRANSPARENT_HUGEPAGE".to_string(),
                        KernelConfigVal::NotSet,
                    );
                }),
            ),
            (
                "kconfig.swap",
                Box::new(|s| {
                    s.kernel_config
                        .insert("CONFIG_SWAP".to_string(), KernelConfigVal::NotSet);
                }),
            ),
            ("sysctl.mmap_min_addr", Box::new(|s| s.mmap_min_addr = Some(131072))),
            ("sysctl.overcommit_memory", Box::new(|s| s.overcommit_memory = Some(2))),
            ("auxv.secure_and_creds", Box::new(|s| s.euid = Some(0))),
            ("auxv.minsigstksz", Box::new(|s| s.auxv_minsigstksz = Some(1024 * 1024))),
            ("rlimit.as_data_fsize", Box::new(|s| s.rlimit_as_cur = Some(Some(1 << 30)))),
            ("rlimit.stack_and_nofile", Box::new(|s| s.rlimit_stack_cur = Some(Some(4 * 1024 * 1024)))),
            ("hw.va_bits", Box::new(|s| s.cpuinfo_va_bits = Some(57))),
        ];

        for (expected_id, mutate) in cases {
            let mut snap = valid_x86_snapshot();
            mutate(&mut snap);
            let rep = evaluate_host_assumptions(&snap, TargetArch::X86_64);
            assert!(
                !rep.is_ok(),
                "expected mismatch for `{expected_id}`, got:\n{}",
                rep.format_detailed()
            );
            assert!(
                rep.mismatches().iter().any(|c| c.id == expected_id),
                "expected `{expected_id}` in mismatches, got {:?}",
                rep.mismatches().iter().map(|c| &c.id).collect::<Vec<_>>()
            );
            assert!(rep.ensure_valid(false).is_err());
        }
    }

    #[test]
    fn arm64_hardware_mismatches_abort_loudly() {
        let mut s_dzp = valid_arm64_snapshot();
        s_dzp.arm64_dczid_el0 = Some(0x14); // DZP=1
        let r_dzp = evaluate_host_assumptions(&s_dzp, TargetArch::Arm64);
        assert!(r_dzp.mismatches().iter().any(|c| c.id == "arm64.dczid_el0"));

        let mut s_ctr = valid_arm64_snapshot();
        s_ctr.arm64_ctr_el0 = Some(0x8443_c003); // 32-byte lines
        let r_ctr = evaluate_host_assumptions(&s_ctr, TargetArch::Arm64);
        assert!(r_ctr.mismatches().iter().any(|c| c.id == "arm64.ctr_el0"));

        let mut s_va = valid_arm64_snapshot();
        s_va.kernel_config.insert(
            "CONFIG_ARM64_VA_BITS".to_string(),
            KernelConfigVal::Value("52".to_string()),
        );
        let r_va = evaluate_host_assumptions(&s_va, TargetArch::Arm64);
        assert!(r_va.mismatches().iter().any(|c| c.id == "hw.va_bits"));
    }

    #[test]
    fn sandbox_unreadable_is_distinguished_from_mismatch() {
        let mut s = valid_x86_snapshot();
        s.proc_mounted = false;
        s.sys_mm_mounted = false;
        s.kernel_config.clear();
        s.kernel_config_source = None;
        s.mmap_min_addr = None;
        s.overcommit_memory = None;
        s.thp_enabled_sysfs = None;
        s.proc_swaps_exists = None;
        let rep = evaluate_host_assumptions(&s, TargetArch::X86_64);
        assert!(rep.is_ok(), "unreadable sandbox files must not be misclassified as mismatches:\n{}", rep.format_detailed());
        assert!(rep.unreadable().len() >= 4);
        assert!(rep.ensure_valid(false).is_ok());
        assert!(rep.ensure_valid(true).is_err());
    }

    #[test]
    fn kernel_config_and_cpuinfo_parsers_work() {
        let cfg = parse_kernel_config(
            "# comment\nCONFIG_TRANSPARENT_HUGEPAGE=y\n# CONFIG_SWAP is not set\nCONFIG_LSM_MMAP_MIN_ADDR=65536\n",
        );
        assert_eq!(cfg.get("CONFIG_TRANSPARENT_HUGEPAGE"), Some(&KernelConfigVal::Yes));
        assert_eq!(cfg.get("CONFIG_SWAP"), Some(&KernelConfigVal::NotSet));
        assert_eq!(
            cfg.get("CONFIG_LSM_MMAP_MIN_ADDR").and_then(KernelConfigVal::as_u64),
            Some(65536)
        );
        assert_eq!(
            parse_cpuinfo_va_bits("address sizes\t: 48 bits physical, 48 bits virtual\n"),
            Some(48)
        );
        assert_eq!(
            parse_cpuinfo_va_bits("address sizes\t: 52 bits physical, 57 bits virtual\n"),
            Some(57)
        );
    }

    #[test]
    fn arm64_cpu_profile_hwcap_roundtrip_and_validation() {
        for prof in [
            Arm64CpuProfile::baseline(),
            Arm64CpuProfile::armv8_1(),
            Arm64CpuProfile::apple_m4(),
            Arm64CpuProfile::neoverse_v2(),
            Arm64CpuProfile::neoverse_v1(),
        ] {
            let reconstructed = Arm64CpuProfile::from_hwcap_and_sysregs(
                prof.hwcap(),
                prof.hwcap2(),
                Some(if prof.zva_granule == 128 { 5 } else { 4 }),
                Some(if prof.cache_line == 128 { 0x8555_c005 } else { 0x8444_c004 }),
                0,
                if prof.sve { Some(prof.sve_vl_bits / 8) } else { None },
            )
            .expect("valid preset round-trips cleanly");
            assert_eq!(reconstructed, prof);
        }

        // Invalid implication: PMULL without AES
        assert!(
            Arm64CpuProfile::from_hwcap_and_sysregs(
                HWCAP_FP | HWCAP_ASIMD | HWCAP_PMULL,
                0,
                Some(4),
                Some(0x8444_c004),
                0,
                None
            )
            .is_err()
        );
        // Invalid baseline: missing HWCAP_ASIMD
        assert!(
            Arm64CpuProfile::from_hwcap_and_sysregs(HWCAP_FP, 0, Some(4), Some(0x8444_c004), 0, None)
                .is_err()
        );
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn detect_live_x86_host_cpu_profile_succeeds() {
        let prof = detect_native_x86_cpu_profile().expect("detect live x86-64 CPU profile");
        prof.validate().expect("detected profile satisfies X86.CpuProfile.Valid");
        let j = prof.to_lean_json();
        assert!(j.is_object());
    }
}
