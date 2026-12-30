// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! AArch64 Linux `SyscallDiff` differential test suite comparing `Arm64.Trusted`
//! (`diff_eval --run-elf`) against `qemu-aarch64` user-mode execution (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (validates Linux AArch64 syscall semantics, one-way W^X
//!   `mprotect(RW -> RX)` freezing, and architectural AArch64 I-cache coherency instructions in
//!   `Arm64/Trusted/` against `qemu-aarch64`).
//! - **How it works:** Compiles tiny freestanding static AArch64 `ET_EXEC` C probes (zero libc or
//!   sysroot dependencies), executes each binary both under `qemu-aarch64` in an isolated
//!   temporary directory and under `diff_eval --run-elf`, and asserts identical termination status
//!   (exit code or signal), `stdout`, and `stderr`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[cfg(unix)]
use std::os::unix::process::ExitStatusExt;

use anyhow::{Context, Result, bail};

use crate::ensure_diff_eval_bin;
use crate::process_e2e::qemu::resolve_qemu_aarch64;
use crate::x86_suite::parse_run_elf_output;

const PINNED_LLVM_VERSION: &str = "22.1.8";

/// Summary of an AArch64 `SyscallDiff` differential run.
#[derive(Debug, Default)]
pub struct Aarch64SyscallDiffResult {
    pub cases_run: usize,
    pub passed: usize,
    pub failures: Vec<String>,
}

/// Expected process termination mode for an AArch64 `SyscallDiff` probe.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Termination {
    Exited(i32),
    Signaled(i32),
    Other,
}

impl std::fmt::Display for Termination {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Termination::Exited(c) => write!(f, "exited({c})"),
            Termination::Signaled(s) => write!(f, "signaled({s})"),
            Termination::Other => write!(f, "other"),
        }
    }
}

struct Aarch64SyscallProbe {
    name: &'static str,
    body: &'static str,
    expected: Termination,
    expected_stdout: &'static str,
}

/// Freestanding AArch64 Linux syscall helpers shared by all AArch64 `SyscallDiff` C probes.
///
/// `_start` calls `probe_main` with a clean frame pointer and link register. All probe output is
/// buffered in `out_buf` and flushed in a single `write(1, ...)` syscall before `exit_group`.
const PROBE_PRELUDE: &str = r#"
typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long u64;
typedef long i64;
typedef int i32;

__attribute__((used, noreturn)) static void probe_main(void);

__asm__(
    ".text\n"
    ".global _start\n"
    ".type _start, %function\n"
    "_start:\n"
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

static inline i64 sys1(u64 nr, u64 a0) {
    return sys6(nr, a0, 0UL, 0UL, 0UL, 0UL, 0UL);
}

static inline i64 sys3(u64 nr, u64 a0, u64 a1, u64 a2) {
    return sys6(nr, a0, a1, a2, 0UL, 0UL, 0UL);
}

static char out_buf[4096];
static u64 out_len = 0;

static void put_ch(char c) {
    if (out_len < sizeof(out_buf)) {
        out_buf[out_len++] = c;
    }
}

static void put_str(const char *s) {
    while (*s) {
        put_ch(*s++);
    }
}

static void put_i64(i64 v) {
    char tmp[32];
    int n = 0;
    u64 uv;
    if (v < 0) {
        put_ch('-');
        uv = (u64)(-(v + 1)) + 1ULL;
    } else {
        uv = (u64)v;
    }
    if (uv == 0) {
        put_ch('0');
        return;
    }
    while (uv > 0) {
        tmp[n++] = (char)('0' + (uv % 10ULL));
        uv /= 10ULL;
    }
    while (n > 0) {
        put_ch(tmp[--n]);
    }
}

static void kv(const char *k, i64 v) {
    put_str(k);
    put_ch('=');
    put_i64(v);
    put_ch('\n');
}

static void flush_out(void) {
    if (out_len > 0) {
        /* SYS_write = 64 */
        (void)sys3(64UL, 1UL, (u64)out_buf, out_len);
        out_len = 0;
    }
}

__attribute__((noreturn)) static void sys_exit_group(i32 code) {
    /* SYS_exit_group = 94 */
    (void)sys1(94UL, (u64)(i64)code);
    for (;;) {
        __asm__ volatile("brk #0");
    }
}
"#;

const AARCH64_SYSCALL_PROBES: &[Aarch64SyscallProbe] = &[Aarch64SyscallProbe {
    name: "vm_wx_jit",
    expected: Termination::Exited(0),
    expected_stdout: "mmap=1\nmp_rx=0\nctr_ok=1\nmp_rx2=0\ncall1=42\ncall2=100\n",
    body: r#"
static void probe_main(void) {
    /* SYS_mmap = 222: mmap(NULL, 4096, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0) */
    i64 p_raw = sys6(222UL, 0UL, 4096UL, 3UL, 0x22UL, (u64)-1L, 0UL);
    kv("mmap", (p_raw > 0 && (p_raw & 0xfffL) == 0) ? 1 : 0);

    /* Emit `add x0, x0, #1; ret` (`0x91000400`, `0xd65f03c0`). */
    volatile u32 *code = (volatile u32 *)(u64)p_raw;
    code[0] = 0x91000400U;
    code[1] = 0xd65f03c0U;

    /* SYS_mprotect = 226: one-way W^X freeze RW -> RX. */
    kv("mp_rx", sys3(226UL, (u64)p_raw, 4096UL, 5UL));

    /* Full architectural AArch64 I-cache coherency sequence (ARMv8-A B2.4.4). */
    u64 ctr = 0;
    __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
    u64 dmin = (ctr >> 16) & 0xfUL;
    u64 imin = ctr & 0xfUL;
    kv("ctr_ok", (ctr != 0UL && dmin <= 6UL && imin <= 6UL) ? 1 : 0);

    u64 dline = 4UL << dmin;
    u64 iline = 4UL << imin;
    u64 start = (u64)p_raw;
    u64 end = start + 8UL;
    for (u64 a = start & ~(dline - 1UL); a < end; a += dline) {
        __asm__ volatile("dc cvau, %0" :: "r"(a) : "memory");
    }
    __asm__ volatile("dsb ish" ::: "memory");
    for (u64 a = start & ~(iline - 1UL); a < end; a += iline) {
        __asm__ volatile("ic ivau, %0" :: "r"(a) : "memory");
    }
    __asm__ volatile("dsb ish" ::: "memory");
    __asm__ volatile("isb" ::: "memory");

    /* Idempotent RX -> RX (must return 0 and preserve synced I-cache). */
    kv("mp_rx2", sys3(226UL, (u64)p_raw, 4096UL, 5UL));

    /* Call the frozen JIT function twice. */
    typedef u64 (*inc_fn)(u64);
    inc_fn f = (inc_fn)(u64)p_raw;
    kv("call1", (i64)f(41ULL));
    kv("call2", (i64)f(99ULL));

    flush_out();
    sys_exit_group(0);
}
"#,
}];

fn non_empty_env(key: &str) -> Option<PathBuf> {
    std::env::var_os(key)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
}

/// Discover `clang` and `ld.lld` capable of cross-compiling freestanding AArch64 `ET_EXEC` probes.
fn discover_aarch64_clang_lld() -> Result<(PathBuf, PathBuf)> {
    let clang = if let Some(p) = non_empty_env("CLANG") {
        p
    } else if let Some(prefix) = non_empty_env("LLVM_PREFIX")
        && prefix.join("bin").join("clang").is_file()
    {
        prefix.join("bin").join("clang")
    } else if let Some(dir) = non_empty_env("ARM64_LLVM_DIR")
        && dir.join("bin").join("clang").is_file()
    {
        dir.join("bin").join("clang")
    } else if let Some(home) = non_empty_env("HOME")
        && home
            .join(".local/opt")
            .join(format!("llvm-{PINNED_LLVM_VERSION}"))
            .join("bin/clang")
            .is_file()
    {
        home.join(".local/opt")
            .join(format!("llvm-{PINNED_LLVM_VERSION}"))
            .join("bin/clang")
    } else if let Ok(p) = which::which("clang-22") {
        p
    } else if let Ok(p) = which::which("clang") {
        p
    } else {
        bail!("unable to find `clang` to build AArch64 SyscallDiff probe binaries")
    };

    let lld = if let Some(p) = non_empty_env("LD_LLD").or_else(|| non_empty_env("LLD")) {
        p
    } else if let Some(parent) = clang.parent().filter(|p| !p.as_os_str().is_empty())
        && parent.join("ld.lld").is_file()
    {
        parent.join("ld.lld")
    } else if let Some(prefix) = non_empty_env("LLVM_PREFIX")
        && prefix.join("bin").join("ld.lld").is_file()
    {
        prefix.join("bin").join("ld.lld")
    } else if let Some(home) = non_empty_env("HOME")
        && home
            .join(".local/opt")
            .join(format!("llvm-{PINNED_LLVM_VERSION}"))
            .join("bin/ld.lld")
            .is_file()
    {
        home.join(".local/opt")
            .join(format!("llvm-{PINNED_LLVM_VERSION}"))
            .join("bin/ld.lld")
    } else if let Ok(p) = which::which("ld.lld") {
        p
    } else {
        bail!("unable to find `ld.lld` to link AArch64 SyscallDiff probe binaries")
    };

    Ok((clang, lld))
}

/// Compile a freestanding static AArch64 `ET_EXEC` probe binary from `c_path`.
fn compile_aarch64_probe(
    clang: &Path,
    lld: &Path,
    c_path: &Path,
    elf_path: &Path,
) -> Result<()> {
    let mut cmd = Command::new(clang);
    cmd.args([
        "--target=aarch64-linux-musl",
        "-static",
        "-nostdlib",
        "-ffreestanding",
        "-fno-builtin",
        "-fno-pie",
        "-fno-stack-protector",
        "-fno-sanitize=all",
        "-fno-unwind-tables",
        "-fno-asynchronous-unwind-tables",
        "-mgeneral-regs-only",
        "-O1",
        "-ffunction-sections",
        "-fdata-sections",
        "-Wall",
        "-Werror",
        "-Wl,--gc-sections",
        "-Wl,--build-id=none",
        "-Wl,--strip-all",
        "-Wl,-e,_start",
    ]);
    if lld.parent().is_some_and(|p| !p.as_os_str().is_empty()) {
        cmd.arg(format!("--ld-path={}", lld.display()));
    } else {
        cmd.arg("-fuse-ld=lld");
    }
    let out = cmd
        .arg("-o")
        .arg(elf_path)
        .arg(c_path)
        .output()
        .with_context(|| format!("invoke {} for {}", clang.display(), c_path.display()))?;
    if !out.status.success() {
        bail!(
            "compiling {} failed:\n{}",
            c_path.display(),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(())
}

/// Parse the `status: ...` line emitted by `diff_eval --run-elf`.
fn parse_lean_termination(raw: &str) -> Termination {
    for line in raw.lines() {
        if let Some(rest) = line.strip_prefix("status: ") {
            if let Some(inner) = rest.strip_prefix("exited(").and_then(|s| s.strip_suffix(')'))
                && let Ok(code) = inner.parse::<i32>()
            {
                return Termination::Exited(code);
            }
            if let Some(inner) = rest
                .strip_prefix("signaled(")
                .and_then(|s| s.strip_suffix(')'))
                && let Ok(sig) = inner.parse::<i32>()
            {
                return Termination::Signaled(sig);
            }
        }
    }
    Termination::Other
}

fn process_termination(status: std::process::ExitStatus) -> Termination {
    if let Some(code) = status.code() {
        return Termination::Exited(code);
    }
    #[cfg(unix)]
    if let Some(sig) = status.signal() {
        return Termination::Signaled(sig);
    }
    Termination::Other
}

/// Compile and execute AArch64 `SyscallDiff` probes under `qemu-aarch64` alone, asserting the
/// expected termination status, exact `stdout`, and empty `stderr`.
pub fn run_aarch64_syscall_probes_qemu_only(
    repo_root: &Path,
    filter: Option<&str>,
) -> Result<Aarch64SyscallDiffResult> {
    let (qemu_bin, _qemu_ver) = resolve_qemu_aarch64(repo_root)?;
    let (clang, lld) = discover_aarch64_clang_lld()?;
    let tmp = tempfile::tempdir().context("create tempdir for AArch64 SyscallDiff")?;

    let mut res = Aarch64SyscallDiffResult::default();
    for probe in AARCH64_SYSCALL_PROBES {
        if let Some(flt) = filter
            && !probe.name.contains(flt)
        {
            continue;
        }
        res.cases_run += 1;

        let c_path = tmp.path().join(format!("{}.c", probe.name));
        let elf_path = tmp.path().join(format!("{}.elf", probe.name));
        let qemu_cwd = tmp.path().join(format!("cwd_{}", probe.name));
        fs::create_dir_all(&qemu_cwd)?;
        fs::write(&c_path, format!("{PROBE_PRELUDE}\n{}", probe.body))?;
        compile_aarch64_probe(&clang, &lld, &c_path, &elf_path)?;

        let qemu_out = Command::new(&qemu_bin)
            .arg(&elf_path)
            .current_dir(&qemu_cwd)
            .env_clear()
            .output()
            .with_context(|| format!("run qemu-aarch64 on probe {}", probe.name))?;
        let qemu_term = process_termination(qemu_out.status);
        let qemu_stdout = String::from_utf8_lossy(&qemu_out.stdout).to_string();
        let qemu_stderr = String::from_utf8_lossy(&qemu_out.stderr).to_string();

        if qemu_term == probe.expected
            && qemu_stdout == probe.expected_stdout
            && qemu_stderr.is_empty()
        {
            res.passed += 1;
        } else {
            res.failures.push(format!(
                "aarch64_syscall_qemu[{}]: expected={} qemu={}\n  \
                 expected_stdout={:?}\n  \
                 qemu_stdout    ={qemu_stdout:?}\n  \
                 qemu_stderr    ={qemu_stderr:?}",
                probe.name, probe.expected, qemu_term, probe.expected_stdout
            ));
        }
    }

    Ok(res)
}

/// Run the AArch64 `SyscallDiff` suite comparing `Arm64.Trusted` (`diff_eval --run-elf`) against
/// `qemu-aarch64` user-mode execution.
pub fn run_aarch64_syscall_diff_suite(
    repo_root: &Path,
    diff_eval_override: Option<&Path>,
    filter: Option<&str>,
) -> Result<Aarch64SyscallDiffResult> {
    let diff_eval_bin = ensure_diff_eval_bin(repo_root, diff_eval_override)?;
    let (qemu_bin, _qemu_ver) = resolve_qemu_aarch64(repo_root)?;
    let (clang, lld) = discover_aarch64_clang_lld()?;
    let tmp = tempfile::tempdir().context("create tempdir for AArch64 SyscallDiff")?;

    let mut res = Aarch64SyscallDiffResult::default();
    for probe in AARCH64_SYSCALL_PROBES {
        if let Some(flt) = filter
            && !probe.name.contains(flt)
        {
            continue;
        }
        res.cases_run += 1;

        let c_path = tmp.path().join(format!("{}.c", probe.name));
        let elf_path = tmp.path().join(format!("{}.elf", probe.name));
        let qemu_cwd = tmp.path().join(format!("cwd_{}", probe.name));
        fs::create_dir_all(&qemu_cwd)?;
        fs::write(&c_path, format!("{PROBE_PRELUDE}\n{}", probe.body))?;
        compile_aarch64_probe(&clang, &lld, &c_path, &elf_path)?;

        // 1. Run under `qemu-aarch64` in an isolated working directory with empty environment.
        let qemu_out = Command::new(&qemu_bin)
            .arg(&elf_path)
            .current_dir(&qemu_cwd)
            .env_clear()
            .output()
            .with_context(|| format!("run qemu-aarch64 on probe {}", probe.name))?;
        let qemu_term = process_termination(qemu_out.status);
        let qemu_stdout = String::from_utf8_lossy(&qemu_out.stdout).to_string();
        let qemu_stderr = String::from_utf8_lossy(&qemu_out.stderr).to_string();

        // 2. Run under Lean `diff_eval --run-elf`.
        let lean_out = Command::new(&diff_eval_bin)
            .args(["--run-elf"])
            .arg(&elf_path)
            .args(["--max-steps", "50000"])
            .output()
            .with_context(|| format!("run Lean diff_eval on probe {}", probe.name))?;
        let lean_raw = String::from_utf8_lossy(&lean_out.stdout).to_string();
        let lean_err = String::from_utf8_lossy(&lean_out.stderr).to_string();
        let lean_term = parse_lean_termination(&lean_raw);
        let (lean_stdout, lean_stderr) = parse_run_elf_output(&lean_raw);

        if qemu_term == probe.expected
            && lean_term == probe.expected
            && qemu_stdout == probe.expected_stdout
            && qemu_stdout == lean_stdout
            && qemu_stderr == lean_stderr
        {
            res.passed += 1;
        } else {
            res.failures.push(format!(
                "aarch64_syscall_diff[{}]: expected={} qemu={} lean={}\n  \
                 qemu_stdout={qemu_stdout:?}\n  \
                 lean_stdout={lean_stdout:?}\n  \
                 qemu_stderr={qemu_stderr:?}\n  \
                 lean_stderr={lean_stderr:?}\n  \
                 lean_raw:\n{lean_raw}\n  \
                 lean_proc_stderr:\n{lean_err}",
                probe.name, probe.expected, qemu_term, lean_term
            ));
        }
    }

    Ok(res)
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    fn skip_probe(msg: &str) {
        if std::env::var("REQUIRE_AARCH64_ABI_PROBE").as_deref() == Ok("1") {
            panic!("REQUIRE_AARCH64_ABI_PROBE=1 but {msg}");
        }
        eprintln!("skipping aarch64_syscall_diff: {msg}");
    }

    #[test]
    fn test_aarch64_wx_jit_probe_qemu() {
        let repo_root = crate::default_repo_root();
        if let Err(err) = resolve_qemu_aarch64(&repo_root) {
            skip_probe(&format!("qemu-aarch64 unavailable: {err}"));
            return;
        }
        if let Err(err) = discover_aarch64_clang_lld() {
            skip_probe(&format!("AArch64 clang/ld.lld unavailable: {err}"));
            return;
        }
        let res = run_aarch64_syscall_probes_qemu_only(&repo_root, Some("vm_wx_jit"))
            .expect("AArch64 vm_wx_jit QEMU execution");
        assert!(
            res.failures.is_empty(),
            "AArch64 vm_wx_jit QEMU probe failures ({}/{} passed):\n{}",
            res.passed,
            res.cases_run,
            res.failures.join("\n")
        );
        assert_eq!(res.cases_run, 1);
    }

    #[test]
    fn test_aarch64_qemu_syscall_diff() {
        let repo_root = crate::default_repo_root();
        if let Err(err) = resolve_qemu_aarch64(&repo_root) {
            skip_probe(&format!("qemu-aarch64 unavailable: {err}"));
            return;
        }
        if let Err(err) = discover_aarch64_clang_lld() {
            skip_probe(&format!("AArch64 clang/ld.lld unavailable: {err}"));
            return;
        }
        let res = run_aarch64_syscall_diff_suite(&repo_root, None, None)
            .expect("AArch64 QEMU vs Lean SyscallDiff execution");
        assert!(
            res.failures.is_empty(),
            "AArch64 SyscallDiff mismatches ({}/{} passed):\n{}",
            res.passed,
            res.cases_run,
            res.failures.join("\n")
        );
        assert_eq!(res.cases_run, AARCH64_SYSCALL_PROBES.len());
    }

    #[test]
    fn test_aarch64_wx_jit_unsynced_icache_fails_closed() {
        let repo_root = crate::default_repo_root();
        let (clang, lld) = match discover_aarch64_clang_lld() {
            Ok(pair) => pair,
            Err(err) => {
                skip_probe(&format!("AArch64 clang/ld.lld unavailable: {err}"));
                return;
            }
        };
        let diff_eval_bin =
            ensure_diff_eval_bin(&repo_root, None).expect("ensure `diff_eval` binary");
        let tmp = tempfile::tempdir().expect("create tempdir");
        let c_path = tmp.path().join("vm_wx_jit_unsynced.c");
        let elf_path = tmp.path().join("vm_wx_jit_unsynced.elf");
        let body = r#"
static void probe_main(void) {
    i64 p_raw = sys6(222UL, 0UL, 4096UL, 3UL, 0x22UL, (u64)-1L, 0UL);
    volatile u32 *code = (volatile u32 *)(u64)p_raw;
    code[0] = 0x91000400U;
    code[1] = 0xd65f03c0U;
    (void)sys3(226UL, (u64)p_raw, 4096UL, 5UL);
    /* Intentionally skip DC CVAU / DSB ISH / IC IVAU / DSB ISH / ISB. */
    typedef u64 (*inc_fn)(u64);
    inc_fn f = (inc_fn)(u64)p_raw;
    kv("call1", (i64)f(41ULL));
    flush_out();
    sys_exit_group(0);
}
"#;
        fs::write(&c_path, format!("{PROBE_PRELUDE}\n{body}")).expect("write probe source");
        compile_aarch64_probe(&clang, &lld, &c_path, &elf_path).expect("compile unsynced probe");

        let lean_out = Command::new(&diff_eval_bin)
            .args(["--run-elf"])
            .arg(&elf_path)
            .args(["--max-steps", "50000"])
            .output()
            .expect("invoke diff_eval --run-elf on unsynced probe");
        let lean_raw = String::from_utf8_lossy(&lean_out.stdout);
        assert!(
            !lean_out.status.success(),
            "expected unsynced W^X JIT fetch to fail closed, got exit 0:\n{lean_raw}"
        );
        assert!(
            lean_raw.contains("status: fault: unsynced I-cache"),
            "expected `status: fault: unsynced I-cache` in diff_eval output, got:\n{lean_raw}"
        );
    }
}
