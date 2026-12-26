// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Native Linux x86-64 `SyscallDiff` differential test suite comparing `X86.Trusted.Syscalls`
//! (`x86_diff_eval --run-elf`) against direct native Linux x86-64 kernel execution (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (validates the Linux `7.3` x86-64 syscall numbers, UAPI flags,
//!   144-byte `struct stat` layout, `arch_prctl`, `poll`/`ppoll`, `open`/`openat`, VM allocator,
//!   signal, `tkill`/`tgkill`, and `futex` handlers in `X86/Trusted/Syscalls*.lean` and
//!   `AsmCore/Syscalls/` against the host Linux x86-64 kernel).
//! - **How it works:** Compiles tiny freestanding static x86-64 `ET_EXEC` C probes (zero libc
//!   dependencies), executes each binary both natively in a fresh isolated temporary directory and
//!   under `x86_diff_eval --run-elf`, and asserts identical termination status (exit code or signal),
//!   `stdout`, and `stderr`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[cfg(unix)]
use std::os::unix::process::ExitStatusExt;

use anyhow::{Context, Result, bail};

use crate::x86_lean::ensure_x86_diff_eval_bin;
use crate::x86_suite::parse_run_elf_output;

/// Summary of the native Linux x86-64 `SyscallDiff` differential run.
#[derive(Debug, Default)]
pub struct X86SyscallDiffResult {
    pub cases_run: usize,
    pub passed: usize,
    pub failures: Vec<String>,
}

/// Expected process termination mode for a `SyscallDiff` probe.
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

struct SyscallProbe {
    name: &'static str,
    body: &'static str,
    expected: Termination,
}

/// Freestanding x86-64 Linux syscall helpers shared by all `SyscallDiff` C probes.
///
/// `_start` aligns `%rsp` to 16 bytes before calling `probe_main`. All probe output is buffered
/// in `out_buf` and flushed in a single `write(1, ...)` syscall at exit.
const PROBE_PRELUDE: &str = r#"
typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long u64;
typedef long i64;
typedef int i32;

__attribute__((used)) static void probe_main(void);

__asm__(
    ".globl _start\n"
    "_start:\n"
    "  xor %ebp, %ebp\n"
    "  and $-16, %rsp\n"
    "  call probe_main\n"
);

static inline i64 sys0(i64 nr) {
    i64 ret;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr)
        : "rcx", "r11", "memory");
    return ret;
}

static inline i64 sys1(i64 nr, i64 a0) {
    i64 ret;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0)
        : "rcx", "r11", "memory");
    return ret;
}

static inline i64 sys2(i64 nr, i64 a0, i64 a1) {
    i64 ret;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0), "S"(a1)
        : "rcx", "r11", "memory");
    return ret;
}

static inline i64 sys3(i64 nr, i64 a0, i64 a1, i64 a2) {
    i64 ret;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0), "S"(a1), "d"(a2)
        : "rcx", "r11", "memory");
    return ret;
}

static inline i64 sys4(i64 nr, i64 a0, i64 a1, i64 a2, i64 a3) {
    i64 ret;
    register i64 r10 __asm__("r10") = a3;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0), "S"(a1), "d"(a2), "r"(r10)
        : "rcx", "r11", "memory");
    return ret;
}

static inline i64 sys5(i64 nr, i64 a0, i64 a1, i64 a2, i64 a3, i64 a4) {
    i64 ret;
    register i64 r10 __asm__("r10") = a3;
    register i64 r8 __asm__("r8") = a4;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0), "S"(a1), "d"(a2), "r"(r10), "r"(r8)
        : "rcx", "r11", "memory");
    return ret;
}

static inline i64 sys6(i64 nr, i64 a0, i64 a1, i64 a2, i64 a3, i64 a4, i64 a5) {
    i64 ret;
    register i64 r10 __asm__("r10") = a3;
    register i64 r8 __asm__("r8") = a4;
    register i64 r9 __asm__("r9") = a5;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0), "S"(a1), "d"(a2), "r"(r10), "r"(r8), "r"(r9)
        : "rcx", "r11", "memory");
    return ret;
}

static inline __attribute__((noreturn)) void sys_exit(i64 code) {
    __asm__ volatile ("syscall" : : "a"(231L), "D"(code) : "rcx", "r11", "memory");
    __builtin_unreachable();
}

static char out_buf[1024];
static u64 out_len = 0;

static void put_ch(char c) {
    if (out_len < sizeof(out_buf)) out_buf[out_len++] = c;
}

static void put_str(const char *s) {
    while (*s) put_ch(*s++);
}

static void put_i64(i64 v) {
    char tmp[24];
    int pos = 0;
    u64 mag;
    if (v < 0) {
        put_ch('-');
        mag = (u64)(-(v + 1)) + 1ULL;
    } else {
        mag = (u64)v;
    }
    if (mag == 0) {
        put_ch('0');
        return;
    }
    while (mag > 0) {
        tmp[pos++] = (char)('0' + (mag % 10));
        mag /= 10;
    }
    while (pos > 0) put_ch(tmp[--pos]);
}

static void kv(const char *key, i64 val) {
    put_str(key);
    put_ch('=');
    put_i64(val);
    put_ch('\n');
}

static void flush_out(void) {
    if (out_len > 0) sys3(1L, 1L, (i64)out_buf, (i64)out_len);
}

static u32 load_le32(const u8 *p) {
    return (u32)p[0] | ((u32)p[1] << 8) | ((u32)p[2] << 16) | ((u32)p[3] << 24);
}

static u64 load_le64(const u8 *p) {
    return (u64)load_le32(p) | ((u64)load_le32(p + 4) << 32);
}
"#;

const SYSCALL_PROBES: &[SyscallProbe] = &[
    SyscallProbe {
        name: "arch_prctl_fs",
        expected: Termination::Exited(0),
        body: r#"
static u64 tls_fs[4] = { 0x1010101010101010ULL, 0x2020202020202020ULL, 0x1122334455667788ULL, 0 };

static void probe_main(void) {
    // ARCH_SET_FS with non-zero upper 32 bits (Linux truncates `int code` to 32-bit 0x1002).
    kv("set_fs", sys2(158L, (i64)0xdeadbeef00001002ULL, (i64)tls_fs));
    u64 fs_val = 0;
    __asm__ volatile ("mov %%fs:16, %0" : "=r"(fs_val));
    kv("fs16", fs_val == 0x1122334455667788ULL ? 1 : 0);

    u64 got_fs = 0;
    kv("get_fs", sys2(158L, 0x1003L, (i64)&got_fs));
    kv("fs_eq", got_fs == (u64)tls_fs ? 1 : 0);
    kv("efault", sys2(158L, 0x1003L, 0L));
    kv("guard", sys2(158L, 0x1002L, (i64)0x7ffffffff000ULL));
    kv("noncan", sys2(158L, 0x1002L, (i64)0x800000000000ULL));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "arch_prctl_gs",
        expected: Termination::Exited(0),
        body: r#"
static u64 tls_gs[4] = { 0xaaaaaaaaaaaaaaaaULL, 0xfeedfacecafebeefULL, 0, 0 };

static void probe_main(void) {
    kv("set_gs", sys2(158L, 0x1001L, (i64)tls_gs));
    u64 gs_val = 0;
    __asm__ volatile ("mov %%gs:8, %0" : "=r"(gs_val));
    kv("gs8", gs_val == 0xfeedfacecafebeefULL ? 1 : 0);

    u64 got_gs = 0;
    kv("get_gs", sys2(158L, 0x1004L, (i64)&got_gs));
    kv("gs_eq", got_gs == (u64)tls_gs ? 1 : 0);
    kv("guard", sys2(158L, 0x1001L, (i64)0x7ffffffff000ULL));
    kv("efault", sys2(158L, 0x1004L, 0L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "stat_lstat_layout",
        expected: Termination::Exited(0),
        body: r#"
static const char payload65[65] =
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef!";
static u64 stwords[20]; // 144-byte x86-64 `struct stat` + 16-byte canary

static void check_stat(const char *tag, i64 rc, u64 expect_type, u64 expect_size) {
    const u8 *stbuf = (const u8 *)stwords;
    u64 nlink   = load_le64(stbuf + 16);
    u32 mode    = load_le32(stbuf + 24);
    u64 size    = load_le64(stbuf + 48);
    u64 blksize = load_le64(stbuf + 56);
    u64 blocks  = load_le64(stbuf + 64);
    i64 ok = (rc == 0 &&
              (u64)(mode & 0170000U) == expect_type &&
              blksize > 0 &&
              stwords[18] == 0x5a5a5a5a5a5a5a5aULL &&
              stwords[19] == 0xa5a5a5a5a5a5a5a5ULL);
    if (expect_type == 0100000U) {
        ok = ok && (nlink == 1) && (size == expect_size) && (blocks > 0);
    } else {
        ok = ok && (nlink >= 2);
    }
    kv(tag, ok ? 1 : 0);
}

static void probe_main(void) {
    i64 fd = sys4(257L, -100L, (i64)"stat_probe.bin", 0x242L, 0644L);
    kv("w65", sys3(1L, fd, (i64)payload65, 65L));
    kv("cls", sys1(3L, fd));

    stwords[18] = 0x5a5a5a5a5a5a5a5aULL; stwords[19] = 0xa5a5a5a5a5a5a5a5ULL;
    check_stat("stat", sys2(4L, (i64)"stat_probe.bin", (i64)stwords), 0100000U, 65);

    stwords[18] = 0x5a5a5a5a5a5a5a5aULL; stwords[19] = 0xa5a5a5a5a5a5a5a5ULL;
    check_stat("lstat", sys2(6L, (i64)"stat_probe.bin", (i64)stwords), 0100000U, 65);

    stwords[18] = 0x5a5a5a5a5a5a5a5aULL; stwords[19] = 0xa5a5a5a5a5a5a5a5ULL;
    check_stat("dot", sys2(4L, (i64)".", (i64)stwords), 0040000U, 0);

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "newfstatat_fstat_layout",
        expected: Termination::Exited(0),
        body: r#"
static const char payload65[65] =
    "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef!";
static u64 stwords[20];

static void check_reg65(const char *tag, i64 rc) {
    const u8 *stbuf = (const u8 *)stwords;
    u64 nlink   = load_le64(stbuf + 16);
    u32 mode    = load_le32(stbuf + 24);
    u64 size    = load_le64(stbuf + 48);
    u64 blksize = load_le64(stbuf + 56);
    u64 blocks  = load_le64(stbuf + 64);
    i64 ok = (rc == 0 && (mode & 0170000U) == 0100000U && nlink == 1 &&
              size == 65 && blksize > 0 && blocks > 0 &&
              stwords[18] == 0x5a5a5a5a5a5a5a5aULL &&
              stwords[19] == 0xa5a5a5a5a5a5a5a5ULL);
    kv(tag, ok ? 1 : 0);
}

static void probe_main(void) {
    i64 fd = sys4(257L, -100L, (i64)"nf_probe.bin", 0x242L, 0644L);
    kv("w65", sys3(1L, fd, (i64)payload65, 65L));

    stwords[18] = 0x5a5a5a5a5a5a5a5aULL; stwords[19] = 0xa5a5a5a5a5a5a5a5ULL;
    check_reg65("nf_path", sys4(262L, -100L, (i64)"nf_probe.bin", (i64)stwords, 0L));

    stwords[18] = 0x5a5a5a5a5a5a5a5aULL; stwords[19] = 0xa5a5a5a5a5a5a5a5ULL;
    check_reg65("nf_empty", sys4(262L, fd, (i64)"", (i64)stwords, 0x1000L));

    stwords[18] = 0x5a5a5a5a5a5a5a5aULL; stwords[19] = 0xa5a5a5a5a5a5a5a5ULL;
    check_reg65("fstat", sys2(5L, fd, (i64)stwords));

    kv("cls", sys1(3L, fd));
    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "stat_empty_and_errors",
        expected: Termination::Exited(0),
        body: r#"
static u64 stwords[20];

static void probe_main(void) {
    i64 fd0 = sys4(257L, -100L, (i64)"stat_empty.bin", 0x242L, 0644L);
    kv("cls0", sys1(3L, fd0));

    stwords[18] = 0x5a5a5a5a5a5a5a5aULL;
    kv("lstat0", sys2(6L, (i64)"stat_empty.bin", (i64)stwords));
    const u8 *stbuf = (const u8 *)stwords;
    kv("sz0", (i64)load_le64(stbuf + 48));
    kv("blk0", (i64)load_le64(stbuf + 64));
    kv("can", stwords[18] == 0x5a5a5a5a5a5a5a5aULL ? 1 : 0);

    kv("enoent", sys2(4L, (i64)"no_such_file.bin", (i64)stwords));
    kv("enotdir", sys2(4L, (i64)"stat_empty.bin/", (i64)stwords));
    kv("efault", sys2(4L, (i64)"stat_empty.bin", 0L));
    kv("ebadf", sys2(5L, 99L, (i64)stwords));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "poll_basic",
        expected: Termination::Exited(0),
        body: r#"
struct pollfd_t {
    i32 fd;
    short events;
    short revents;
};

static struct pollfd_t ufds[3] = {
    { 0, 0, 0x5555 },
    { 1, 0, 0x5555 },
    { 2, 0, 0x5555 },
};

static void probe_main(void) {
    kv("stdio", sys3(7L, (i64)ufds, 3L, 0L));
    kv("revs", ufds[0].revents | ufds[1].revents | ufds[2].revents);
    kv("zero", sys3(7L, 0L, 0L, 0L));
    kv("efault", sys3(7L, 0x1000L, 1L, 0L));
    kv("einval", sys3(7L, (i64)ufds, (i64)0xffffffffUL, 0L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "ppoll_basic",
        expected: Termination::Exited(0),
        body: r#"
struct pollfd_t {
    i32 fd;
    short events;
    short revents;
};
struct timespec_t {
    i64 tv_sec;
    i64 tv_nsec;
};

static struct pollfd_t ufds[3] = {
    { 0, 0, 0x7777 },
    { 1, 0, 0x7777 },
    { 2, 0, 0x7777 },
};
static const struct timespec_t ts0 = { 0, 0 };
static const struct timespec_t ts_bad_nsec = { 0, 1000000000L };
static const struct timespec_t ts_neg_sec = { -1, 0 };
static const u64 dummy_mask = 0;

static void probe_main(void) {
    kv("stdio", sys5(271L, (i64)ufds, 3L, (i64)&ts0, 0L, 8L));
    kv("revs", ufds[0].revents | ufds[1].revents | ufds[2].revents);
    kv("nsec", sys5(271L, (i64)ufds, 3L, (i64)&ts_bad_nsec, 0L, 8L));
    kv("neg", sys5(271L, (i64)ufds, 3L, (i64)&ts_neg_sec, 0L, 8L));
    kv("efault", sys5(271L, (i64)ufds, 3L, 0x1000L, 0L, 8L));
    kv("sigsz", sys5(271L, (i64)ufds, 3L, (i64)&ts0, (i64)&dummy_mask, 4L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "open_x86_flags",
        expected: Termination::Exited(0),
        body: r#"
// x86-64 O_DIRECTORY (0x10000) and O_NOFOLLOW (0x20000) differ from ARM64 (0x4000 / 0x8000).
#define X86_O_RDONLY    0x00000
#define X86_O_RDWR      0x00002
#define X86_O_CREAT     0x00040
#define X86_O_TRUNC     0x00200
#define X86_O_DIRECTORY 0x10000
#define X86_O_CLOEXEC   0x80000

static void probe_main(void) {
    i64 fd = sys3(2L, (i64)"x86_open_file.txt", X86_O_CREAT | X86_O_RDWR | X86_O_TRUNC, 0644L);
    kv("mk", fd >= 3 ? 1 : 0);
    kv("w", sys3(1L, fd, (i64)"hello-x86", 9L));
    kv("c1", sys1(3L, fd));

    // x86-64 O_DIRECTORY on regular file -> -ENOTDIR (-20).
    kv("reg_odir", sys3(2L, (i64)"x86_open_file.txt", X86_O_RDONLY | X86_O_DIRECTORY, 0L));

    // x86-64 O_DIRECTORY on "." -> succeeds.
    i64 dfd = sys3(2L, (i64)".", X86_O_RDONLY | X86_O_DIRECTORY | X86_O_CLOEXEC, 0L);
    kv("dot_odir", dfd >= 3 ? 1 : 0);
    kv("c2", sys1(3L, dfd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "openat_nofollow_and_read",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDONLY   0x00000
#define X86_O_RDWR     0x00002
#define X86_O_CREAT    0x00040
#define X86_O_TRUNC    0x00200
#define X86_O_NOFOLLOW 0x20000

static char rbuf[16];

static void probe_main(void) {
    i64 fd = sys4(257L, -100L, (i64)"nf_read.txt", X86_O_CREAT | X86_O_RDWR | X86_O_TRUNC, 0644L);
    kv("w", sys3(1L, fd, (i64)"hello-x86", 9L));
    kv("c1", sys1(3L, fd));

    i64 rfd = sys4(257L, -100L, (i64)"nf_read.txt", X86_O_RDONLY | X86_O_NOFOLLOW, 0L);
    kv("nf_ok", rfd >= 3 ? 1 : 0);
    i64 nr = sys3(0L, rfd, (i64)rbuf, 16L);
    kv("rlen", nr);
    int eq = (nr == 9);
    const char *exp = "hello-x86";
    for (int i = 0; i < 9 && eq; i++) {
        if (rbuf[i] != exp[i]) eq = 0;
    }
    kv("eq", eq);
    kv("c2", sys1(3L, rfd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "openat_errors_create",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDWR      0x00002
#define X86_O_CREAT     0x00040
#define X86_O_EXCL      0x00080

static void probe_main(void) {
    i64 fd = sys4(257L, -100L, (i64)"exists.txt", X86_O_CREAT | X86_O_RDWR, 0644L);
    kv("mk", fd >= 3 ? 1 : 0);
    kv("cls", sys1(3L, fd));
    kv("eexist", sys4(257L, -100L, (i64)"exists.txt", X86_O_CREAT | X86_O_EXCL | X86_O_RDWR, 0644L));
    kv("slash_creat", sys4(257L, -100L, (i64)"newdir/", X86_O_CREAT | X86_O_RDWR, 0644L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        // Linux 6.4+ rejects `O_CREAT | O_DIRECTORY` with `-EINVAL` in `build_open_flags`
        // (matching `AsmCore/Syscalls/Fs/Open.lean`); older kernels return `-ENOTDIR`.
        name: "openat_creat_odir",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDWR      0x00002
#define X86_O_CREAT     0x00040
#define X86_O_DIRECTORY 0x10000

static void probe_main(void) {
    i64 fd = sys4(257L, -100L, (i64)"exists.txt", X86_O_CREAT | X86_O_RDWR, 0644L);
    kv("mk", fd >= 3 ? 1 : 0);
    kv("cls", sys1(3L, fd));
    kv("creat_odir", sys4(257L, -100L, (i64)"exists.txt", X86_O_CREAT | X86_O_DIRECTORY, 0644L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "openat_errors_path",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDONLY 0x00000
#define X86_O_WRONLY 0x00001

static void probe_main(void) {
    kv("enoent", sys4(257L, -100L, (i64)"no_such_open.txt", X86_O_RDONLY, 0L));
    kv("dot_wr", sys4(257L, -100L, (i64)".", X86_O_WRONLY, 0L));
    kv("empty", sys4(257L, -100L, (i64)"", X86_O_RDONLY, 0L));
    kv("efault", sys4(257L, -100L, 0L, X86_O_RDONLY, 0L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "vm_mmap_mprotect_munmap",
        expected: Termination::Exited(0),
        body: r#"
static void probe_main(void) {
    kv("len0", sys6(9L, 0L, 0L, 3L, 0x22L, -1L, 0L));

    i64 p_raw = sys6(9L, 0L, 8192L, 3L, 0x22L, -1L, 0L);
    kv("mmap", (p_raw > 0 && (p_raw & 0xfffL) == 0) ? 1 : 0);
    volatile u8 *p = (volatile u8 *)(u64)p_raw;
    kv("z", (p[0] == 0 && p[4095] == 0 && p[4096] == 0 && p[8191] == 0) ? 1 : 0);
    p[0] = 0x5a;
    p[4095] = 0x3c;

    kv("mp_none", sys3(10L, p_raw, 4096L, 0L));
    kv("mp_rw", sys3(10L, p_raw, 4096L, 3L));
    kv("mp_ok", (p[0] == 0x5a && p[4095] == 0x3c) ? 1 : 0);
    kv("mp_unal", sys3(10L, p_raw + 1L, 4096L, 3L));

    kv("unmap", sys2(11L, p_raw, 8192L));
    kv("unmap_u", sys2(11L, p_raw + 1L, 4096L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "vm_wx_jit",
        expected: Termination::Exited(0),
        body: r#"
static void probe_main(void) {
    /* mmap 1 page RW */
    i64 p_raw = sys6(9L, 0L, 4096L, 3L, 0x22L, -1L, 0L);
    kv("mmap", (p_raw > 0 && (p_raw & 0xfffL) == 0) ? 1 : 0);
    volatile u8 *p = (volatile u8 *)(u64)p_raw;
    /* Emit `lea rax, [rdi + 1]; ret` (48 8d 47 01 c3) */
    p[0] = 0x48; p[1] = 0x8d; p[2] = 0x47; p[3] = 0x01; p[4] = 0xc3;

    /* One-way W^X freeze: RW -> RX */
    kv("mp_rx", sys3(10L, p_raw, 4096L, 5L));
    /* Idempotent RX -> RX */
    kv("mp_rx2", sys3(10L, p_raw, 4096L, 5L));

    /* Call the frozen JIT function twice */
    typedef u64 (*inc_fn)(u64);
    inc_fn f = (inc_fn)(u64)p_raw;
    kv("call1", (i64)f(41ULL));
    kv("call2", (i64)f(99ULL));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "vm_mremap",
        expected: Termination::Exited(0),
        body: r#"
static void probe_main(void) {
    i64 p_raw = sys6(9L, 0L, 8192L, 3L, 0x22L, -1L, 0L);
    volatile u8 *p = (volatile u8 *)(u64)p_raw;
    p[0] = 0x5a;
    p[4095] = 0x3c;

    i64 p_shrunk = sys4(25L, p_raw, 8192L, 4096L, 0L);
    kv("shr", p_shrunk == p_raw ? 1 : 0);

    i64 p_grown = sys4(25L, p_raw, 4096L, 12288L, 1L);
    kv("grw", (p_grown > 0 && (p_grown & 0xfffL) == 0) ? 1 : 0);
    volatile u8 *p2 = (volatile u8 *)(u64)p_grown;
    kv("dat", (p2[0] == 0x5a && p2[4095] == 0x3c && p2[4096] == 0 && p2[12287] == 0) ? 1 : 0);
    kv("unal", sys4(25L, p_grown + 1L, 4096L, 4096L, 0L));
    kv("new0", sys4(25L, p_grown, 4096L, 0L, 0L));
    kv("unm", sys2(11L, p_grown, 12288L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "vm_brk",
        expected: Termination::Exited(0),
        body: r#"
static void probe_main(void) {
    i64 b0 = sys1(12L, 0L);
    kv("q", b0 > 0 ? 1 : 0);
    i64 b1 = sys1(12L, b0 + 4096L);
    kv("grow", b1 == b0 + 4096L ? 1 : 0);
    volatile u64 *bp = (volatile u64 *)(u64)b0;
    *bp = 0x123456789abcdef0ULL;
    kv("rw", *bp == 0x123456789abcdef0ULL ? 1 : 0);
    i64 b2 = sys1(12L, b0);
    kv("shr", b2 == b0 ? 1 : 0);

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "rt_sigprocmask",
        expected: Termination::Exited(0),
        body: r#"
static const u64 k_set_block = 0x40120ULL; // SIGABRT (0x20) | SIGKILL (0x100) | SIGSTOP (0x40000)
static const u64 k_set_abrt  = 0x20ULL;
static const u64 k_set_quit  = 0x4ULL;
static u64 g_old = 0xdeadbeefULL;
static u64 g_cur = 0;

static void probe_main(void) {
    kv("badsz", sys4(14L, 0L, (i64)&k_set_block, (i64)&g_old, 4L));
    kv("blk", sys4(14L, 0L, (i64)&k_set_block, (i64)&g_old, 8L));
    kv("old0", g_old == 0ULL ? 1 : 0);
    kv("q1", sys4(14L, 0L, 0L, (i64)&g_cur, 8L));
    kv("c1", g_cur == 0x20ULL ? 1 : 0);
    kv("unblk", sys4(14L, 1L, (i64)&k_set_abrt, 0L, 8L));
    kv("set", sys4(14L, 2L, (i64)&k_set_quit, (i64)&g_cur, 8L));
    kv("c2", g_cur == 0ULL ? 1 : 0);
    kv("how", sys4(14L, 99L, (i64)&k_set_quit, 0L, 8L));
    kv("ef", sys4(14L, 0L, 0x1000L, 0L, 8L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "sigaltstack",
        expected: Termination::Exited(0),
        body: r#"
struct stack_t_x86 {
    u64 ss_sp;
    i32 ss_flags;
    u32 _pad;
    u64 ss_size;
};

static u8 alt_stack_mem[8192];
static struct stack_t_x86 g_oss;
static struct stack_t_x86 g_small = { (u64)alt_stack_mem, 0, 0, 1024ULL };
static struct stack_t_x86 g_ok_stk = { (u64)alt_stack_mem, 0, 0, 4096ULL };
static struct stack_t_x86 g_bad_flags = { (u64)alt_stack_mem, 0x10, 0, 4096ULL };
static struct stack_t_x86 g_dis = { 0, 2, 0, 0 };

static void probe_main(void) {
    // x86-64 MINSIGSTKSZ = 2048 (1024 -> ENOMEM; 4096 -> OK, unlike ARM64's 5120).
    kv("q0", sys2(131L, 0L, (i64)&g_oss));
    kv("f0", g_oss.ss_flags);
    kv("sm", sys2(131L, (i64)&g_small, 0L));
    kv("s4k", sys2(131L, (i64)&g_ok_stk, (i64)&g_oss));
    kv("q1", sys2(131L, 0L, (i64)&g_oss));
    kv("ok", (g_oss.ss_sp == (u64)alt_stack_mem && g_oss.ss_size == 4096ULL && g_oss.ss_flags == 0) ? 1 : 0);
    kv("bf", sys2(131L, (i64)&g_bad_flags, 0L));
    kv("dis", sys2(131L, (i64)&g_dis, 0L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "rt_sigaction_errors",
        expected: Termination::Exited(0),
        body: r#"
struct k_sigaction_t {
    u64 handler;
    u64 flags;
    u64 restorer;
    u64 mask;
};

static const struct k_sigaction_t g_act_ign = { 1ULL, 0x04000000ULL, 0x123400ULL, 0x40101ULL };

static void probe_main(void) {
    kv("badsz", sys4(13L, 6L, (i64)&g_act_ign, 0L, 4L));
    kv("sig0", sys4(13L, 0L, (i64)&g_act_ign, 0L, 8L));
    kv("sig65", sys4(13L, 65L, (i64)&g_act_ign, 0L, 8L));
    kv("kill", sys4(13L, 9L, (i64)&g_act_ign, 0L, 8L));
    kv("stop", sys4(13L, 19L, (i64)&g_act_ign, 0L, 8L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "rt_sigaction_roundtrip",
        expected: Termination::Exited(0),
        body: r#"
struct k_sigaction_t {
    u64 handler;
    u64 flags;
    u64 restorer;
    u64 mask;
};

static const struct k_sigaction_t g_act_ign = { 1ULL, 0x04000000ULL, 0x123400ULL, 0x40101ULL };
static const struct k_sigaction_t g_act_dfl = { 0ULL, 0ULL, 0ULL, 0ULL };
static struct k_sigaction_t g_oldact;
static struct k_sigaction_t g_qact;

static void probe_main(void) {
    // Verify SA_RESTORER (0x04000000) preservation in X86_UAPI_SA_FLAGS + SIGKILL/SIGSTOP strip.
    kv("set", sys4(13L, 6L, (i64)&g_act_ign, (i64)&g_oldact, 8L));
    kv("old", (i64)g_oldact.handler);
    kv("q", sys4(13L, 6L, 0L, (i64)&g_qact, 8L));
    kv("qh", (i64)g_qact.handler);
    kv("qf", g_qact.flags == 0x04000000ULL ? 1 : 0);
    kv("qm", g_qact.mask == 1ULL ? 1 : 0);
    kv("rst", sys4(13L, 6L, (i64)&g_act_dfl, 0L, 8L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "tkill_validation",
        expected: Termination::Exited(0),
        body: r#"
static void probe_main(void) {
    i64 tid = sys0(186L);
    kv("pos", tid > 0 ? 1 : 0);
    kv("t0", sys2(200L, 0L, 0L));
    kv("esrch", sys2(200L, 0x400001L, 0L));
    kv("sig0", sys2(200L, tid, 0L));
    kv("sig65", sys2(200L, tid, 65L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "tgkill_validation",
        expected: Termination::Exited(0),
        body: r#"
static void probe_main(void) {
    i64 pid = sys0(39L);
    i64 tid = sys0(186L);
    kv("eq", pid == tid ? 1 : 0);
    kv("g0", sys3(234L, 0L, tid, 0L));
    kv("t0", sys3(234L, pid, 0L, 0L));
    kv("esrch", sys3(234L, pid, 0x400001L, 0L));
    kv("mis", sys3(234L, pid + 1L, tid, 0L));
    kv("sig0", sys3(234L, pid, tid, 0L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "tkill_tgkill_sigabrt_ignored",
        expected: Termination::Exited(0),
        body: r#"
struct k_sigaction_t {
    u64 handler;
    u64 flags;
    u64 restorer;
    u64 mask;
};

static const struct k_sigaction_t g_ign = { 1ULL, 0ULL, 0ULL, 0ULL };

static void probe_main(void) {
    i64 pid = sys0(39L);
    i64 tid = sys0(186L);
    kv("ign", sys4(13L, 6L, (i64)&g_ign, 0L, 8L));
    kv("tk", sys2(200L, tid, 6L));
    kv("tg", sys3(234L, pid, tid, 6L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "tgkill_sigabrt_pending_cleared",
        expected: Termination::Exited(0),
        body: r#"
struct k_sigaction_t {
    u64 handler;
    u64 flags;
    u64 restorer;
    u64 mask;
};

static const struct k_sigaction_t g_ign = { 1ULL, 0ULL, 0ULL, 0ULL };
static const u64 g_abrt_mask = 0x20ULL;

static void probe_main(void) {
    i64 pid = sys0(39L);
    i64 tid = sys0(186L);
    kv("blk", sys4(14L, 0L, (i64)&g_abrt_mask, 0L, 8L));
    kv("tg", sys3(234L, pid, tid, 6L));
    kv("ign", sys4(13L, 6L, (i64)&g_ign, 0L, 8L));
    kv("unblk", sys4(14L, 1L, (i64)&g_abrt_mask, 0L, 8L));
    kv("ok", 1);

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "tgkill_sigabrt_fatal",
        expected: Termination::Signaled(6),
        body: r#"
static void probe_main(void) {
    i64 pid = sys0(39L);
    i64 tid = sys0(186L);
    kv("about_to_abort", 1);
    flush_out();
    sys3(234L, pid, tid, 6L); // tgkill(pid, tid, SIGABRT) -> Signaled(6)
    sys_exit(99);
}
"#,
    },
    SyscallProbe {
        name: "futex_wake",
        expected: Termination::Exited(0),
        body: r#"
static u32 futex_word = 0;

static void probe_main(void) {
    kv("sh", sys6(202L, (i64)&futex_word, 1L, 1L, 0L, 0L, 0L));
    kv("pr", sys6(202L, (i64)&futex_word, 129L, 1L, 0L, 0L, 0L));
    kv("un", sys6(202L, (i64)&futex_word + 1L, 129L, 1L, 0L, 0L, 0L));
    kv("va", sys6(202L, (i64)0xffff800000000000ULL, 129L, 1L, 0L, 0L, 0L));
    kv("ms", sys6(202L, 0x1000L, 1L, 1L, 0L, 0L, 0L));
    kv("mp", sys6(202L, 0x1000L, 129L, 1L, 0L, 0L, 0L));

    flush_out();
    sys_exit(0);
}
"#,
    },
];

/// Discover a host x86-64 C compiler (`gcc`, falling back to `clang` + `lld`) able to emit
/// freestanding static `ET_EXEC` binaries.
fn discover_x86_cc() -> Result<(PathBuf, bool)> {
    if let Ok(p) = which::which("gcc") {
        return Ok((p, false));
    }
    if let Ok(home) = std::env::var("HOME") {
        let preferred = PathBuf::from(home)
            .join(".local")
            .join("opt")
            .join("llvm-22.1.8")
            .join("bin")
            .join("clang");
        if preferred.is_file() {
            return Ok((preferred, true));
        }
    }
    if let Ok(p) = which::which("clang") {
        return Ok((p, true));
    }
    bail!("unable to find `gcc` or `clang` to build x86-64 SyscallDiff probe binaries")
}

/// Compile a freestanding static x86-64 `ET_EXEC` probe binary from `c_src`.
fn compile_probe(cc: &Path, is_clang: bool, c_path: &Path, elf_path: &Path) -> Result<()> {
    let mut cmd = Command::new(cc);
    cmd.args([
        "-O2",
        "-mno-sse",
        "-ffreestanding",
        "-fno-builtin",
        "-nostdlib",
        "-static",
        "-no-pie",
        "-fno-stack-protector",
    ]);
    if is_clang {
        cmd.args(["-target", "x86_64-unknown-linux-gnu", "-fuse-ld=lld"]);
    }
    let out = cmd
        .arg("-o")
        .arg(elf_path)
        .arg(c_path)
        .output()
        .with_context(|| format!("invoke {} for {}", cc.display(), c_path.display()))?;
    if !out.status.success() {
        bail!(
            "compiling {} failed:\n{}",
            c_path.display(),
            String::from_utf8_lossy(&out.stderr)
        );
    }
    Ok(())
}

/// Parse the `status: ...` line emitted by `x86_diff_eval --run-elf`.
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

fn native_termination(status: std::process::ExitStatus) -> Termination {
    if let Some(code) = status.code() {
        return Termination::Exited(code);
    }
    #[cfg(unix)]
    if let Some(sig) = status.signal() {
        return Termination::Signaled(sig);
    }
    Termination::Other
}

/// Run the native Linux x86-64 `SyscallDiff` suite comparing `X86.Trusted.Syscalls`
/// (`x86_diff_eval --run-elf`) against direct native Linux x86-64 execution.
fn host_kernel_at_least(req_major: u32, req_minor: u32) -> bool {
    let Ok(raw) = fs::read_to_string("/proc/sys/kernel/osrelease") else {
        return true;
    };
    let mut parts = raw.trim().split('.');
    let Some(major) = parts.next().and_then(|s| s.parse::<u32>().ok()) else {
        return true;
    };
    let Some(minor) = parts.next().and_then(|s| {
        let digits: String = s.chars().take_while(|c| c.is_ascii_digit()).collect();
        digits.parse::<u32>().ok()
    }) else {
        return true;
    };
    (major, minor) >= (req_major, req_minor)
}

fn probe_supported_on_host(probe_name: &str) -> bool {
    if probe_name == "openat_creat_odir" {
        host_kernel_at_least(6, 4)
    } else {
        true
    }
}

pub fn run_x86_syscall_diff_suite(
    repo_root: &Path,
    x86_diff_eval_override: Option<&Path>,
    filter: Option<&str>,
) -> Result<X86SyscallDiffResult> {
    let bin = ensure_x86_diff_eval_bin(repo_root, x86_diff_eval_override)?;
    let (cc, is_clang) = discover_x86_cc()?;
    let tmp = tempfile::tempdir().context("create tempdir for x86 SyscallDiff")?;

    let mut res = X86SyscallDiffResult::default();
    for probe in SYSCALL_PROBES {
        if let Some(flt) = filter
            && !probe.name.contains(flt)
        {
            continue;
        }
        if !probe_supported_on_host(probe.name) {
            continue;
        }
        res.cases_run += 1;

        let c_path = tmp.path().join(format!("{}.c", probe.name));
        let elf_path = tmp.path().join(format!("{}.elf", probe.name));
        let native_cwd = tmp.path().join(format!("cwd_{}", probe.name));
        fs::create_dir_all(&native_cwd)?;
        fs::write(&c_path, format!("{PROBE_PRELUDE}\n{}", probe.body))?;
        compile_probe(&cc, is_clang, &c_path, &elf_path)?;

        // 1. Run natively on Linux x86-64 in an isolated working directory.
        let nat_out = Command::new(&elf_path)
            .current_dir(&native_cwd)
            .output()
            .with_context(|| format!("run native x86 SyscallDiff probe {}", probe.name))?;
        let nat_term = native_termination(nat_out.status);
        let nat_stdout = String::from_utf8_lossy(&nat_out.stdout).to_string();
        let nat_stderr = String::from_utf8_lossy(&nat_out.stderr).to_string();

        // 2. Run under Lean `x86_diff_eval --run-elf`.
        let lean_out = Command::new(&bin)
            .args(["--run-elf"])
            .arg(&elf_path)
            .args(["--max-steps", "50000"])
            .output()
            .with_context(|| format!("run Lean x86_diff_eval on probe {}", probe.name))?;
        let lean_raw = String::from_utf8_lossy(&lean_out.stdout).to_string();
        let lean_term = parse_lean_termination(&lean_raw);
        let (lean_stdout, lean_stderr) = parse_run_elf_output(&lean_raw);

        if nat_term == probe.expected
            && lean_term == probe.expected
            && nat_stdout == lean_stdout
            && nat_stderr == lean_stderr
        {
            res.passed += 1;
        } else {
            res.failures.push(format!(
                "syscall_diff[{}]: expected={} native={} lean={}\n  \
                 native_stdout={nat_stdout:?}\n  \
                 lean_stdout  ={lean_stdout:?}\n  \
                 native_stderr={nat_stderr:?}\n  \
                 lean_stderr  ={lean_stderr:?}\n  \
                 lean_raw:\n{lean_raw}",
                probe.name, probe.expected, nat_term, lean_term
            ));
        }
    }

    Ok(res)
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;

    #[test]
    fn test_x86_native_linux_syscall_diff() {
        let repo_root = crate::default_repo_root();
        let res = run_x86_syscall_diff_suite(&repo_root, None, None)
            .expect("x86 native Linux SyscallDiff execution");
        assert!(
            res.failures.is_empty(),
            "x86 SyscallDiff mismatches ({}/{} passed):\n{}",
            res.passed,
            res.cases_run,
            res.failures.join("\n")
        );
        let expected_run = SYSCALL_PROBES
            .iter()
            .filter(|p| probe_supported_on_host(p.name))
            .count();
        assert_eq!(res.cases_run, expected_run);
    }
}
