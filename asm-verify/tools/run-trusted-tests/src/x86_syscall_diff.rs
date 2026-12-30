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

__attribute__((unused)) static inline i64 sys0(i64 nr) {
    i64 ret;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr)
        : "rcx", "r11", "memory");
    return ret;
}

__attribute__((unused)) static inline i64 sys1(i64 nr, i64 a0) {
    i64 ret;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0)
        : "rcx", "r11", "memory");
    return ret;
}

__attribute__((unused)) static inline i64 sys2(i64 nr, i64 a0, i64 a1) {
    i64 ret;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0), "S"(a1)
        : "rcx", "r11", "memory");
    return ret;
}

__attribute__((unused)) static inline i64 sys3(i64 nr, i64 a0, i64 a1, i64 a2) {
    i64 ret;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0), "S"(a1), "d"(a2)
        : "rcx", "r11", "memory");
    return ret;
}

__attribute__((unused)) static inline i64 sys4(i64 nr, i64 a0, i64 a1, i64 a2, i64 a3) {
    i64 ret;
    register i64 r10 __asm__("r10") = a3;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0), "S"(a1), "d"(a2), "r"(r10)
        : "rcx", "r11", "memory");
    return ret;
}

__attribute__((unused)) static inline i64 sys5(i64 nr, i64 a0, i64 a1, i64 a2, i64 a3, i64 a4) {
    i64 ret;
    register i64 r10 __asm__("r10") = a3;
    register i64 r8 __asm__("r8") = a4;
    __asm__ volatile ("syscall"
        : "=a"(ret)
        : "a"(nr), "D"(a0), "S"(a1), "d"(a2), "r"(r10), "r"(r8)
        : "rcx", "r11", "memory");
    return ret;
}

__attribute__((unused)) static inline i64 sys6(i64 nr, i64 a0, i64 a1, i64 a2, i64 a3, i64 a4, i64 a5) {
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

static char out_buf[4096];
static u64 out_len = 0;

static inline void put_ch(char c) {
    if (out_len < sizeof(out_buf)) out_buf[out_len++] = c;
}

static inline void put_str(const char *s) {
    while (*s) put_ch(*s++);
}

static inline void put_i64(i64 v) {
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

static inline void kv(const char *key, i64 val) {
    put_str(key);
    put_ch('=');
    put_i64(val);
    put_ch('\n');
}

static inline void flush_out(void) {
    if (out_len > 0) sys3(1L, 1L, (i64)out_buf, (i64)out_len);
}

__attribute__((unused)) static inline u16 load_le16(const u8 *p) {
    return (u16)p[0] | ((u16)p[1] << 8);
}

__attribute__((unused)) static inline u32 load_le32(const u8 *p) {
    return (u32)p[0] | ((u32)p[1] << 8) | ((u32)p[2] << 16) | ((u32)p[3] << 24);
}

__attribute__((unused)) static inline u64 load_le64(const u8 *p) {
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
        name: "vm_mprotect_partial_rw_hole",
        expected: Termination::Exited(0),
        body: r#"
static void probe_main(void) {
    /* SYS_mmap = 9, SYS_mprotect = 10, SYS_munmap = 11 */
    /* 1. [PROT_NONE, PROT_NONE, HOLE, PROT_NONE] -> PROT_RW commits [0, 2*4096) and returns -ENOMEM. */
    i64 p_raw = sys6(9L, 0L, 4L * 4096L, 0L, 0x22L, -1L, 0L);
    kv("mmap4", (p_raw > 0 && (p_raw & 0xfffL) == 0) ? 1 : 0);
    kv("unm2", sys2(11L, p_raw + 2L * 4096L, 4096L));
    kv("mp_rw_part", sys3(10L, p_raw, 4L * 4096L, 3L));
    volatile u8 *buf = (volatile u8 *)(u64)p_raw;
    buf[0] = 0x41;
    buf[4096] = 0x42;
    kv("rw_ok", (buf[0] == 0x41 && buf[4096] == 0x42) ? 1 : 0);

    /* 2. [HOLE, RW] -> PROT_NONE / PROT_READ return -ENOMEM and leave page 1 writable. */
    i64 h_raw = sys6(9L, 0L, 2L * 4096L, 3L, 0x22L, -1L, 0L);
    kv("mmap_h", (h_raw > 0 && (h_raw & 0xfffL) == 0) ? 1 : 0);
    volatile u8 *hbuf = (volatile u8 *)(u64)h_raw;
    hbuf[4096] = 0x77;
    kv("unm_h0", sys2(11L, h_raw, 4096L));
    kv("mp_hole_none", sys3(10L, h_raw, 2L * 4096L, 0L));
    kv("after_hole_r", hbuf[4096] == 0x77 ? 1 : 0);
    kv("mp_hole_ro", sys3(10L, h_raw, 2L * 4096L, 1L));
    hbuf[4096] = 0x88;
    kv("after_hole_w", hbuf[4096] == 0x88 ? 1 : 0);

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "vm_mprotect_partial_ro",
        expected: Termination::Exited(0),
        body: r#"
static void probe_main(void) {
    /* [RW, HOLE] -> PROT_READ freezes page 0 to RO and returns -ENOMEM; repeat is idempotent. */
    i64 r_raw = sys6(9L, 0L, 2L * 4096L, 3L, 0x22L, -1L, 0L);
    kv("mmap_r", (r_raw > 0 && (r_raw & 0xfffL) == 0) ? 1 : 0);
    volatile u8 *rbuf = (volatile u8 *)(u64)r_raw;
    rbuf[0] = 0x55;
    kv("unm_r1", sys2(11L, r_raw + 4096L, 4096L));
    kv("mp_ro_part", sys3(10L, r_raw, 2L * 4096L, 1L));
    kv("ro_val", rbuf[0] == 0x55 ? 1 : 0);
    kv("mp_ro_idem", sys3(10L, r_raw, 2L * 4096L, 1L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "vm_mprotect_partial_rx",
        expected: Termination::Exited(0),
        body: r#"
static void probe_main(void) {
    /* [RW, HOLE] -> PROT_RX freezes page 0 to RX and returns -ENOMEM; repeat is idempotent. */
    i64 q_raw = sys6(9L, 0L, 2L * 4096L, 3L, 0x22L, -1L, 0L);
    kv("mmap2", (q_raw > 0 && (q_raw & 0xfffL) == 0) ? 1 : 0);
    volatile u8 *code = (volatile u8 *)(u64)q_raw;
    /* Emit `lea rax, [rdi + 1]; ret` (48 8d 47 01 c3) */
    code[0] = 0x48; code[1] = 0x8d; code[2] = 0x47; code[3] = 0x01; code[4] = 0xc3;
    kv("unm_q1", sys2(11L, q_raw + 4096L, 4096L));
    kv("mp_rx_part", sys3(10L, q_raw, 2L * 4096L, 5L));
    kv("mp_rx_idem", sys3(10L, q_raw, 2L * 4096L, 5L));
    typedef u64 (*inc_fn)(u64);
    inc_fn f = (inc_fn)(u64)q_raw;
    kv("call1", (i64)f(41ULL));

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
    SyscallProbe {
        name: "madvise_populate_perm",
        expected: Termination::Exited(0),
        body: r#"
static void probe_main(void) {
    /* __NR_mmap = 9, __NR_madvise = 28; MADV_POPULATE_READ = 22, MADV_POPULATE_WRITE = 23. */
    i64 p_none = sys6(9L, 0L, 4096L, 0L, 0x22L, -1L, 0L);
    kv("m_none", (p_none > 0 && (p_none & 0xfffL) == 0) ? 1 : 0);
    kv("pop_r_none", sys3(28L, p_none, 4096L, 22L));
    kv("pop_w_none", sys3(28L, p_none, 4096L, 23L));

    i64 p_rw = sys6(9L, 0L, 4096L, 3L, 0x22L, -1L, 0L);
    kv("m_rw", (p_rw > 0 && (p_rw & 0xfffL) == 0) ? 1 : 0);
    kv("pop_r_rw", sys3(28L, p_rw, 4096L, 22L));
    kv("pop_w_rw", sys3(28L, p_rw, 4096L, 23L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "fstat_stdio_layout",
        expected: Termination::Exited(0),
        body: r#"
static u64 stwords[20]; // 144-byte x86-64 `struct stat` + 16-byte canary

static void check_stdio(const char *tag, i64 fd) {
    stwords[18] = 0x5a5a5a5a5a5a5a5aULL;
    stwords[19] = 0xa5a5a5a5a5a5a5a5ULL;
    i64 rc = sys2(5L, fd, (i64)stwords);
    const u8 *st = (const u8 *)stwords;
    u64 nlink   = load_le64(st + 16);
    u32 mode    = load_le32(st + 24);
    u64 blksize = load_le64(st + 56);
    u32 ftype   = mode & 0170000U;
    i64 ok = (rc == 0 &&
              nlink == 1ULL &&
              ftype == 0010000U && // S_IFIFO (captured stdout/stderr pipe)
              blksize == 4096ULL &&
              stwords[18] == 0x5a5a5a5a5a5a5a5aULL &&
              stwords[19] == 0xa5a5a5a5a5a5a5a5ULL);
    kv(tag, ok ? 1 : 0);
}

static void probe_main(void) {
    check_stdio("fstat1", 1L);
    check_stdio("fstat2", 2L);
    kv("efault_null", sys2(5L, 1L, 0L));
    kv("efault_hi", sys2(5L, 1L, (i64)0x7ffffffff000ULL));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "newfstatat_null_empty_path",
        expected: Termination::Exited(0),
        body: r#"
static u64 stwords[20];

static void probe_main(void) {
    i64 fd = sys4(257L, -100L, (i64)"nf_null_probe.bin", 0x242L, 0644L);
    kv("open", fd >= 3 ? 1 : 0);
    kv("wr", sys3(1L, fd, (i64)"hello-fs5-ok!", 13L));

    stwords[18] = 0x5a5a5a5a5a5a5a5aULL;
    stwords[19] = 0xa5a5a5a5a5a5a5a5ULL;
    i64 rc = sys4(262L, fd, 0L, (i64)stwords, 0x1000L);
    const u8 *st = (const u8 *)stwords;
    u64 nlink   = load_le64(st + 16);
    u32 mode    = load_le32(st + 24);
    u64 size    = load_le64(st + 48);
    u64 blksize = load_le64(st + 56);
    kv("null_ok", (rc == 0 && (mode & 0170000U) == 0100000U && nlink == 1ULL &&
                   size == 13ULL && blksize > 0ULL &&
                   stwords[18] == 0x5a5a5a5a5a5a5a5aULL &&
                   stwords[19] == 0xa5a5a5a5a5a5a5a5ULL) ? 1 : 0);
    kv("null_noflag", sys4(262L, fd, 0L, (i64)stwords, 0L));
    kv("cls", sys1(3L, fd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "eventfd2_read_basic",
        expected: Termination::Exited(0),
        body: r#"
#define EFD_NONBLOCK  0x00800L
#define EFD_CLOEXEC   0x80000L

static void probe_main(void) {
    i64 efd = sys2(290L, 5L, EFD_NONBLOCK | EFD_CLOEXEC);
    kv("efd", efd >= 3 ? 1 : 0);

    u64 v = 0;
    kv("r1", sys3(0L, efd, (i64)&v, 8L));
    kv("v1", (i64)v);
    kv("r_eagain", sys3(0L, efd, (i64)&v, 8L));
    kv("r_short", sys3(0L, efd, (i64)&v, 4L));
    kv("c1", sys1(3L, efd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "eventfd2_write_and_errors",
        expected: Termination::Exited(0),
        body: r#"
#define EFD_NONBLOCK  0x00800L
#define EFD_CLOEXEC   0x80000L

static void probe_main(void) {
    i64 efd = sys2(290L, 0L, EFD_NONBLOCK | EFD_CLOEXEC);
    kv("efd", efd >= 3 ? 1 : 0);

    u64 v = 0;
    u64 add3 = 3ULL;
    u64 add5 = 5ULL;
    u64 max64 = 0xffffffffffffffffULL;
    kv("w3", sys3(1L, efd, (i64)&add3, 8L));
    kv("w5", sys3(1L, efd, (i64)&add5, 8L));
    kv("r2", sys3(0L, efd, (i64)&v, 8L));
    kv("v2", (i64)v);
    kv("w_max", sys3(1L, efd, (i64)&max64, 8L));
    kv("w_short", sys3(1L, efd, (i64)&add3, 4L));
    kv("c1", sys1(3L, efd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "eventfd2_iov_zero",
        expected: Termination::Exited(0),
        body: r#"
#define EFD_NONBLOCK  0x00800L
#define EFD_CLOEXEC   0x80000L

struct iovec_t {
    void *iov_base;
    u64 iov_len;
};

static void probe_main(void) {
    i64 efd = sys2(290L, 0L, EFD_NONBLOCK | EFD_CLOEXEC);
    kv("efd", efd >= 3 ? 1 : 0);

    struct iovec_t ziov = { (void *)0, 0ULL };
    kv("rv0", sys3(19L, efd, 0L, 0L));
    kv("wv0", sys3(20L, efd, 0L, 0L));
    kv("rv_z1", sys3(19L, efd, (i64)&ziov, 1L));
    kv("wv_z1", sys3(20L, efd, (i64)&ziov, 1L));
    kv("c1", sys1(3L, efd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "eventfd2_semaphore_and_bad_flags",
        expected: Termination::Exited(0),
        body: r#"
#define EFD_SEMAPHORE 0x00001L
#define EFD_NONBLOCK  0x00800L
#define EFD_CLOEXEC   0x80000L

static void probe_main(void) {
    kv("bad_fl", sys2(290L, 0L, 0x12345L));

    i64 sfd = sys2(290L, 2L, EFD_SEMAPHORE | EFD_NONBLOCK | EFD_CLOEXEC);
    kv("sfd", sfd >= 3 ? 1 : 0);
    u64 v = 0;
    kv("sr1", sys3(0L, sfd, (i64)&v, 8L));
    kv("sv1", (i64)v);
    kv("sr2", sys3(0L, sfd, (i64)&v, 8L));
    kv("sv2", (i64)v);
    kv("sr3", sys3(0L, sfd, (i64)&v, 8L));
    kv("c2", sys1(3L, sfd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "epoll_ctl_add_pwait",
        expected: Termination::Exited(0),
        body: r#"
#define EPOLL_CLOEXEC 0x80000L
#define EPOLL_CTL_ADD 1L
#define EPOLLIN       0x00000001U

struct epoll_event_x86 {
    u32 events;
    u64 data;
} __attribute__((packed));

_Static_assert(sizeof(struct epoll_event_x86) == 12, "x86-64 epoll_event must be 12 bytes");

static struct epoll_event_x86 out_ev[4];

static void probe_main(void) {
    i64 epfd = sys1(291L, EPOLL_CLOEXEC);
    kv("epfd", epfd >= 3 ? 1 : 0);
    i64 efd = sys2(290L, 1L, 0x80800L);
    kv("efd", efd >= 3 ? 1 : 0);

    struct epoll_event_x86 ev;
    ev.events = EPOLLIN;
    ev.data = 0x1122334455667788ULL;
    kv("add", sys4(233L, epfd, EPOLL_CTL_ADD, efd, (i64)&ev));

    kv("pw1", sys6(281L, epfd, (i64)out_ev, 4L, 0L, 0L, 8L));
    kv("pw1_ev", (i64)out_ev[0].events);
    kv("pw1_dat", out_ev[0].data == 0x1122334455667788ULL ? 1 : 0);
    kv("c1", sys1(3L, efd));
    kv("c2", sys1(3L, epfd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "epoll_ctl_mod_del_pwait",
        expected: Termination::Exited(0),
        body: r#"
#define EPOLL_CLOEXEC 0x80000L
#define EPOLL_CTL_ADD 1L
#define EPOLL_CTL_DEL 2L
#define EPOLL_CTL_MOD 3L
#define EPOLLIN       0x00000001U
#define EPOLLOUT      0x00000004U

struct epoll_event_x86 {
    u32 events;
    u64 data;
} __attribute__((packed));

static struct epoll_event_x86 out_ev[4];

static void probe_main(void) {
    i64 epfd = sys1(291L, EPOLL_CLOEXEC);
    i64 efd = sys2(290L, 1L, 0x80800L);

    struct epoll_event_x86 ev;
    ev.events = EPOLLIN;
    ev.data = 0x1122334455667788ULL;
    kv("add", sys4(233L, epfd, EPOLL_CTL_ADD, efd, (i64)&ev));

    ev.events = EPOLLIN | EPOLLOUT;
    ev.data = 0xdeadbeefcafebabeULL;
    kv("mod", sys4(233L, epfd, EPOLL_CTL_MOD, efd, (i64)&ev));
    kv("pw2", sys6(281L, epfd, (i64)out_ev, 4L, 0L, 0L, 8L));
    kv("pw2_ev", (i64)out_ev[0].events);
    kv("pw2_dat", out_ev[0].data == 0xdeadbeefcafebabeULL ? 1 : 0);

    kv("del1", sys4(233L, epfd, EPOLL_CTL_DEL, efd, 0L));
    kv("del2", sys4(233L, epfd, EPOLL_CTL_DEL, efd, 0L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "epoll_ctl_add_errors",
        expected: Termination::Exited(0),
        body: r#"
#define EPOLL_CLOEXEC 0x80000L
#define EPOLL_CTL_ADD 1L
#define EPOLLIN       0x00000001U

struct epoll_event_x86 {
    u32 events;
    u64 data;
} __attribute__((packed));

static void probe_main(void) {
    kv("bad_fl", sys1(291L, 0x1234L));
    i64 epfd = sys1(291L, EPOLL_CLOEXEC);
    i64 efd = sys2(290L, 1L, 0x80800L);

    struct epoll_event_x86 ev;
    ev.events = EPOLLIN;
    ev.data = 0x1122334455667788ULL;
    kv("add", sys4(233L, epfd, EPOLL_CTL_ADD, efd, (i64)&ev));
    kv("dup", sys4(233L, epfd, EPOLL_CTL_ADD, efd, (i64)&ev));
    kv("self", sys4(233L, epfd, EPOLL_CTL_ADD, epfd, (i64)&ev));
    kv("c1", sys1(3L, efd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "epoll_rw_and_pwait_errors",
        expected: Termination::Exited(0),
        body: r#"
#define EPOLL_CLOEXEC 0x80000L

struct epoll_event_x86 {
    u32 events;
    u64 data;
} __attribute__((packed));

static struct epoll_event_x86 out_ev[4];
static u64 dummy_buf = 0;
static u64 sig_mask = 0;

static void probe_main(void) {
    i64 epfd = sys1(291L, EPOLL_CLOEXEC);
    kv("epfd", epfd >= 3 ? 1 : 0);

    kv("pwrite_ep", sys4(18L, epfd, (i64)&dummy_buf, 8L, 0L));
    kv("write_ep", sys3(1L, epfd, (i64)&dummy_buf, 8L));
    kv("read_ep", sys3(0L, epfd, (i64)&dummy_buf, 8L));
    kv("pw_max0", sys6(281L, epfd, (i64)out_ev, 0L, 0L, 0L, 8L));
    kv("pw_sigsz", sys6(281L, epfd, (i64)out_ev, 4L, 0L, (i64)&sig_mask, 4L));
    kv("c2", sys1(3L, epfd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "prctl_set_vma_anon_name",
        expected: Termination::Exited(0),
        body: r#"
#define PR_SET_VMA           0x53564d41L
#define PR_SET_VMA_ANON_NAME 0L

static void probe_main(void) {
    i64 p = sys6(9L, 0L, 4096L, 3L, 0x22L, -1L, 0L);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);

    // CONFIG_ANON_VMA_NAME may be enabled (0) or disabled (-EINVAL = -22).
    i64 rc_ok = sys5(157L, PR_SET_VMA, PR_SET_VMA_ANON_NAME, p, 4096L, (i64)"audit_test");
    kv("set_ok", (rc_ok == 0 || rc_ok == -22) ? 1 : 0);
    i64 rc_clr = sys5(157L, PR_SET_VMA, PR_SET_VMA_ANON_NAME, p, 4096L, 0L);
    kv("clr_ok", (rc_clr == 0 || rc_clr == -22) ? 1 : 0);
    kv("yield", sys0(24L));
    kv("unmap", sys2(11L, p, 4096L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "prctl_set_vma_anon_name_errors",
        expected: Termination::Exited(0),
        body: r#"
#define PR_SET_VMA           0x53564d41L
#define PR_SET_VMA_ANON_NAME 0L

static void probe_main(void) {
    i64 p = sys6(9L, 0L, 4096L, 3L, 0x22L, -1L, 0L);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);

    kv("bad_nl", sys5(157L, PR_SET_VMA, PR_SET_VMA_ANON_NAME, p, 4096L, (i64)"bad\nname"));
    kv("bad_br", sys5(157L, PR_SET_VMA, PR_SET_VMA_ANON_NAME, p, 4096L, (i64)"bad[name]"));
    kv("bad_sub", sys5(157L, PR_SET_VMA, 1L, p, 4096L, (i64)"audit_test"));
    kv("unalign", sys5(157L, PR_SET_VMA, PR_SET_VMA_ANON_NAME, p + 1L, 4096L, (i64)"audit_test"));
    kv("unmap", sys2(11L, p, 4096L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "mmap_fixed_noreplace",
        expected: Termination::Exited(0),
        body: r#"
#define MAP_PRIV_ANON       0x000022L
#define MAP_FIXED_NOREPLACE 0x100000L

static void probe_main(void) {
    i64 p = sys6(9L, 0L, 8192L, 3L, MAP_PRIV_ANON, -1L, 0L);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);
    // Free second page so p + 4096 is guaranteed unmapped on both Linux and Lean.
    kv("unmap2", sys2(11L, p + 4096L, 4096L));
    kv("norep_exist", sys6(9L, p, 4096L, 3L, MAP_PRIV_ANON | MAP_FIXED_NOREPLACE, -1L, 0L));
    i64 p2 = sys6(9L, p + 4096L, 4096L, 3L, MAP_PRIV_ANON | MAP_FIXED_NOREPLACE, -1L, 0L);
    kv("norep_ok", p2 == p + 4096L ? 1 : 0);
    kv("unm1", sys2(11L, p, 8192L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "mmap_prot_read",
        expected: Termination::Exited(0),
        body: r#"
#define MAP_PRIV_ANON 0x000022L

static void probe_main(void) {
    i64 p = sys6(9L, 0L, 4096L, 3L, MAP_PRIV_ANON, -1L, 0L);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);

    i64 pro = sys6(9L, 0L, 4096L, 1L, MAP_PRIV_ANON, -1L, 0L);
    kv("mmap_ro", (pro > 0 && (pro & 0xfffL) == 0) ? 1 : 0);
    volatile const u8 *ro = (volatile const u8 *)(u64)pro;
    kv("ro_zero", ro[0] == 0 ? 1 : 0);

    volatile u8 *buf = (volatile u8 *)(u64)p;
    buf[0] = 0x33;
    /* One-way freeze RW -> RO; frozen Perm.ro pages are intentionally not munmap'd here. */
    kv("mp_ro", sys3(10L, p, 4096L, 1L));
    kv("ro_val", buf[0] == 0x33 ? 1 : 0);

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "madvise_dontneed_and_free",
        expected: Termination::Exited(0),
        body: r#"
#define MAP_PRIV_ANON 0x000022L

static void probe_main(void) {
    i64 p = sys6(9L, 0L, 4096L, 3L, MAP_PRIV_ANON, -1L, 0L);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);

    volatile u8 *buf = (volatile u8 *)(u64)p;
    buf[0] = 0x5a;
    kv("madv_dn", sys3(28L, p, 4096L, 4L));
    kv("dn_zero", buf[0] == 0 ? 1 : 0);

    buf[0] = 0x7b;
    kv("madv_dnl", sys3(28L, p, 4096L, 24L));
    kv("dnl_zero", buf[0] == 0 ? 1 : 0);

    kv("madv_free", sys3(28L, p, 4096L, 8L));
    kv("unm", sys2(11L, p, 4096L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "madvise_ksm_and_invalid",
        expected: Termination::Exited(0),
        body: r#"
#define MAP_PRIV_ANON 0x000022L

static void probe_main(void) {
    i64 p = sys6(9L, 0L, 4096L, 3L, MAP_PRIV_ANON, -1L, 0L);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);

    volatile u8 *buf = (volatile u8 *)(u64)p;
    buf[0] = 0x33;
    kv("madv_norm", sys3(28L, p, 4096L, 0L));
    kv("madv_wipe", sys3(28L, p, 4096L, 18L));
    i64 rc_mrg = sys3(28L, p, 4096L, 12L);
    kv("madv_mrg", (rc_mrg == 0 || rc_mrg == -22 || rc_mrg == -11) ? 1 : 0);
    kv("madv_bad", sys3(28L, p, 4096L, 999L));
    kv("val_ok", buf[0] == 0x33 ? 1 : 0);
    kv("unm", sys2(11L, p, 4096L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "fs_mkdirat_openat2_errors",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDONLY 0x00000L
#define X86_O_RDWR   0x00002L
#define X86_O_CREAT  0x00040L
#define X86_O_TRUNC  0x00200L

struct open_how_t {
    u64 flags;
    u64 mode;
    u64 resolve;
};

static void probe_main(void) {
    kv("mkdir", sys3(258L, -100L, (i64)"extdir", 0755L));
    kv("mkdir_dup", sys3(258L, -100L, (i64)"extdir", 0755L));

    struct open_how_t how_ok = { (u64)(X86_O_CREAT | X86_O_RDWR | X86_O_TRUNC), 0644ULL, 0ULL };
    struct open_how_t how_bad = { (u64)X86_O_RDONLY, 0644ULL, 0ULL };
    kv("oa2_sm", sys4(437L, -100L, (i64)"extdir/f1.bin", (i64)&how_ok, 16L));
    kv("oa2_big", sys4(437L, -100L, (i64)"extdir/f1.bin", (i64)&how_ok, 8192L));
    kv("oa2_mode", sys4(437L, -100L, (i64)"extdir/f1.bin", (i64)&how_bad, 24L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "fs_openat2_pread_pwrite",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDWR  0x00002L
#define X86_O_CREAT 0x00040L
#define X86_O_TRUNC 0x00200L

struct open_how_t {
    u64 flags;
    u64 mode;
    u64 resolve;
};

static u8 rbuf[32];

static void probe_main(void) {
    kv("mkdir", sys3(258L, -100L, (i64)"extdir", 0755L));
    struct open_how_t how_ok = { (u64)(X86_O_CREAT | X86_O_RDWR | X86_O_TRUNC), 0644ULL, 0ULL };
    i64 fd = sys4(437L, -100L, (i64)"extdir/f1.bin", (i64)&how_ok, 24L);
    kv("oa2_ok", fd >= 3 ? 1 : 0);

    kv("pw", sys4(18L, fd, (i64)"ABCDEFGH", 8L, 4L));
    i64 pr = sys4(17L, fd, (i64)rbuf, 12L, 0L);
    kv("pr", pr);
    int pr_ok = (pr == 12 && rbuf[0] == 0 && rbuf[3] == 0 && rbuf[4] == 'A' && rbuf[11] == 'H');
    kv("pr_ok", pr_ok);
    kv("cls", sys1(3L, fd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "fs_fallocate_ftruncate_fsync",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDWR  0x00002L
#define X86_O_CREAT 0x00040L
#define X86_O_TRUNC 0x00200L

static void probe_main(void) {
    i64 fd = sys4(257L, -100L, (i64)"f1.bin", X86_O_CREAT | X86_O_RDWR | X86_O_TRUNC, 0644L);
    kv("open", fd >= 3 ? 1 : 0);
    kv("fal_neg", sys4(285L, fd, 0L, -1L, 16L));
    kv("fal_len0", sys4(285L, fd, 0L, 0L, 0L));
    kv("fal_ok", sys4(285L, fd, 0L, 0L, 64L));
    kv("ftrunc", sys2(77L, fd, 20L));
    kv("fsync", sys1(74L, fd));
    kv("cls", sys1(3L, fd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "fs_fchmod_statx",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDWR  0x00002L
#define X86_O_CREAT 0x00040L
#define X86_O_TRUNC 0x00200L

static u8 stx_buf[256];

static void probe_main(void) {
    i64 fd = sys4(257L, -100L, (i64)"f1.bin", X86_O_CREAT | X86_O_RDWR | X86_O_TRUNC, 0644L);
    kv("open", fd >= 3 ? 1 : 0);
    kv("ftrunc", sys2(77L, fd, 20L));
    kv("fchmod", sys2(91L, fd, 0600L));
    kv("fchmodat", sys3(268L, -100L, (i64)"f1.bin", 0640L));
    kv("cls1", sys1(3L, fd));

    kv("stx_res", sys5(332L, -100L, (i64)"f1.bin", 0L, (i64)0x80000000UL, (i64)stx_buf));
    kv("stx_ok", sys5(332L, -100L, (i64)"f1.bin", 0L, 0x7ffL, (i64)stx_buf));
    u16 stx_mode = load_le16(stx_buf + 28);
    u64 stx_size = load_le64(stx_buf + 40);
    kv("stx_chk", ((stx_mode & 0170000U) == 0100000U && (stx_mode & 07777U) == 0640U &&
                   stx_size == 20ULL) ? 1 : 0);

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "fs_symlinkat_readlinkat",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDWR  0x00002L
#define X86_O_CREAT 0x00040L

static char lbuf[32];

static void probe_main(void) {
    i64 fd1 = sys4(257L, -100L, (i64)"f1.bin", X86_O_CREAT | X86_O_RDWR, 0644L);
    kv("cls1", sys1(3L, fd1));

    kv("sym", sys3(266L, (i64)"f1.bin", -100L, (i64)"lnk"));
    i64 rl = sys4(267L, -100L, (i64)"lnk", (i64)lbuf, 32L);
    kv("rl", rl);
    kv("rl_eq", (rl == 6 && lbuf[0] == 'f' && lbuf[1] == '1' && lbuf[5] == 'n') ? 1 : 0);
    kv("ul_lnk", sys3(263L, -100L, (i64)"lnk", 0L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "fs_renameat_renameat2",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDWR       0x00002L
#define X86_O_CREAT      0x00040L
#define RENAME_NOREPLACE 1L
#define RENAME_EXCHANGE  2L

static void probe_main(void) {
    i64 fd1 = sys4(257L, -100L, (i64)"f1.bin", X86_O_CREAT | X86_O_RDWR, 0644L);
    kv("cls1", sys1(3L, fd1));
    kv("ren1", sys4(264L, -100L, (i64)"f1.bin", -100L, (i64)"f2.bin"));
    i64 fd3 = sys4(257L, -100L, (i64)"f3.bin", X86_O_CREAT | X86_O_RDWR, 0644L);
    kv("cls3", sys1(3L, fd3));
    kv("ren2_ex", sys5(316L, -100L, (i64)"f2.bin", -100L, (i64)"f3.bin", RENAME_NOREPLACE));
    kv("ren2_bad", sys5(316L, -100L, (i64)"f2.bin", -100L, (i64)"f3.bin",
                        RENAME_NOREPLACE | RENAME_EXCHANGE));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "fs_getdents64",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDONLY    0x00000L
#define X86_O_RDWR      0x00002L
#define X86_O_CREAT     0x00040L
#define X86_O_DIRECTORY 0x10000L

static u8 dbuf[1024];

static int str_eq(const char *a, const char *b) {
    while (*a && *b) {
        if (*a != *b) return 0;
        a++; b++;
    }
    return *a == *b;
}

static void probe_main(void) {
    kv("mkdir", sys3(258L, -100L, (i64)"extdir", 0755L));
    i64 fd1 = sys4(257L, -100L, (i64)"extdir/f2.bin", X86_O_CREAT | X86_O_RDWR, 0644L);
    kv("cls1", sys1(3L, fd1));
    kv("sym", sys3(266L, (i64)"f2.bin", -100L, (i64)"extdir/lnk"));

    i64 dfd = sys4(257L, -100L, (i64)"extdir", X86_O_RDONLY | X86_O_DIRECTORY, 0L);
    int seen_mask = 0;
    int total_ents = 0;
    for (;;) {
        i64 n = sys3(217L, dfd, (i64)dbuf, (i64)sizeof(dbuf));
        if (n <= 0) break;
        i64 off = 0;
        while (off < n) {
            u16 reclen = load_le16(dbuf + off + 16);
            u8 dtype = dbuf[off + 18];
            const char *name = (const char *)(dbuf + off + 19);
            if (str_eq(name, ".") && dtype == 4) seen_mask |= 1;
            else if (str_eq(name, "..") && dtype == 4) seen_mask |= 2;
            else if (str_eq(name, "f2.bin") && dtype == 8) seen_mask |= 4;
            else if (str_eq(name, "lnk") && dtype == 10) seen_mask |= 8;
            total_ents++;
            off += reclen;
        }
    }
    kv("dents", (seen_mask == 15 && total_ents == 4) ? 1 : 0);

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "fs_fchdir",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDONLY    0x00000L
#define X86_O_DIRECTORY 0x10000L

static u8 stx_buf[256];

static void probe_main(void) {
    kv("mkdir", sys3(258L, -100L, (i64)"extdir", 0755L));
    kv("mksub", sys3(258L, -100L, (i64)"extdir/sub", 0755L));

    i64 orig_dfd = sys4(257L, -100L, (i64)".", X86_O_RDONLY | X86_O_DIRECTORY, 0L);
    i64 dfd = sys4(257L, -100L, (i64)"extdir", X86_O_RDONLY | X86_O_DIRECTORY, 0L);

    kv("fch1", sys1(81L, dfd));
    kv("stx_sub", sys5(332L, -100L, (i64)"sub", 0L, 0x7ffL, (i64)stx_buf));
    kv("fch2", sys1(81L, orig_dfd));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "fs_utimensat_and_umask",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDWR  0x00002L
#define X86_O_CREAT 0x00040L
#define UTIME_OMIT  0x3ffffffeL

struct timespec_t {
    i64 tv_sec;
    i64 tv_nsec;
};

static void probe_main(void) {
    i64 fd = sys4(257L, -100L, (i64)"f1.bin", X86_O_CREAT | X86_O_RDWR, 0644L);
    kv("cls", sys1(3L, fd));

    struct timespec_t ts_omit[2] = { { 0, UTIME_OMIT }, { 0, UTIME_OMIT } };
    struct timespec_t ts_bad[2] = { { 0, 1000000000L }, { 0, 0 } };
    kv("ut_omit", sys4(280L, -100L, (i64)"no_such_utime", (i64)ts_omit, 0L));
    kv("ut_bad", sys4(280L, -100L, (i64)"f1.bin", (i64)ts_bad, 0L));

    i64 u0 = sys1(95L, 0077L);
    kv("um0", (u0 >= 0 && (u0 & ~0777L) == 0) ? 1 : 0);
    kv("um1", sys1(95L, 0022L));
    kv("um2", sys1(95L, 0022L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "fs_unlinkat_rmdir",
        expected: Termination::Exited(0),
        body: r#"
#define X86_O_RDWR   0x00002L
#define X86_O_CREAT  0x00040L
#define AT_REMOVEDIR 0x00200L

static void probe_main(void) {
    kv("mkdir", sys3(258L, -100L, (i64)"extdir", 0755L));
    i64 fd = sys4(257L, -100L, (i64)"extdir/f2.bin", X86_O_CREAT | X86_O_RDWR, 0644L);
    kv("cls", sys1(3L, fd));

    kv("rmdir_ne", sys3(263L, -100L, (i64)"extdir", AT_REMOVEDIR));
    kv("ul1", sys3(263L, -100L, (i64)"extdir/f2.bin", 0L));
    kv("rmdir_ok", sys3(263L, -100L, (i64)"extdir", AT_REMOVEDIR));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "net_socket_shutdown_recvfrom",
        expected: Termination::Exited(0),
        body: r#"
#define AF_INET     2L
#define SOCK_STREAM 1L
#define SHUT_RD     0L

static u8 rbuf[16];

static void probe_main(void) {
    i64 s = sys3(41L, AF_INET, SOCK_STREAM, 0L);
    kv("sock", s >= 3 ? 1 : 0);
    kv("recv_pre", sys6(45L, s, (i64)rbuf, 16L, 0L, 0L, 0L));
    kv("shut_rd", sys2(48L, s, SHUT_RD));
    kv("recv_post", sys6(45L, s, (i64)rbuf, 16L, 0L, 0L, 0L));
    kv("shut_bad", sys2(48L, s, 99L));
    kv("cls", sys1(3L, s));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "net_socket_create_errors",
        expected: Termination::Exited(0),
        body: r#"
#define AF_INET     2L
#define SOCK_STREAM 1L

static void probe_main(void) {
    kv("bad_type", sys3(41L, AF_INET, 0x1000000L | SOCK_STREAM, 0L));
    kv("bad_af", sys3(41L, 99L, SOCK_STREAM, 0L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "net_socket_sockopts",
        expected: Termination::Exited(0),
        body: r#"
#define AF_INET     2L
#define SOCK_STREAM 1L
#define SOL_SOCKET  1L
#define SO_ERROR    4L
#define SO_SNDBUF   7L
#define SO_LINGER   13L

static void probe_main(void) {
    i64 s = sys3(41L, AF_INET, SOCK_STREAM, 0L);
    kv("sock", s >= 3 ? 1 : 0);

    i32 sndbuf = 65536;
    kv("ss_ok", sys5(54L, s, SOL_SOCKET, SO_SNDBUF, (i64)&sndbuf, 4L));
    kv("ss_neg", sys5(54L, s, SOL_SOCKET, SO_SNDBUF, (i64)&sndbuf, -1L));
    i32 linger_pair[2] = { 0, 0 };
    kv("ss_lng", sys5(54L, s, SOL_SOCKET, SO_LINGER, (i64)linger_pair, 8L));
    kv("ss_lng_sm", sys5(54L, s, SOL_SOCKET, SO_LINGER, (i64)linger_pair, 4L));

    i32 err = -1;
    i32 elen = 4;
    kv("gs_ok", sys5(55L, s, SOL_SOCKET, SO_ERROR, (i64)&err, (i64)&elen));
    kv("gs_val", (err == 0 && elen == 4) ? 1 : 0);
    kv("cls", sys1(3L, s));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "clock_gettime_valid_and_efault",
        expected: Termination::Exited(0),
        body: r#"
struct timespec_t {
    i64 tv_sec;
    i64 tv_nsec;
};

static void probe_main(void) {
    struct timespec_t ts = { -1, -1 };
    kv("clk0", sys2(228L, 0L, (i64)&ts));
    kv("clk0_ok", (ts.tv_sec >= 0 && ts.tv_nsec >= 0 && ts.tv_nsec < 1000000000L) ? 1 : 0);

    ts.tv_sec = -1;
    ts.tv_nsec = -1;
    kv("clk1", sys2(228L, 1L, (i64)&ts));
    kv("clk1_ok", (ts.tv_sec >= 0 && ts.tv_nsec >= 0 && ts.tv_nsec < 1000000000L) ? 1 : 0);

    ts.tv_sec = -1;
    ts.tv_nsec = -1;
    kv("clk7", sys2(228L, 7L, (i64)&ts));
    kv("clk7_ok", (ts.tv_sec >= 0 && ts.tv_nsec >= 0 && ts.tv_nsec < 1000000000L) ? 1 : 0);

    kv("clk_efault", sys2(228L, 1L, 0L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "getrandom_basic_and_errors",
        expected: Termination::Exited(0),
        body: r#"
static u8 rnd_buf[16];

static void probe_main(void) {
    kv("gr16", sys3(318L, (i64)rnd_buf, 16L, 0L));
    kv("gr0", sys3(318L, (i64)rnd_buf, 0L, 0L));
    kv("gr_bad", sys3(318L, (i64)rnd_buf, 16L, 0xffL));
    kv("gr_both", sys3(318L, (i64)rnd_buf, 16L, 6L));

    flush_out();
    sys_exit(0);
}
"#,
    },
    SyscallProbe {
        name: "sched_affinity_and_ids",
        expected: Termination::Exited(0),
        body: r#"
static u64 cpu_mask[32]; // 256 bytes = up to 2048 CPUs

static void probe_main(void) {
    i64 aff = sys3(204L, 0L, (i64)sizeof(cpu_mask), (i64)cpu_mask);
    int any_bit = 0;
    if (aff > 0 && aff <= (i64)sizeof(cpu_mask)) {
        for (i64 i = 0; i < aff / 8; i++) {
            if (cpu_mask[i] != 0ULL) any_bit = 1;
        }
    }
    kv("aff_ok", (aff > 0 && aff <= (i64)sizeof(cpu_mask) && (aff % 8) == 0 && any_bit) ? 1 : 0);
    kv("aff_badlen", sys3(204L, 0L, 7L, (i64)cpu_mask));
    kv("aff_esrch", sys3(204L, -1L, (i64)sizeof(cpu_mask), (i64)cpu_mask));

    i64 pid = sys0(39L);
    i64 tid = sys0(186L);
    i64 tid2 = sys1(218L, 0L);
    kv("ids", (pid > 0 && tid > 0 && pid == tid && tid2 == tid) ? 1 : 0);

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
        "-Wall",
        "-Werror",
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
            if let Some(inner) = rest
                .strip_prefix("exited(")
                .and_then(|s| s.strip_suffix(')'))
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
    match probe_name {
        "openat_creat_odir" => host_kernel_at_least(6, 4),
        // `MADV_POPULATE_READ` / `MADV_POPULATE_WRITE` landed in Linux 5.14 (absent on gVisor 4.4.0).
        "madvise_populate_perm" => host_kernel_at_least(5, 14),
        // `vfs_fstatat` `filename_maybe_null` (`newfstatat(fd, NULL, ..., AT_EMPTY_PATH)`) landed in Linux 6.11.
        "newfstatat_null_empty_path" => host_kernel_at_least(6, 11),
        // `PR_SET_VMA_ANON_NAME` landed in Linux 5.17.
        "prctl_set_vma_anon_name" | "prctl_set_vma_anon_name_errors" => host_kernel_at_least(5, 17),
        // `MAP_FIXED_NOREPLACE` landed in Linux 4.17.
        "mmap_fixed_noreplace" => host_kernel_at_least(4, 17),
        // `MADV_DONTNEED_LOCKED` landed in Linux 5.18.
        "madvise_dontneed_and_free" => host_kernel_at_least(5, 18),
        // `openat2` landed in Linux 5.6.
        "fs_mkdirat_openat2_errors" | "fs_openat2_pread_pwrite" => host_kernel_at_least(5, 6),
        // `statx` landed in Linux 4.11.
        "fs_fchmod_statx" | "fs_fchdir" => host_kernel_at_least(4, 11),
        _ => true,
    }
}

fn expected_native_stdout(probe_name: &str) -> Option<&'static str> {
    match probe_name {
        "fstat_stdio_layout" => Some("fstat1=1\nfstat2=1\nefault_null=-14\nefault_hi=-14\n"),
        "newfstatat_null_empty_path" => Some("open=1\nwr=13\nnull_ok=1\nnull_noflag=-14\ncls=0\n"),
        "eventfd2_read_basic" => Some("efd=1\nr1=8\nv1=5\nr_eagain=-11\nr_short=-22\nc1=0\n"),
        "eventfd2_write_and_errors" => {
            Some("efd=1\nw3=8\nw5=8\nr2=8\nv2=8\nw_max=-22\nw_short=-22\nc1=0\n")
        }
        "eventfd2_iov_zero" => Some("efd=1\nrv0=0\nwv0=0\nrv_z1=0\nwv_z1=0\nc1=0\n"),
        "eventfd2_semaphore_and_bad_flags" => {
            Some("bad_fl=-22\nsfd=1\nsr1=8\nsv1=1\nsr2=8\nsv2=1\nsr3=-11\nc2=0\n")
        }
        "epoll_ctl_add_pwait" => {
            Some("epfd=1\nefd=1\nadd=0\npw1=1\npw1_ev=1\npw1_dat=1\nc1=0\nc2=0\n")
        }
        "epoll_ctl_mod_del_pwait" => {
            Some("add=0\nmod=0\npw2=1\npw2_ev=5\npw2_dat=1\ndel1=0\ndel2=-2\n")
        }
        "epoll_ctl_add_errors" => Some("bad_fl=-22\nadd=0\ndup=-17\nself=-22\nc1=0\n"),
        "epoll_rw_and_pwait_errors" => {
            Some("epfd=1\npwrite_ep=-29\nwrite_ep=-22\nread_ep=-22\npw_max0=-22\npw_sigsz=-22\nc2=0\n")
        }
        "prctl_set_vma_anon_name" => Some("mmap=1\nset_ok=1\nclr_ok=1\nyield=0\nunmap=0\n"),
        "prctl_set_vma_anon_name_errors" => {
            Some("mmap=1\nbad_nl=-22\nbad_br=-22\nbad_sub=-22\nunalign=-22\nunmap=0\n")
        }
        "mmap_fixed_noreplace" => {
            Some("mmap=1\nunmap2=0\nnorep_exist=-17\nnorep_ok=1\nunm1=0\n")
        }
        "mmap_prot_read" => Some("mmap=1\nmmap_ro=1\nro_zero=1\nmp_ro=0\nro_val=1\n"),
        "vm_mprotect_partial_rw_hole" => Some(concat!(
            "mmap4=1\nunm2=0\nmp_rw_part=-12\nrw_ok=1\n",
            "mmap_h=1\nunm_h0=0\nmp_hole_none=-12\nafter_hole_r=1\nmp_hole_ro=-12\nafter_hole_w=1\n"
        )),
        "vm_mprotect_partial_ro" => {
            Some("mmap_r=1\nunm_r1=0\nmp_ro_part=-12\nro_val=1\nmp_ro_idem=-12\n")
        }
        "vm_mprotect_partial_rx" => {
            Some("mmap2=1\nunm_q1=0\nmp_rx_part=-12\nmp_rx_idem=-12\ncall1=42\n")
        }
        "madvise_dontneed_and_free" => {
            Some("mmap=1\nmadv_dn=0\ndn_zero=1\nmadv_dnl=0\ndnl_zero=1\nmadv_free=0\nunm=0\n")
        }
        "madvise_ksm_and_invalid" => Some(
            "mmap=1\nmadv_norm=0\nmadv_wipe=0\nmadv_mrg=1\nmadv_bad=-22\nval_ok=1\nunm=0\n",
        ),
        "fs_mkdirat_openat2_errors" => {
            Some("mkdir=0\nmkdir_dup=-17\noa2_sm=-22\noa2_big=-7\noa2_mode=-22\n")
        }
        "fs_openat2_pread_pwrite" => Some("mkdir=0\noa2_ok=1\npw=8\npr=12\npr_ok=1\ncls=0\n"),
        "fs_fallocate_ftruncate_fsync" => {
            Some("open=1\nfal_neg=-22\nfal_len0=-22\nfal_ok=0\nftrunc=0\nfsync=0\ncls=0\n")
        }
        "fs_fchmod_statx" => Some(concat!(
            "open=1\nftrunc=0\nfchmod=0\nfchmodat=0\ncls1=0\n",
            "stx_res=-22\nstx_ok=0\nstx_chk=1\n"
        )),
        "fs_symlinkat_readlinkat" => Some("cls1=0\nsym=0\nrl=6\nrl_eq=1\nul_lnk=0\n"),
        "fs_renameat_renameat2" => Some("cls1=0\nren1=0\ncls3=0\nren2_ex=-17\nren2_bad=-22\n"),
        "fs_getdents64" => Some("mkdir=0\ncls1=0\nsym=0\ndents=1\n"),
        "fs_fchdir" => Some("mkdir=0\nmksub=0\nfch1=0\nstx_sub=0\nfch2=0\n"),
        "fs_utimensat_and_umask" => Some("cls=0\nut_omit=0\nut_bad=-22\num0=1\num1=63\num2=18\n"),
        "fs_unlinkat_rmdir" => Some("mkdir=0\ncls=0\nrmdir_ne=-39\nul1=0\nrmdir_ok=0\n"),
        "net_socket_shutdown_recvfrom" => {
            Some("sock=1\nrecv_pre=-107\nshut_rd=-107\nrecv_post=0\nshut_bad=-22\ncls=0\n")
        }
        "net_socket_create_errors" => Some("bad_type=-22\nbad_af=-97\n"),
        "net_socket_sockopts" => {
            Some("sock=1\nss_ok=0\nss_neg=-22\nss_lng=0\nss_lng_sm=-22\ngs_ok=0\ngs_val=1\ncls=0\n")
        }
        "clock_gettime_valid_and_efault" => {
            Some("clk0=0\nclk0_ok=1\nclk1=0\nclk1_ok=1\nclk7=0\nclk7_ok=1\nclk_efault=-14\n")
        }
        "getrandom_basic_and_errors" => Some("gr16=16\ngr0=0\ngr_bad=-22\ngr_both=-22\n"),
        "sched_affinity_and_ids" => Some("aff_ok=1\naff_badlen=-22\naff_esrch=-3\nids=1\n"),
        _ => None,
    }
}

/// Compile and execute native Linux x86-64 `SyscallDiff` probes without invoking `x86_diff_eval`,
/// verifying clean `-Wall -Werror` compilation, expected termination status, exact expected
/// `stdout` (where specified), and empty `stderr`.
pub fn run_x86_syscall_probes_native_only(filter: Option<&str>) -> Result<X86SyscallDiffResult> {
    let (cc, is_clang) = discover_x86_cc()?;
    let tmp = tempfile::tempdir().context("create tempdir for native x86 SyscallDiff")?;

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

        let nat_out = Command::new(&elf_path)
            .current_dir(&native_cwd)
            .output()
            .with_context(|| format!("run native x86 SyscallDiff probe {}", probe.name))?;
        let nat_term = native_termination(nat_out.status);
        let nat_stdout = String::from_utf8_lossy(&nat_out.stdout).to_string();
        let nat_stderr = String::from_utf8_lossy(&nat_out.stderr).to_string();
        let stdout_ok = match expected_native_stdout(probe.name) {
            Some(exp) => nat_stdout == exp,
            None => !nat_stdout.is_empty(),
        };

        if nat_term == probe.expected && nat_stderr.is_empty() && stdout_ok {
            res.passed += 1;
        } else {
            res.failures.push(format!(
                "native_syscall_probe[{}]: expected={} native={}\n  \
                 expected_stdout={:?}\n  \
                 native_stdout  ={nat_stdout:?}\n  \
                 native_stderr  ={nat_stderr:?}",
                probe.name,
                probe.expected,
                nat_term,
                expected_native_stdout(probe.name)
            ));
        }
    }

    Ok(res)
}

pub fn run_x86_syscall_diff_suite(
    repo_root: &Path,
    x86_diff_eval_override: Option<&Path>,
    filter: Option<&str>,
) -> Result<X86SyscallDiffResult> {
    crate::host_assumptions::enforce_host_assumptions_once(
        crate::host_assumptions::TargetArch::X86_64,
    )?;
    let host_cpu_json = crate::host_assumptions::detect_native_x86_cpu_profile()
        .ok()
        .map(|p| {
            eprintln!("[cpu-profile] x86-64 host detected: {}", p.summary());
            p.to_lean_json().to_string()
        });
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

        // 2. Run under Lean `x86_diff_eval --run-elf`, parameterized by the live host CpuProfile.
        let mut lean_cmd = Command::new(&bin);
        lean_cmd
            .args(["--run-elf"])
            .arg(&elf_path)
            .args(["--max-steps", "50000"]);
        if let Some(ref prof_json) = host_cpu_json {
            lean_cmd.args(["--cpu-profile", prof_json]);
        }
        let lean_out = lean_cmd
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
    fn test_x86_native_linux_probes_compile_and_run() {
        let res = run_x86_syscall_probes_native_only(None)
            .expect("x86 native Linux probe compilation & execution");
        assert!(
            res.failures.is_empty(),
            "x86 native probe failures ({}/{} passed):\n{}",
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

    #[test]
    fn test_x86_munmap_frozen_ro_fails_closed() {
        let repo_root = crate::default_repo_root();
        let bin = ensure_x86_diff_eval_bin(&repo_root, None).expect("ensure `x86_diff_eval` binary");
        let (cc, is_clang) = discover_x86_cc().expect("discover x86 C compiler");
        let tmp = tempfile::tempdir().expect("create tempdir");
        let c_path = tmp.path().join("munmap_frozen_ro.c");
        let elf_path = tmp.path().join("munmap_frozen_ro.elf");
        let body = r#"
static void probe_main(void) {
    i64 pro = sys6(9L, 0L, 4096L, 1L, 0x22L, -1L, 0L);
    (void)sys2(11L, pro, 4096L);
    sys_exit(0);
}
"#;
        fs::write(&c_path, format!("{PROBE_PRELUDE}\n{body}")).expect("write probe source");
        compile_probe(&cc, is_clang, &c_path, &elf_path).expect("compile frozen-ro probe");

        let lean_out = Command::new(&bin)
            .args(["--run-elf"])
            .arg(&elf_path)
            .args(["--max-steps", "50000"])
            .output()
            .expect("invoke x86_diff_eval --run-elf on frozen-ro munmap probe");
        let lean_raw = String::from_utf8_lossy(&lean_out.stdout);
        assert!(
            !lean_out.status.success(),
            "expected munmap on frozen PROT_READ page to fail closed, got exit 0:\n{lean_raw}"
        );
        assert!(
            lean_raw.contains("status: exception: munmap on frozen memory"),
            "expected `status: exception: munmap on frozen memory` in x86_diff_eval output, got:\n{lean_raw}"
        );
    }

    #[test]
    fn test_x86_clock_gettime_unmodeled_clockid_fails_closed() {
        let repo_root = crate::default_repo_root();
        let bin = ensure_x86_diff_eval_bin(&repo_root, None).expect("ensure `x86_diff_eval` binary");
        let (cc, is_clang) = discover_x86_cc().expect("discover x86 C compiler");
        let tmp = tempfile::tempdir().expect("create tempdir");
        let c_path = tmp.path().join("clock_unmodeled.c");
        let elf_path = tmp.path().join("clock_unmodeled.elf");
        let body = r#"
struct timespec_t {
    i64 tv_sec;
    i64 tv_nsec;
};

static void probe_main(void) {
    struct timespec_t ts = { 0, 0 };
    (void)sys2(228L, 99L, (i64)&ts);
    sys_exit(0);
}
"#;
        fs::write(&c_path, format!("{PROBE_PRELUDE}\n{body}")).expect("write probe source");
        compile_probe(&cc, is_clang, &c_path, &elf_path).expect("compile clock_gettime probe");

        let lean_out = Command::new(&bin)
            .args(["--run-elf"])
            .arg(&elf_path)
            .args(["--max-steps", "50000"])
            .output()
            .expect("invoke x86_diff_eval --run-elf on unmodeled clockid probe");
        let lean_raw = String::from_utf8_lossy(&lean_out.stdout);
        assert!(
            !lean_out.status.success(),
            "expected unmodeled clock_gettime clockid to fail closed, got exit 0:\n{lean_raw}"
        );
        assert!(
            lean_raw.contains("status: exception: unmodeled clock_gettime clockid"),
            "expected `status: exception: unmodeled clock_gettime clockid` in x86_diff_eval output, got:\n{lean_raw}"
        );
    }
}
