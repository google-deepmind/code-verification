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

__attribute__((unused)) static inline i64 sys0(u64 nr) {
    return sys6(nr, 0UL, 0UL, 0UL, 0UL, 0UL, 0UL);
}

__attribute__((unused)) static inline i64 sys1(u64 nr, u64 a0) {
    return sys6(nr, a0, 0UL, 0UL, 0UL, 0UL, 0UL);
}

__attribute__((unused)) static inline i64 sys2(u64 nr, u64 a0, u64 a1) {
    return sys6(nr, a0, a1, 0UL, 0UL, 0UL, 0UL);
}

__attribute__((unused)) static inline i64 sys3(u64 nr, u64 a0, u64 a1, u64 a2) {
    return sys6(nr, a0, a1, a2, 0UL, 0UL, 0UL);
}

__attribute__((unused)) static inline i64 sys4(u64 nr, u64 a0, u64 a1, u64 a2, u64 a3) {
    return sys6(nr, a0, a1, a2, a3, 0UL, 0UL);
}

__attribute__((unused)) static inline i64 sys5(u64 nr, u64 a0, u64 a1, u64 a2, u64 a3, u64 a4) {
    return sys6(nr, a0, a1, a2, a3, a4, 0UL);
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

static char out_buf[4096];
static u64 out_len = 0;

static void kv(const char *k, i64 v) {
    u64 len = out_len;
    while (*k && len < sizeof(out_buf)) {
        out_buf[len++] = *k++;
    }
    if (len < sizeof(out_buf)) {
        out_buf[len++] = '=';
    }
    u64 uv;
    if (v < 0) {
        if (len < sizeof(out_buf)) {
            out_buf[len++] = '-';
        }
        uv = (u64)(-(v + 1)) + 1ULL;
    } else {
        uv = (u64)v;
    }
    if (uv == 0) {
        if (len < sizeof(out_buf)) {
            out_buf[len++] = '0';
        }
    } else {
        char tmp[32];
        int n = 0;
        while (uv > 0) {
            tmp[n++] = (char)('0' + (uv % 10ULL));
            uv /= 10ULL;
        }
        while (n > 0 && len < sizeof(out_buf)) {
            out_buf[len++] = tmp[--n];
        }
    }
    if (len < sizeof(out_buf)) {
        out_buf[len++] = '\n';
    }
    out_len = len;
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

const AARCH64_SYSCALL_PROBES: &[Aarch64SyscallProbe] = &[
    Aarch64SyscallProbe {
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
    },
    Aarch64SyscallProbe {
        name: "eventfd2_read_basic",
        expected: Termination::Exited(0),
        expected_stdout: "efd=1\nr1=8\nv1=5\nr_eagain=-11\nr_short=-22\nc1=0\n",
        body: r#"
#define EFD_NONBLOCK  0x00800UL
#define EFD_CLOEXEC   0x80000UL

static void probe_main(void) {
    /* SYS_eventfd2 = 19, SYS_read = 63, SYS_close = 57 */
    i64 efd = sys2(19UL, 5UL, EFD_NONBLOCK | EFD_CLOEXEC);
    kv("efd", efd >= 3 ? 1 : 0);

    u64 v = 0;
    kv("r1", sys3(63UL, (u64)efd, (u64)&v, 8UL));
    kv("v1", (i64)v);
    kv("r_eagain", sys3(63UL, (u64)efd, (u64)&v, 8UL));
    kv("r_short", sys3(63UL, (u64)efd, (u64)&v, 4UL));
    kv("c1", sys1(57UL, (u64)efd));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "eventfd2_write_and_errors",
        expected: Termination::Exited(0),
        expected_stdout: "efd=1\nw3=8\nw5=8\nr2=8\nv2=8\nw_max=-22\nw_short=-22\nc1=0\n",
        body: r#"
#define EFD_NONBLOCK  0x00800UL
#define EFD_CLOEXEC   0x80000UL

static void probe_main(void) {
    /* SYS_eventfd2 = 19, SYS_read = 63, SYS_write = 64, SYS_close = 57 */
    i64 efd = sys2(19UL, 0UL, EFD_NONBLOCK | EFD_CLOEXEC);
    kv("efd", efd >= 3 ? 1 : 0);

    u64 v = 0;
    u64 add3 = 3ULL;
    u64 add5 = 5ULL;
    u64 max64 = 0xffffffffffffffffULL;
    kv("w3", sys3(64UL, (u64)efd, (u64)&add3, 8UL));
    kv("w5", sys3(64UL, (u64)efd, (u64)&add5, 8UL));
    kv("r2", sys3(63UL, (u64)efd, (u64)&v, 8UL));
    kv("v2", (i64)v);
    kv("w_max", sys3(64UL, (u64)efd, (u64)&max64, 8UL));
    kv("w_short", sys3(64UL, (u64)efd, (u64)&add3, 4UL));
    kv("c1", sys1(57UL, (u64)efd));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "eventfd2_iov_zero",
        expected: Termination::Exited(0),
        expected_stdout: "efd=1\nrv0=0\nwv0=0\nrv_z1=0\nwv_z1=0\nc1=0\n",
        body: r#"
#define EFD_NONBLOCK  0x00800UL
#define EFD_CLOEXEC   0x80000UL

struct iovec_t {
    void *iov_base;
    u64 iov_len;
};

static void probe_main(void) {
    /* SYS_eventfd2 = 19, SYS_readv = 65, SYS_writev = 66, SYS_close = 57 */
    i64 efd = sys2(19UL, 0UL, EFD_NONBLOCK | EFD_CLOEXEC);
    kv("efd", efd >= 3 ? 1 : 0);

    struct iovec_t ziov = { (void *)0, 0ULL };
    kv("rv0", sys3(65UL, (u64)efd, 0UL, 0UL));
    kv("wv0", sys3(66UL, (u64)efd, 0UL, 0UL));
    kv("rv_z1", sys3(65UL, (u64)efd, (u64)&ziov, 1UL));
    kv("wv_z1", sys3(66UL, (u64)efd, (u64)&ziov, 1UL));
    kv("c1", sys1(57UL, (u64)efd));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "eventfd2_semaphore_and_bad_flags",
        expected: Termination::Exited(0),
        expected_stdout: "bad_efd=-22\nsfd=1\nsr1=8\nsv1=1\nsr2=8\nsv2=1\nsr3=-11\nc2=0\n",
        body: r#"
#define EFD_SEMAPHORE 0x00001UL
#define EFD_NONBLOCK  0x00800UL
#define EFD_CLOEXEC   0x80000UL

static void probe_main(void) {
    /* SYS_eventfd2 = 19, SYS_read = 63, SYS_close = 57 */
    kv("bad_efd", sys2(19UL, 0UL, 0x12345UL));

    i64 sfd = sys2(19UL, 2UL, EFD_SEMAPHORE | EFD_NONBLOCK | EFD_CLOEXEC);
    kv("sfd", sfd >= 3 ? 1 : 0);
    u64 v = 0;
    kv("sr1", sys3(63UL, (u64)sfd, (u64)&v, 8UL));
    kv("sv1", (i64)v);
    kv("sr2", sys3(63UL, (u64)sfd, (u64)&v, 8UL));
    kv("sv2", (i64)v);
    kv("sr3", sys3(63UL, (u64)sfd, (u64)&v, 8UL));
    kv("c2", sys1(57UL, (u64)sfd));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "epoll_ctl_add_pwait",
        expected: Termination::Exited(0),
        expected_stdout: "epfd=1\nadd=0\npw1=1\npw1_ev=1\npw1_dat=1\nc1=0\nc2=0\n",
        body: r#"
#define EFD_NONBLOCK  0x00800UL
#define EFD_CLOEXEC   0x80000UL
#define EPOLL_CLOEXEC 0x80000UL
#define EPOLL_CTL_ADD 1UL
#define EPOLLIN       0x00000001U

struct epoll_event_a64 {
    u32 events;
    u32 _pad;
    u64 data;
};

_Static_assert(sizeof(struct epoll_event_a64) == 16, "AArch64 epoll_event must be 16 bytes");

static struct epoll_event_a64 out_ev[4];

static void probe_main(void) {
    /* SYS_eventfd2 = 19, SYS_epoll_create1 = 20, SYS_epoll_ctl = 21, SYS_epoll_pwait = 22 */
    i64 efd = sys2(19UL, 1UL, EFD_NONBLOCK | EFD_CLOEXEC);
    i64 epfd = sys1(20UL, EPOLL_CLOEXEC);
    kv("epfd", epfd >= 3 ? 1 : 0);

    struct epoll_event_a64 ev;
    ev.events = EPOLLIN;
    ev._pad = 0U;
    ev.data = 0x1122334455667788ULL;
    kv("add", sys4(21UL, (u64)epfd, EPOLL_CTL_ADD, (u64)efd, (u64)&ev));

    kv("pw1", sys6(22UL, (u64)epfd, (u64)out_ev, 4UL, 0UL, 0UL, 8UL));
    kv("pw1_ev", (i64)out_ev[0].events);
    kv("pw1_dat", out_ev[0].data == 0x1122334455667788ULL ? 1 : 0);

    /* SYS_close = 57 */
    kv("c1", sys1(57UL, (u64)efd));
    kv("c2", sys1(57UL, (u64)epfd));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "epoll_ctl_mod_del_pwait",
        expected: Termination::Exited(0),
        expected_stdout: "add=0\nmod=0\npw2=1\npw2_ev=5\npw2_dat=1\ndel1=0\ndel2=-2\n",
        body: r#"
#define EFD_NONBLOCK  0x00800UL
#define EFD_CLOEXEC   0x80000UL
#define EPOLL_CLOEXEC 0x80000UL
#define EPOLL_CTL_ADD 1UL
#define EPOLL_CTL_DEL 2UL
#define EPOLL_CTL_MOD 3UL
#define EPOLLIN       0x00000001U
#define EPOLLOUT      0x00000004U

struct epoll_event_a64 {
    u32 events;
    u32 _pad;
    u64 data;
};

static struct epoll_event_a64 out_ev[4];

static void probe_main(void) {
    /* SYS_eventfd2 = 19, SYS_epoll_create1 = 20, SYS_epoll_ctl = 21, SYS_epoll_pwait = 22 */
    i64 efd = sys2(19UL, 1UL, EFD_NONBLOCK | EFD_CLOEXEC);
    i64 epfd = sys1(20UL, EPOLL_CLOEXEC);

    struct epoll_event_a64 ev;
    ev.events = EPOLLIN;
    ev._pad = 0U;
    ev.data = 0x1122334455667788ULL;
    kv("add", sys4(21UL, (u64)epfd, EPOLL_CTL_ADD, (u64)efd, (u64)&ev));

    ev.events = EPOLLIN | EPOLLOUT;
    ev.data = 0xdeadbeefcafebabeULL;
    kv("mod", sys4(21UL, (u64)epfd, EPOLL_CTL_MOD, (u64)efd, (u64)&ev));
    kv("pw2", sys6(22UL, (u64)epfd, (u64)out_ev, 4UL, 0UL, 0UL, 8UL));
    kv("pw2_ev", (i64)out_ev[0].events);
    kv("pw2_dat", out_ev[0].data == 0xdeadbeefcafebabeULL ? 1 : 0);

    kv("del1", sys4(21UL, (u64)epfd, EPOLL_CTL_DEL, (u64)efd, 0UL));
    kv("del2", sys4(21UL, (u64)epfd, EPOLL_CTL_DEL, (u64)efd, 0UL));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "epoll_ctl_add_errors",
        expected: Termination::Exited(0),
        expected_stdout: "bad_ep=-22\nadd=0\ndup=-17\nself=-22\nc1=0\n",
        body: r#"
#define EFD_NONBLOCK  0x00800UL
#define EFD_CLOEXEC   0x80000UL
#define EPOLL_CLOEXEC 0x80000UL
#define EPOLL_CTL_ADD 1UL
#define EPOLLIN       0x00000001U

struct epoll_event_a64 {
    u32 events;
    u32 _pad;
    u64 data;
};

static void probe_main(void) {
    /* SYS_eventfd2 = 19, SYS_epoll_create1 = 20, SYS_epoll_ctl = 21, SYS_close = 57 */
    kv("bad_ep", sys1(20UL, 0x1234UL));
    i64 efd = sys2(19UL, 1UL, EFD_NONBLOCK | EFD_CLOEXEC);
    i64 epfd = sys1(20UL, EPOLL_CLOEXEC);

    struct epoll_event_a64 ev;
    ev.events = EPOLLIN;
    ev._pad = 0U;
    ev.data = 0x1122334455667788ULL;
    kv("add", sys4(21UL, (u64)epfd, EPOLL_CTL_ADD, (u64)efd, (u64)&ev));
    kv("dup", sys4(21UL, (u64)epfd, EPOLL_CTL_ADD, (u64)efd, (u64)&ev));
    kv("self", sys4(21UL, (u64)epfd, EPOLL_CTL_ADD, (u64)epfd, (u64)&ev));
    kv("c1", sys1(57UL, (u64)efd));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "epoll_rw_and_pwait_errors",
        expected: Termination::Exited(0),
        expected_stdout: "epfd=1\npwrite_ep=-29\nwrite_ep=-22\nread_ep=-22\npw_max0=-22\npw_sigsz=-22\nc2=0\n",
        body: r#"
#define EPOLL_CLOEXEC 0x80000UL

struct epoll_event_a64 {
    u32 events;
    u32 _pad;
    u64 data;
};

static struct epoll_event_a64 out_ev[4];
static u64 dummy_buf = 0;
static u64 sig_mask = 0;

static void probe_main(void) {
    /* SYS_epoll_create1 = 20, SYS_epoll_pwait = 22, SYS_read = 63, SYS_write = 64, SYS_pwrite64 = 68 */
    i64 epfd = sys1(20UL, EPOLL_CLOEXEC);
    kv("epfd", epfd >= 3 ? 1 : 0);

    kv("pwrite_ep", sys4(68UL, (u64)epfd, (u64)&dummy_buf, 8UL, 0UL));
    kv("write_ep", sys3(64UL, (u64)epfd, (u64)&dummy_buf, 8UL));
    kv("read_ep", sys3(63UL, (u64)epfd, (u64)&dummy_buf, 8UL));
    kv("pw_max0", sys6(22UL, (u64)epfd, (u64)out_ev, 0UL, 0UL, 0UL, 8UL));
    kv("pw_sigsz", sys6(22UL, (u64)epfd, (u64)out_ev, 4UL, 0UL, (u64)&sig_mask, 4UL));
    kv("c2", sys1(57UL, (u64)epfd));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "prctl_vma_anon_name",
        expected: Termination::Exited(0),
        expected_stdout: "mmap=1\nset_ok=1\nclr_ok=1\nyield=0\nunmap=0\n",
        body: r#"
#define PR_SET_VMA           0x53564d41UL
#define PR_SET_VMA_ANON_NAME 0UL

static void probe_main(void) {
    /* SYS_mmap = 222, SYS_prctl = 167, SYS_sched_yield = 124, SYS_munmap = 215 */
    i64 p = sys6(222UL, 0UL, 4096UL, 3UL, 0x22UL, (u64)-1L, 0UL);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);

    /* Accept 0 (CONFIG_ANON_VMA_NAME=y) or -EINVAL (-22, QEMU user-mode / CONFIG=n). */
    i64 rc_ok = sys5(167UL, PR_SET_VMA, PR_SET_VMA_ANON_NAME, (u64)p, 4096UL, (u64)"audit_test");
    kv("set_ok", (rc_ok == 0 || rc_ok == -22) ? 1 : 0);
    i64 rc_clr = sys5(167UL, PR_SET_VMA, PR_SET_VMA_ANON_NAME, (u64)p, 4096UL, 0UL);
    kv("clr_ok", (rc_clr == 0 || rc_clr == -22) ? 1 : 0);

    kv("yield", sys0(124UL));
    kv("unmap", sys2(215UL, (u64)p, 4096UL));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "prctl_vma_anon_name_errors",
        expected: Termination::Exited(0),
        expected_stdout: "mmap=1\nbad_nl=-22\nbad_br=-22\nbad_sub=-22\nunalign=-22\nunmap=0\n",
        body: r#"
#define PR_SET_VMA           0x53564d41UL
#define PR_SET_VMA_ANON_NAME 0UL

static void probe_main(void) {
    /* SYS_mmap = 222, SYS_prctl = 167, SYS_munmap = 215 */
    i64 p = sys6(222UL, 0UL, 4096UL, 3UL, 0x22UL, (u64)-1L, 0UL);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);

    kv("bad_nl", sys5(167UL, PR_SET_VMA, PR_SET_VMA_ANON_NAME, (u64)p, 4096UL, (u64)"bad\nname"));
    kv("bad_br", sys5(167UL, PR_SET_VMA, PR_SET_VMA_ANON_NAME, (u64)p, 4096UL, (u64)"bad[name]"));
    kv("bad_sub", sys5(167UL, PR_SET_VMA, 1UL, (u64)p, 4096UL, (u64)"audit_test"));
    kv("unalign", sys5(167UL, PR_SET_VMA, PR_SET_VMA_ANON_NAME, (u64)p + 1UL, 4096UL, (u64)"audit_test"));
    kv("unmap", sys2(215UL, (u64)p, 4096UL));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "mmap_fixed_noreplace",
        expected: Termination::Exited(0),
        expected_stdout: "mmap=1\nunmap2=0\nnorep_exist=-17\nnorep_ok=1\nunm1=0\n",
        body: r#"
#define MAP_PRIV_ANON       0x000022UL
#define MAP_FIXED_NOREPLACE 0x100000UL

static void probe_main(void) {
    /* SYS_mmap = 222, SYS_munmap = 215 */
    i64 p = sys6(222UL, 0UL, 8192UL, 3UL, MAP_PRIV_ANON, (u64)-1L, 0UL);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);
    kv("unmap2", sys2(215UL, (u64)p + 4096UL, 4096UL));
    kv("norep_exist", sys6(222UL, (u64)p, 4096UL, 3UL, MAP_PRIV_ANON | MAP_FIXED_NOREPLACE, (u64)-1L, 0UL));
    i64 p2 = sys6(222UL, (u64)p + 4096UL, 4096UL, 3UL, MAP_PRIV_ANON | MAP_FIXED_NOREPLACE, (u64)-1L, 0UL);
    kv("norep_ok", p2 == p + 4096L ? 1 : 0);
    kv("unm1", sys2(215UL, (u64)p, 8192UL));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "mmap_prot_read",
        expected: Termination::Exited(0),
        expected_stdout: "mmap=1\nmmap_ro=1\nro_zero=1\nmp_ro=0\nro_val=1\n",
        body: r#"
#define MAP_PRIV_ANON 0x000022UL

static void probe_main(void) {
    /* SYS_mmap = 222, SYS_mprotect = 226 */
    i64 p = sys6(222UL, 0UL, 4096UL, 3UL, MAP_PRIV_ANON, (u64)-1L, 0UL);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);

    i64 pro = sys6(222UL, 0UL, 4096UL, 1UL, MAP_PRIV_ANON, (u64)-1L, 0UL);
    kv("mmap_ro", (pro > 0 && (pro & 0xfffL) == 0) ? 1 : 0);
    volatile const u8 *ro = (volatile const u8 *)(u64)pro;
    kv("ro_zero", ro[0] == 0 ? 1 : 0);

    volatile u8 *buf = (volatile u8 *)(u64)p;
    buf[0] = 0x33;
    /* One-way freeze RW -> RO; frozen Perm.ro pages are intentionally not munmap'd here. */
    kv("mp_ro", sys3(226UL, (u64)p, 4096UL, 1UL));
    kv("ro_val", buf[0] == 0x33 ? 1 : 0);

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "mprotect_partial_rw_hole",
        expected: Termination::Exited(0),
        expected_stdout: concat!(
            "mmap4=1\nunm2=0\nmp_rw_part=-12\nrw_ok=1\n",
            "mmap_h=1\nunm_h0=0\nmp_hole_none=-12\nafter_hole_r=1\nmp_hole_ro=-12\nafter_hole_w=1\n"
        ),
        body: r#"
#define MAP_PRIV_ANON 0x000022UL

static void probe_main(void) {
    /* SYS_mmap = 222, SYS_munmap = 215, SYS_mprotect = 226 */
    /* 1. [PROT_NONE, PROT_NONE, HOLE, PROT_NONE] -> PROT_RW commits [0, 2*4096) and returns -ENOMEM. */
    i64 p = sys6(222UL, 0UL, 4UL * 4096UL, 0UL, MAP_PRIV_ANON, (u64)-1L, 0UL);
    kv("mmap4", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);
    kv("unm2", sys2(215UL, (u64)p + 2UL * 4096UL, 4096UL));
    kv("mp_rw_part", sys3(226UL, (u64)p, 4UL * 4096UL, 3UL));
    volatile u8 *buf = (volatile u8 *)(u64)p;
    buf[0] = 0x41;
    buf[4096] = 0x42;
    kv("rw_ok", (buf[0] == 0x41 && buf[4096] == 0x42) ? 1 : 0);

    /* 2. [HOLE, RW] -> PROT_NONE / PROT_READ return -ENOMEM and leave page 1 writable. */
    i64 h = sys6(222UL, 0UL, 2UL * 4096UL, 3UL, MAP_PRIV_ANON, (u64)-1L, 0UL);
    kv("mmap_h", (h > 0 && (h & 0xfffL) == 0) ? 1 : 0);
    volatile u8 *hbuf = (volatile u8 *)(u64)h;
    hbuf[4096] = 0x77;
    kv("unm_h0", sys2(215UL, (u64)h, 4096UL));
    kv("mp_hole_none", sys3(226UL, (u64)h, 2UL * 4096UL, 0UL));
    kv("after_hole_r", hbuf[4096] == 0x77 ? 1 : 0);
    kv("mp_hole_ro", sys3(226UL, (u64)h, 2UL * 4096UL, 1UL));
    hbuf[4096] = 0x88;
    kv("after_hole_w", hbuf[4096] == 0x88 ? 1 : 0);

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "mprotect_partial_ro",
        expected: Termination::Exited(0),
        expected_stdout: "mmap_r=1\nunm_r1=0\nmp_ro_part=-12\nro_val=1\nmp_ro_idem=-12\n",
        body: r#"
#define MAP_PRIV_ANON 0x000022UL

static void probe_main(void) {
    /* [RW, HOLE] -> PROT_READ freezes page 0 to RO and returns -ENOMEM; repeat is idempotent.
       Note: QEMU linux-user `target_mprotect` skips updating its guest `PAGE_EXEC` flag when host
       `mprotect` returns `-ENOMEM`, so partial-range `[RW, HOLE] -> PROT_RX` is differentially
       tested against native Linux 7.3 in `x86_syscall_diff.rs` (`vm_mprotect_partial_rx`) and
       verified directly under `Arm64.Trusted` in `test_aarch64_mprotect_partial_rx_*`. */
    i64 r = sys6(222UL, 0UL, 2UL * 4096UL, 3UL, MAP_PRIV_ANON, (u64)-1L, 0UL);
    kv("mmap_r", (r > 0 && (r & 0xfffL) == 0) ? 1 : 0);
    volatile u8 *rbuf = (volatile u8 *)(u64)r;
    rbuf[0] = 0x55;
    kv("unm_r1", sys2(215UL, (u64)r + 4096UL, 4096UL));
    kv("mp_ro_part", sys3(226UL, (u64)r, 2UL * 4096UL, 1UL));
    kv("ro_val", rbuf[0] == 0x55 ? 1 : 0);
    kv("mp_ro_idem", sys3(226UL, (u64)r, 2UL * 4096UL, 1UL));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "madvise_dontneed_and_free",
        expected: Termination::Exited(0),
        expected_stdout: "mmap=1\nmadv_dn=0\ndn_zero=1\nmadv_free=0\nunm=0\n",
        body: r#"
#define MAP_PRIV_ANON 0x000022UL

static void probe_main(void) {
    /* SYS_mmap = 222, SYS_munmap = 215, SYS_madvise = 233 */
    i64 p = sys6(222UL, 0UL, 4096UL, 3UL, MAP_PRIV_ANON, (u64)-1L, 0UL);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);

    volatile u8 *buf = (volatile u8 *)(u64)p;
    buf[0] = 0x5a;
    kv("madv_dn", sys3(233UL, (u64)p, 4096UL, 4UL));
    kv("dn_zero", buf[0] == 0 ? 1 : 0);

    kv("madv_free", sys3(233UL, (u64)p, 4096UL, 8UL));
    kv("unm", sys2(215UL, (u64)p, 4096UL));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "madvise_ksm_tbi_and_unalign",
        expected: Termination::Exited(0),
        expected_stdout: concat!(
            "mmap=1\nmadv_norm=0\nmadv_wipe=0\nmadv_mrg=1\n",
            "madv_unal=-22\ntbi_madv=0\nval_ok=1\nunm=0\n"
        ),
        body: r#"
#define MAP_PRIV_ANON 0x000022UL

static void probe_main(void) {
    /* SYS_mmap = 222, SYS_munmap = 215, SYS_madvise = 233 */
    i64 p = sys6(222UL, 0UL, 4096UL, 3UL, MAP_PRIV_ANON, (u64)-1L, 0UL);
    kv("mmap", (p > 0 && (p & 0xfffL) == 0) ? 1 : 0);

    /* Note: QEMU linux-user turns unknown madvise advice (e.g. MADV_DONTNEED_LOCKED/999) into
       no-op 0; those are tested directly against native Linux 7.3 in x86_syscall_diff.rs. */
    volatile u8 *buf = (volatile u8 *)(u64)p;
    buf[0] = 0x33;
    kv("madv_norm", sys3(233UL, (u64)p, 4096UL, 0UL));
    kv("madv_wipe", sys3(233UL, (u64)p, 4096UL, 18UL));
    i64 rc_mrg = sys3(233UL, (u64)p, 4096UL, 12UL);
    kv("madv_mrg", (rc_mrg == 0 || rc_mrg == -22 || rc_mrg == -11) ? 1 : 0);
    kv("madv_unal", sys3(233UL, (u64)p + 1UL, 4096UL, 0UL));

    /* AArch64 TBI tagged user pointer (bit 55 == 0, tag 0xab) accepted by madvise(MADV_NORMAL). */
    u64 tagged = ((u64)p) | (0xabULL << 56);
    kv("tbi_madv", sys3(233UL, tagged, 4096UL, 0UL));
    kv("val_ok", buf[0] == 0x33 ? 1 : 0);
    kv("unm", sys2(215UL, (u64)p, 4096UL));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fstat_stdio_layout",
        expected: Termination::Exited(0),
        expected_stdout: "fstat1=1\n",
        body: r#"
static u64 stwords[18]; /* 128-byte AArch64 struct stat + 16-byte canary */

static void probe_main(void) {
    /* Verify 128-byte AArch64 struct stat on stdout pipe (SYS_fstat = 80). */
    stwords[16] = 0x5a5a5a5a5a5a5a5aULL;
    stwords[17] = 0xa5a5a5a5a5a5a5a5ULL;
    i64 fs1 = sys2(80UL, 1UL, (u64)stwords);
    const u8 *st = (const u8 *)stwords;
    u32 st1_mode = load_le32(st + 16);
    u32 st1_nlink = load_le32(st + 20);
    u32 st1_blk = load_le32(st + 56);
    kv("fstat1", (fs1 == 0 && (st1_mode & 0170000U) == 0010000U &&
                  st1_nlink == 1U && st1_blk == 4096U &&
                  stwords[16] == 0x5a5a5a5a5a5a5a5aULL &&
                  stwords[17] == 0xa5a5a5a5a5a5a5a5ULL) ? 1 : 0);

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fs_mkdirat_openat2_errors",
        expected: Termination::Exited(0),
        expected_stdout: "mkdir=0\nmkdir_dup=-17\noa2_sm=-22\noa2_big=-7\noa2_mode=-22\n",
        body: r#"
#define A64_O_RDONLY 0x00000UL
#define A64_O_RDWR   0x00002UL
#define A64_O_CREAT  0x00040UL
#define A64_O_TRUNC  0x00200UL

struct open_how_t {
    u64 flags;
    u64 mode;
    u64 resolve;
};

static void probe_main(void) {
    /* SYS_mkdirat = 34, SYS_openat2 = 437 */
    kv("mkdir", sys3(34UL, (u64)-100L, (u64)"extdir", 0755UL));
    kv("mkdir_dup", sys3(34UL, (u64)-100L, (u64)"extdir", 0755UL));

    struct open_how_t how_ok = { A64_O_CREAT | A64_O_RDWR | A64_O_TRUNC, 0644ULL, 0ULL };
    struct open_how_t how_bad = { A64_O_RDONLY, 0644ULL, 0ULL };
    kv("oa2_sm", sys4(437UL, (u64)-100L, (u64)"extdir/f1.bin", (u64)&how_ok, 16UL));
    kv("oa2_big", sys4(437UL, (u64)-100L, (u64)"extdir/f1.bin", (u64)&how_ok, 8192UL));
    kv("oa2_mode", sys4(437UL, (u64)-100L, (u64)"extdir/f1.bin", (u64)&how_bad, 24UL));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fs_openat2_pread_pwrite",
        expected: Termination::Exited(0),
        expected_stdout: "mkdir=0\noa2_ok=1\npw=8\npr=12\npr_ok=1\ncls=0\n",
        body: r#"
#define A64_O_RDWR  0x00002UL
#define A64_O_CREAT 0x00040UL
#define A64_O_TRUNC 0x00200UL

struct open_how_t {
    u64 flags;
    u64 mode;
    u64 resolve;
};

static u8 rbuf[32];

static void probe_main(void) {
    /* SYS_mkdirat = 34, SYS_openat2 = 437, SYS_pwrite64 = 68, SYS_pread64 = 67, SYS_close = 57 */
    kv("mkdir", sys3(34UL, (u64)-100L, (u64)"extdir", 0755UL));
    struct open_how_t how_ok = { A64_O_CREAT | A64_O_RDWR | A64_O_TRUNC, 0644ULL, 0ULL };
    i64 fd = sys4(437UL, (u64)-100L, (u64)"extdir/f1.bin", (u64)&how_ok, 24UL);
    kv("oa2_ok", fd >= 3 ? 1 : 0);

    kv("pw", sys4(68UL, (u64)fd, (u64)"ABCDEFGH", 8UL, 4UL));
    i64 pr = sys4(67UL, (u64)fd, (u64)rbuf, 12UL, 0UL);
    kv("pr", pr);
    kv("pr_ok", (pr == 12 && rbuf[0] == 0 && rbuf[3] == 0 && rbuf[4] == 'A' && rbuf[11] == 'H') ? 1 : 0);
    kv("cls", sys1(57UL, (u64)fd));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fs_fallocate_ftruncate_fsync",
        expected: Termination::Exited(0),
        expected_stdout: "open=1\nfal_neg=-22\nfal_len0=-22\nfal_ok=0\nftrunc=0\nfsync=0\ncls=0\n",
        body: r#"
#define A64_O_RDWR  0x00002UL
#define A64_O_CREAT 0x00040UL
#define A64_O_TRUNC 0x00200UL

static void probe_main(void) {
    /* SYS_openat = 56, SYS_fallocate = 47, SYS_ftruncate = 46, SYS_fsync = 82, SYS_close = 57 */
    i64 fd = sys4(56UL, (u64)-100L, (u64)"f1.bin", A64_O_CREAT | A64_O_RDWR | A64_O_TRUNC, 0644UL);
    kv("open", fd >= 3 ? 1 : 0);
    kv("fal_neg", sys4(47UL, (u64)fd, 0UL, (u64)-1L, 16UL));
    kv("fal_len0", sys4(47UL, (u64)fd, 0UL, 0UL, 0UL));
    kv("fal_ok", sys4(47UL, (u64)fd, 0UL, 0UL, 64UL));
    kv("ftrunc", sys2(46UL, (u64)fd, 20UL));
    kv("fsync", sys1(82UL, (u64)fd));
    kv("cls", sys1(57UL, (u64)fd));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fs_fchmod_newfstatat",
        expected: Termination::Exited(0),
        expected_stdout: "open=1\nftrunc=0\nfchmod=0\nfchmodat=0\nnf_emp=1\ncls1=0\n",
        body: r#"
#define A64_O_RDWR    0x00002UL
#define A64_O_CREAT   0x00040UL
#define A64_O_TRUNC   0x00200UL
#define AT_EMPTY_PATH 0x01000UL

static u64 stwords[18]; /* 128-byte AArch64 struct stat + 16-byte canary */

static void probe_main(void) {
    /* SYS_openat = 56, SYS_ftruncate = 46, SYS_fchmod = 52, SYS_fchmodat = 53, SYS_newfstatat = 79 */
    i64 fd = sys4(56UL, (u64)-100L, (u64)"f1.bin", A64_O_CREAT | A64_O_RDWR | A64_O_TRUNC, 0644UL);
    kv("open", fd >= 3 ? 1 : 0);
    kv("ftrunc", sys2(46UL, (u64)fd, 20UL));
    kv("fchmod", sys2(52UL, (u64)fd, 0600UL));
    kv("fchmodat", sys3(53UL, (u64)-100L, (u64)"f1.bin", 0640UL));

    stwords[16] = 0x5a5a5a5a5a5a5a5aULL;
    stwords[17] = 0xa5a5a5a5a5a5a5a5ULL;
    i64 nf = sys4(79UL, (u64)fd, (u64)"", (u64)stwords, AT_EMPTY_PATH);
    const u8 *st = (const u8 *)stwords;
    u32 nf_mode = load_le32(st + 16);
    u64 nf_size = load_le64(st + 48);
    kv("nf_emp", (nf == 0 && (nf_mode & 0170000U) == 0100000U && (nf_mode & 07777U) == 0640U &&
                  nf_size == 20ULL &&
                  stwords[16] == 0x5a5a5a5a5a5a5a5aULL &&
                  stwords[17] == 0xa5a5a5a5a5a5a5a5ULL) ? 1 : 0);
    kv("cls1", sys1(57UL, (u64)fd));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fs_statx",
        expected: Termination::Exited(0),
        expected_stdout: "open=1\nftrunc=0\nfchmodat=0\nstx_fd=1\ncls1=0\nstx_res=-22\nstx_ok=0\nstx_chk=1\n",
        body: r#"
#define A64_O_RDWR    0x00002UL
#define A64_O_CREAT   0x00040UL
#define A64_O_TRUNC   0x00200UL
#define AT_EMPTY_PATH 0x01000UL

static u8 stx_buf[256];

static void probe_main(void) {
    /* SYS_openat = 56, SYS_ftruncate = 46, SYS_fchmodat = 53, SYS_statx = 291, SYS_close = 57 */
    i64 fd = sys4(56UL, (u64)-100L, (u64)"f1.bin", A64_O_CREAT | A64_O_RDWR | A64_O_TRUNC, 0644UL);
    kv("open", fd >= 3 ? 1 : 0);
    kv("ftrunc", sys2(46UL, (u64)fd, 20UL));
    kv("fchmodat", sys3(53UL, (u64)-100L, (u64)"f1.bin", 0640UL));

    /* SYS_statx = 291 (AT_EMPTY_PATH with empty string, portable across Linux 5.10..7.3) */
    i64 stx_fd_rc = sys5(291UL, (u64)fd, (u64)"", AT_EMPTY_PATH, 0x7ffUL, (u64)stx_buf);
    kv("stx_fd", (stx_fd_rc == 0 && load_le64(stx_buf + 40) == 20ULL) ? 1 : 0);
    kv("cls1", sys1(57UL, (u64)fd));

    kv("stx_res", sys5(291UL, (u64)-100L, (u64)"f1.bin", 0UL, 0x80000000UL, (u64)stx_buf));
    kv("stx_ok", sys5(291UL, (u64)-100L, (u64)"f1.bin", 0UL, 0x7ffUL, (u64)stx_buf));
    u16 stx_mode = load_le16(stx_buf + 28);
    u64 stx_size = load_le64(stx_buf + 40);
    kv("stx_chk", ((stx_mode & 0170000U) == 0100000U && (stx_mode & 07777U) == 0640U &&
                   stx_size == 20ULL) ? 1 : 0);

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fs_symlinkat_readlinkat",
        expected: Termination::Exited(0),
        expected_stdout: "cls1=0\nsym=0\nrl=6\nrl_eq=1\nul_lnk=0\n",
        body: r#"
#define A64_O_RDWR  0x00002UL
#define A64_O_CREAT 0x00040UL

static char lbuf[32];

static void probe_main(void) {
    /* SYS_openat = 56, SYS_close = 57, SYS_symlinkat = 36, SYS_readlinkat = 78, SYS_unlinkat = 35 */
    i64 fd1 = sys4(56UL, (u64)-100L, (u64)"f1.bin", A64_O_CREAT | A64_O_RDWR, 0644UL);
    kv("cls1", sys1(57UL, (u64)fd1));

    kv("sym", sys3(36UL, (u64)"f1.bin", (u64)-100L, (u64)"lnk"));
    i64 rl = sys4(78UL, (u64)-100L, (u64)"lnk", (u64)lbuf, 32UL);
    kv("rl", rl);
    kv("rl_eq", (rl == 6 && lbuf[0] == 'f' && lbuf[1] == '1' && lbuf[5] == 'n') ? 1 : 0);
    kv("ul_lnk", sys3(35UL, (u64)-100L, (u64)"lnk", 0UL));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fs_renameat_renameat2",
        expected: Termination::Exited(0),
        expected_stdout: "cls1=0\nren1=0\ncls3=0\nren2_ex=-17\nren2_bad=-22\n",
        body: r#"
#define A64_O_RDWR       0x00002UL
#define A64_O_CREAT      0x00040UL
#define RENAME_NOREPLACE 1UL
#define RENAME_EXCHANGE  2UL

static void probe_main(void) {
    /* SYS_openat = 56, SYS_close = 57, SYS_renameat = 38, SYS_renameat2 = 276 */
    i64 fd1 = sys4(56UL, (u64)-100L, (u64)"f1.bin", A64_O_CREAT | A64_O_RDWR, 0644UL);
    kv("cls1", sys1(57UL, (u64)fd1));
    kv("ren1", sys4(38UL, (u64)-100L, (u64)"f1.bin", (u64)-100L, (u64)"f2.bin"));
    i64 fd3 = sys4(56UL, (u64)-100L, (u64)"f3.bin", A64_O_CREAT | A64_O_RDWR, 0644UL);
    kv("cls3", sys1(57UL, (u64)fd3));
    kv("ren2_ex", sys5(276UL, (u64)-100L, (u64)"f2.bin", (u64)-100L, (u64)"f3.bin", RENAME_NOREPLACE));
    kv("ren2_bad", sys5(276UL, (u64)-100L, (u64)"f2.bin", (u64)-100L, (u64)"f3.bin",
                        RENAME_NOREPLACE | RENAME_EXCHANGE));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fs_getdents64",
        expected: Termination::Exited(0),
        expected_stdout: "mkdir=0\ncls1=0\nsym=0\ndents=1\n",
        body: r#"
#define A64_O_RDONLY    0x00000UL
#define A64_O_RDWR      0x00002UL
#define A64_O_CREAT     0x00040UL
#define A64_O_DIRECTORY 0x04000UL

static u8 dbuf[1024];

static int str_eq(const char *a, const char *b) {
    while (*a && *b) {
        if (*a != *b) return 0;
        a++; b++;
    }
    return *a == *b;
}

static void probe_main(void) {
    /* SYS_mkdirat = 34, SYS_openat = 56, SYS_symlinkat = 36, SYS_getdents64 = 61, SYS_close = 57 */
    kv("mkdir", sys3(34UL, (u64)-100L, (u64)"extdir", 0755UL));
    i64 fd1 = sys4(56UL, (u64)-100L, (u64)"extdir/f2.bin", A64_O_CREAT | A64_O_RDWR, 0644UL);
    kv("cls1", sys1(57UL, (u64)fd1));
    kv("sym", sys3(36UL, (u64)"f2.bin", (u64)-100L, (u64)"extdir/lnk"));

    i64 dfd = sys4(56UL, (u64)-100L, (u64)"extdir", A64_O_RDONLY | A64_O_DIRECTORY, 0UL);
    int seen_mask = 0;
    int total_ents = 0;
    for (;;) {
        i64 n = sys3(61UL, (u64)dfd, (u64)dbuf, (u64)sizeof(dbuf));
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
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fs_fchdir",
        expected: Termination::Exited(0),
        expected_stdout: "mkdir=0\nmksub=0\nfch1=0\nstx_sub=0\nfch2=0\n",
        body: r#"
#define A64_O_RDONLY    0x00000UL
#define A64_O_DIRECTORY 0x04000UL

static u8 stx_buf[256];

static void probe_main(void) {
    /* SYS_mkdirat = 34, SYS_openat = 56, SYS_fchdir = 50, SYS_statx = 291 */
    kv("mkdir", sys3(34UL, (u64)-100L, (u64)"extdir", 0755UL));
    kv("mksub", sys3(34UL, (u64)-100L, (u64)"extdir/sub", 0755UL));

    i64 orig_dfd = sys4(56UL, (u64)-100L, (u64)".", A64_O_RDONLY | A64_O_DIRECTORY, 0UL);
    i64 dfd = sys4(56UL, (u64)-100L, (u64)"extdir", A64_O_RDONLY | A64_O_DIRECTORY, 0UL);

    kv("fch1", sys1(50UL, (u64)dfd));
    kv("stx_sub", sys5(291UL, (u64)-100L, (u64)"sub", 0UL, 0x7ffUL, (u64)stx_buf));
    kv("fch2", sys1(50UL, (u64)orig_dfd));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fs_utimensat_and_umask",
        expected: Termination::Exited(0),
        expected_stdout: "cls=0\nut_omit=0\nut_bad=-22\num0=1\num1=63\num2=18\n",
        body: r#"
#define A64_O_RDWR  0x00002UL
#define A64_O_CREAT 0x00040UL
#define UTIME_OMIT  0x3ffffffeL

struct timespec_t {
    i64 tv_sec;
    i64 tv_nsec;
};

static void probe_main(void) {
    /* SYS_openat = 56, SYS_close = 57, SYS_utimensat = 88, SYS_umask = 166 */
    i64 fd = sys4(56UL, (u64)-100L, (u64)"f1.bin", A64_O_CREAT | A64_O_RDWR, 0644UL);
    kv("cls", sys1(57UL, (u64)fd));

    struct timespec_t ts_omit[2] = { { 0, UTIME_OMIT }, { 0, UTIME_OMIT } };
    struct timespec_t ts_bad[2] = { { 0, 1000000000L }, { 0, 0 } };
    kv("ut_omit", sys4(88UL, (u64)-100L, (u64)"no_such_utime", (u64)ts_omit, 0UL));
    kv("ut_bad", sys4(88UL, (u64)-100L, (u64)"f1.bin", (u64)ts_bad, 0UL));

    i64 u0 = sys1(166UL, 0077UL);
    kv("um0", (u0 >= 0 && (u0 & ~0777L) == 0) ? 1 : 0);
    kv("um1", sys1(166UL, 0022UL));
    kv("um2", sys1(166UL, 0022UL));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "fs_unlinkat_rmdir",
        expected: Termination::Exited(0),
        expected_stdout: "mkdir=0\ncls=0\nrmdir_ne=-39\nul1=0\nrmdir_ok=0\n",
        body: r#"
#define A64_O_RDWR   0x00002UL
#define A64_O_CREAT  0x00040UL
#define AT_REMOVEDIR 0x00200UL

static void probe_main(void) {
    /* SYS_mkdirat = 34, SYS_openat = 56, SYS_close = 57, SYS_unlinkat = 35 */
    kv("mkdir", sys3(34UL, (u64)-100L, (u64)"extdir", 0755UL));
    i64 fd = sys4(56UL, (u64)-100L, (u64)"extdir/f2.bin", A64_O_CREAT | A64_O_RDWR, 0644UL);
    kv("cls", sys1(57UL, (u64)fd));

    kv("rmdir_ne", sys3(35UL, (u64)-100L, (u64)"extdir", AT_REMOVEDIR));
    kv("ul1", sys3(35UL, (u64)-100L, (u64)"extdir/f2.bin", 0UL));
    kv("rmdir_ok", sys3(35UL, (u64)-100L, (u64)"extdir", AT_REMOVEDIR));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "net_socket_shutdown_recvfrom",
        expected: Termination::Exited(0),
        expected_stdout: "sock=1\nrecv_pre=-107\nshut_rd=-107\nrecv_post=0\nshut_bad=-22\ncls=0\n",
        body: r#"
#define AF_INET     2UL
#define SOCK_STREAM 1UL
#define SHUT_RD     0UL

static u8 rbuf[16];

static void probe_main(void) {
    /* SYS_socket = 198, SYS_recvfrom = 207, SYS_shutdown = 210, SYS_close = 57 */
    i64 s = sys3(198UL, AF_INET, SOCK_STREAM, 0UL);
    kv("sock", s >= 3 ? 1 : 0);
    kv("recv_pre", sys6(207UL, (u64)s, (u64)rbuf, 16UL, 0UL, 0UL, 0UL));
    kv("shut_rd", sys2(210UL, (u64)s, SHUT_RD));
    kv("recv_post", sys6(207UL, (u64)s, (u64)rbuf, 16UL, 0UL, 0UL, 0UL));
    kv("shut_bad", sys2(210UL, (u64)s, 99UL));
    kv("cls", sys1(57UL, (u64)s));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "net_socket_create_errors",
        expected: Termination::Exited(0),
        expected_stdout: "bad_base=-22\nbad_proto=-93\nbad_af=-97\n",
        body: r#"
#define AF_INET     2UL
#define SOCK_STREAM 1UL

static void probe_main(void) {
    /* SYS_socket = 198 */
    kv("bad_base", sys3(198UL, AF_INET, 12UL, 0UL));
    kv("bad_proto", sys3(198UL, AF_INET, SOCK_STREAM, 250UL));
    kv("bad_af", sys3(198UL, 99UL, SOCK_STREAM, 0UL));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
    Aarch64SyscallProbe {
        name: "net_socket_sockopts",
        expected: Termination::Exited(0),
        expected_stdout: "sock=1\nss_ok=0\nss_sm=-22\nss_lng=0\nss_lng_sm=-22\ngs_ok=0\ngs_val=1\ncls=0\n",
        body: r#"
#define AF_INET     2UL
#define SOCK_STREAM 1UL
#define SOL_SOCKET  1UL
#define SO_ERROR    4UL
#define SO_SNDBUF   7UL
#define SO_LINGER   13UL

static void probe_main(void) {
    /* SYS_socket = 198, SYS_setsockopt = 208, SYS_getsockopt = 209, SYS_close = 57 */
    i64 s = sys3(198UL, AF_INET, SOCK_STREAM, 0UL);
    kv("sock", s >= 3 ? 1 : 0);

    /* Note: QEMU linux-user treats optlen as unsigned and masks unknown high socket type bits;
       negative optlen / high-bit socket flags are tested natively in x86_syscall_diff.rs. */
    i32 sndbuf = 65536;
    kv("ss_ok", sys5(208UL, (u64)s, SOL_SOCKET, SO_SNDBUF, (u64)&sndbuf, 4UL));
    kv("ss_sm", sys5(208UL, (u64)s, SOL_SOCKET, SO_SNDBUF, (u64)&sndbuf, 2UL));
    i32 linger_pair[2] = { 0, 0 };
    kv("ss_lng", sys5(208UL, (u64)s, SOL_SOCKET, SO_LINGER, (u64)linger_pair, 8UL));
    kv("ss_lng_sm", sys5(208UL, (u64)s, SOL_SOCKET, SO_LINGER, (u64)linger_pair, 4UL));

    i32 err = -1;
    i32 elen = 4;
    kv("gs_ok", sys5(209UL, (u64)s, SOL_SOCKET, SO_ERROR, (u64)&err, (u64)&elen));
    kv("gs_val", (err == 0 && elen == 4) ? 1 : 0);
    kv("cls", sys1(57UL, (u64)s));

    flush_out();
    sys_exit_group(0);
}
"#,
    },
];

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
fn compile_aarch64_probe(clang: &Path, lld: &Path, c_path: &Path, elf_path: &Path) -> Result<()> {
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
/// Real-silicon QEMU CPU model used for AArch64 `SyscallDiff` runs (`neoverse-n2`: ARMv9.0-A with
/// 64-byte `DCZID_EL0` and `CTR_EL0` granules; QEMU's synthetic `-cpu max` sets `DCZID_EL0.BS=7`
/// [512B], which our runtime assumption checker rightly rejects).
const QEMU_AARCH64_SYSCALL_CPU: &str = "neoverse-n2";

pub fn run_aarch64_syscall_probes_qemu_only(
    repo_root: &Path,
    filter: Option<&str>,
) -> Result<Aarch64SyscallDiffResult> {
    crate::host_assumptions::enforce_host_assumptions_once(
        crate::host_assumptions::TargetArch::Arm64,
    )?;
    let (qemu_bin, _qemu_ver) = resolve_qemu_aarch64(repo_root)?;
    let (clang, lld) = discover_aarch64_clang_lld()?;
    let guest_probe = crate::host_assumptions::probe_qemu_aarch64_guest(
        &qemu_bin,
        &clang,
        &lld,
        Some(QEMU_AARCH64_SYSCALL_CPU),
    )?;
    eprintln!(
        "[cpu-profile] qemu-aarch64 (-cpu {QEMU_AARCH64_SYSCALL_CPU}) guest detected: {}",
        guest_probe.cpu_profile.summary()
    );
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
            .args(["-cpu", QEMU_AARCH64_SYSCALL_CPU])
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
    crate::host_assumptions::enforce_host_assumptions_once(
        crate::host_assumptions::TargetArch::Arm64,
    )?;
    let diff_eval_bin = ensure_diff_eval_bin(repo_root, diff_eval_override)?;
    let (qemu_bin, _qemu_ver) = resolve_qemu_aarch64(repo_root)?;
    let (clang, lld) = discover_aarch64_clang_lld()?;
    let guest_probe = crate::host_assumptions::probe_qemu_aarch64_guest(
        &qemu_bin,
        &clang,
        &lld,
        Some(QEMU_AARCH64_SYSCALL_CPU),
    )?;
    eprintln!(
        "[cpu-profile] qemu-aarch64 (-cpu {QEMU_AARCH64_SYSCALL_CPU}) guest detected: {}",
        guest_probe.cpu_profile.summary()
    );
    let cpu_profile_json = guest_probe.cpu_profile.to_lean_json().to_string();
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
            .args(["-cpu", QEMU_AARCH64_SYSCALL_CPU])
            .arg(&elf_path)
            .current_dir(&qemu_cwd)
            .env_clear()
            .output()
            .with_context(|| format!("run qemu-aarch64 on probe {}", probe.name))?;
        let qemu_term = process_termination(qemu_out.status);
        let qemu_stdout = String::from_utf8_lossy(&qemu_out.stdout).to_string();
        let qemu_stderr = String::from_utf8_lossy(&qemu_out.stderr).to_string();

        // 2. Run under Lean `diff_eval --run-elf` parameterized by the live detected CpuProfile.
        let lean_out = Command::new(&diff_eval_bin)
            .args(["--run-elf"])
            .arg(&elf_path)
            .args(["--max-steps", "50000", "--cpu-profile", &cpu_profile_json])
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
    fn test_aarch64_all_probes_qemu() {
        let repo_root = crate::default_repo_root();
        if let Err(err) = resolve_qemu_aarch64(&repo_root) {
            skip_probe(&format!("qemu-aarch64 unavailable: {err}"));
            return;
        }
        if let Err(err) = discover_aarch64_clang_lld() {
            skip_probe(&format!("AArch64 clang/ld.lld unavailable: {err}"));
            return;
        }
        let res = run_aarch64_syscall_probes_qemu_only(&repo_root, None)
            .expect("AArch64 all-probes QEMU execution");
        assert!(
            res.failures.is_empty(),
            "AArch64 QEMU probe failures ({}/{} passed):\n{}",
            res.passed,
            res.cases_run,
            res.failures.join("\n")
        );
        assert_eq!(res.cases_run, AARCH64_SYSCALL_PROBES.len());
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

    #[test]
    fn test_aarch64_mprotect_partial_rx_unsynced_icache_fails_closed() {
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
        let c_path = tmp.path().join("vm_wx_jit_partial_unsynced.c");
        let elf_path = tmp.path().join("vm_wx_jit_partial_unsynced.elf");
        let body = r#"
static void probe_main(void) {
    i64 p_raw = sys6(222UL, 0UL, 2UL * 4096UL, 3UL, 0x22UL, (u64)-1L, 0UL);
    volatile u32 *code = (volatile u32 *)(u64)p_raw;
    code[0] = 0x91000400U;
    code[1] = 0xd65f03c0U;
    (void)sys2(215UL, (u64)p_raw + 4096UL, 4096UL);
    /* Partial-range RW -> RX across [RW, HOLE]: freezes page 0, dirties its I-cache, returns -ENOMEM. */
    (void)sys3(226UL, (u64)p_raw, 2UL * 4096UL, 5UL);
    /* Intentionally skip DC CVAU / DSB ISH / IC IVAU / DSB ISH / ISB. */
    typedef u64 (*inc_fn)(u64);
    inc_fn f = (inc_fn)(u64)p_raw;
    kv("call1", (i64)f(41ULL));
    flush_out();
    sys_exit_group(0);
}
"#;
        fs::write(&c_path, format!("{PROBE_PRELUDE}\n{body}")).expect("write probe source");
        compile_aarch64_probe(&clang, &lld, &c_path, &elf_path)
            .expect("compile partial unsynced probe");

        let lean_out = Command::new(&diff_eval_bin)
            .args(["--run-elf"])
            .arg(&elf_path)
            .args(["--max-steps", "50000"])
            .output()
            .expect("invoke diff_eval --run-elf on partial unsynced probe");
        let lean_raw = String::from_utf8_lossy(&lean_out.stdout);
        assert!(
            !lean_out.status.success(),
            "expected partial-range unsynced W^X JIT fetch to fail closed, got exit 0:\n{lean_raw}"
        );
        assert!(
            lean_raw.contains("status: fault: unsynced I-cache"),
            "expected `status: fault: unsynced I-cache` in diff_eval output, got:\n{lean_raw}"
        );
    }

    #[test]
    fn test_aarch64_mprotect_partial_rx_synced_executes() {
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
        let c_path = tmp.path().join("vm_wx_jit_partial_synced.c");
        let elf_path = tmp.path().join("vm_wx_jit_partial_synced.elf");
        let body = r#"
static void probe_main(void) {
    i64 q = sys6(222UL, 0UL, 2UL * 4096UL, 3UL, 0x22UL, (u64)-1L, 0UL);
    kv("mmap2", (q > 0 && (q & 0xfffL) == 0) ? 1 : 0);
    volatile u32 *code = (volatile u32 *)(u64)q;
    code[0] = 0x91000400U; /* add x0, x0, #1 */
    code[1] = 0xd65f03c0U; /* ret */
    kv("unm1", sys2(215UL, (u64)q + 4096UL, 4096UL));
    kv("mp_rx_part", sys3(226UL, (u64)q, 2UL * 4096UL, 5UL));

    u64 ctr = 0;
    __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr));
    u64 dline = 4UL << ((ctr >> 16) & 0xfUL);
    u64 iline = 4UL << (ctr & 0xfUL);
    u64 start = (u64)q;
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

    kv("mp_rx_idem", sys3(226UL, (u64)q, 2UL * 4096UL, 5UL));
    typedef u64 (*inc_fn)(u64);
    inc_fn f = (inc_fn)(u64)q;
    kv("call1", (i64)f(41ULL));
    flush_out();
    sys_exit_group(0);
}
"#;
        fs::write(&c_path, format!("{PROBE_PRELUDE}\n{body}")).expect("write probe source");
        compile_aarch64_probe(&clang, &lld, &c_path, &elf_path)
            .expect("compile partial synced probe");

        let lean_out = Command::new(&diff_eval_bin)
            .args(["--run-elf"])
            .arg(&elf_path)
            .args(["--max-steps", "50000"])
            .output()
            .expect("invoke diff_eval --run-elf on partial synced probe");
        let lean_raw = String::from_utf8_lossy(&lean_out.stdout);
        assert!(
            lean_out.status.success(),
            "expected partial-range synced W^X JIT fetch to succeed, got failure:\n{lean_raw}"
        );
        assert!(
            lean_raw.contains("mp_rx_part=-12\nmp_rx_idem=-12\ncall1=42\n"),
            "unexpected stdout from partial synced probe:\n{lean_raw}"
        );
    }

    #[test]
    fn test_aarch64_munmap_frozen_ro_fails_closed() {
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
        let c_path = tmp.path().join("munmap_frozen_ro.c");
        let elf_path = tmp.path().join("munmap_frozen_ro.elf");
        let body = r#"
static void probe_main(void) {
    /* SYS_mmap = 222 (PROT_READ), SYS_munmap = 215 */
    i64 pro = sys6(222UL, 0UL, 4096UL, 1UL, 0x22UL, (u64)-1L, 0UL);
    kv("unm", sys2(215UL, (u64)pro, 4096UL));
    flush_out();
    sys_exit_group(0);
}
"#;
        fs::write(&c_path, format!("{PROBE_PRELUDE}\n{body}")).expect("write probe source");
        compile_aarch64_probe(&clang, &lld, &c_path, &elf_path).expect("compile frozen-ro probe");

        let lean_out = Command::new(&diff_eval_bin)
            .args(["--run-elf"])
            .arg(&elf_path)
            .args(["--max-steps", "50000"])
            .output()
            .expect("invoke diff_eval --run-elf on frozen-ro munmap probe");
        let lean_raw = String::from_utf8_lossy(&lean_out.stdout);
        assert!(
            !lean_out.status.success(),
            "expected munmap on frozen PROT_READ page to fail closed, got exit 0:\n{lean_raw}"
        );
        assert!(
            lean_raw.contains("status: exception: munmap on frozen memory"),
            "expected `status: exception: munmap on frozen memory` in diff_eval output, got:\n{lean_raw}"
        );
    }

    #[test]
    fn test_qemu_guest_probe_rejects_unsupported_max_zva_and_accepts_neoverse_n2() {
        let repo_root = crate::default_repo_root();
        let (qemu_bin, _) = match resolve_qemu_aarch64(&repo_root) {
            Ok(q) => q,
            Err(err) => {
                skip_probe(&format!("qemu-aarch64 unavailable: {err}"));
                return;
            }
        };
        let (clang, lld) = match discover_aarch64_clang_lld() {
            Ok(pair) => pair,
            Err(err) => {
                skip_probe(&format!("AArch64 clang/ld.lld unavailable: {err}"));
                return;
            }
        };

        let n2 = crate::host_assumptions::probe_qemu_aarch64_guest(
            &qemu_bin,
            &clang,
            &lld,
            Some(QEMU_AARCH64_SYSCALL_CPU),
        )
        .expect("qemu-aarch64 -cpu neoverse-n2 satisfies all Lean model assumptions");
        assert_eq!(n2.pagesz, 4096);
        assert_eq!(n2.clktck, 100);
        assert_eq!(n2.cpu_profile.zva_granule, 64);
        assert_eq!(n2.cpu_profile.cache_line, 64);
        assert!(n2.cpu_profile.lse && n2.cpu_profile.crc32 && n2.cpu_profile.sve && n2.cpu_profile.sve2);

        // QEMU `-cpu max` sets synthetic DCZID_EL0.BS=7 (512B ZVA) outside Lean's {64B, 128B}
        // CacheLineSize model; the runtime assumption checker must abort loudly on it.
        let max_err = crate::host_assumptions::probe_qemu_aarch64_guest(
            &qemu_bin,
            &clang,
            &lld,
            Some("max"),
        )
        .expect_err("qemu-aarch64 -cpu max (DCZID_EL0.BS=7) must be rejected loudly");
        let msg = format!("{max_err:#}");
        assert!(
            msg.contains("DCZID_EL0"),
            "expected DCZID_EL0 mismatch diagnostic for -cpu max, got:\n{msg}"
        );
    }
}
