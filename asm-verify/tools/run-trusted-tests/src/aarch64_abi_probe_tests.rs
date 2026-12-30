// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Cross-compiled AArch64 ABI constant, struct-layout, and live `svc #0` syscall probe executed
//! under `qemu-aarch64` and verified against Lean's `diff_eval --aarch64-abi-constants`
//! (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (validates every modeled AArch64 Linux syscall number, UAPI
//!   flag/constant, errno value, and `struct` ABI layout against `clang --target=aarch64-linux-musl`
//!   + the hermetic AArch64 `musl` sysroot + optional `third_party/linux-7.3` UAPI headers, plus
//!   live `svc #0` execution under `qemu-aarch64`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const PINNED_LLVM_VERSION: &str = "22.1.8";

fn non_empty_env(key: &str) -> Option<PathBuf> {
    std::env::var_os(key)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
}

fn skip_probe(msg: &str) {
    if std::env::var("REQUIRE_AARCH64_ABI_PROBE").as_deref() == Ok("1") {
        panic!("REQUIRE_AARCH64_ABI_PROBE=1 but {msg}");
    }
    eprintln!("skipping aarch64_abi_probe_tests: {msg}");
}

fn find_clang() -> Option<PathBuf> {
    if let Some(p) = non_empty_env("CLANG") {
        return Some(p);
    }
    if let Some(prefix) = non_empty_env("LLVM_PREFIX") {
        let p = prefix.join("bin").join("clang");
        if p.is_file() {
            return Some(p);
        }
    }
    if let Some(home) = non_empty_env("HOME") {
        let p = home
            .join(".local/opt")
            .join(format!("llvm-{PINNED_LLVM_VERSION}"))
            .join("bin/clang");
        if p.is_file() {
            return Some(p);
        }
    }
    let ok = Command::new("clang")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    ok.then(|| "clang".into())
}

fn find_ld_lld(clang: &Path) -> Option<PathBuf> {
    if let Some(p) = non_empty_env("LD_LLD").or_else(|| non_empty_env("LLD")) {
        return Some(p);
    }
    if let Some(parent) = clang.parent().filter(|p| !p.as_os_str().is_empty()) {
        let p = parent.join("ld.lld");
        if p.is_file() {
            return Some(p);
        }
    }
    if let Some(prefix) = non_empty_env("LLVM_PREFIX") {
        let p = prefix.join("bin").join("ld.lld");
        if p.is_file() {
            return Some(p);
        }
    }
    if let Some(home) = non_empty_env("HOME") {
        let p = home
            .join(".local/opt")
            .join(format!("llvm-{PINNED_LLVM_VERSION}"))
            .join("bin/ld.lld");
        if p.is_file() {
            return Some(p);
        }
    }
    let ok = Command::new("ld.lld")
        .arg("--version")
        .output()
        .is_ok_and(|o| o.status.success());
    ok.then(|| "ld.lld".into())
}

fn find_musl_sysroot() -> Option<PathBuf> {
    let sysroot = non_empty_env("AARCH64_MUSL_SYSROOT").or_else(|| {
        non_empty_env("HOME").map(|h| {
            h.join(".local/opt")
                .join(format!("aarch64-musl-sysroot-{PINNED_LLVM_VERSION}"))
        })
    })?;
    if !sysroot.join("include/stdio.h").is_file() || !sysroot.join("include/sys/syscall.h").is_file()
    {
        return None;
    }
    Some(sysroot)
}

const AARCH64_ABI_PROBE_C: &str = r#"
#define _GNU_SOURCE
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <poll.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <time.h>

#ifdef HAVE_LINUX_UAPI
#include <linux/compiler.h>
#include <linux/fs.h>
#include <linux/openat2.h>
#endif

/* Compile-time AArch64 ABI struct layout assertions (musl + Linux UAPI). */
_Static_assert(sizeof(struct statx) == 256, "statx size");
_Static_assert(offsetof(struct statx, stx_mask) == 0, "statx.stx_mask");
_Static_assert(offsetof(struct statx, stx_blksize) == 4, "statx.stx_blksize");
_Static_assert(offsetof(struct statx, stx_attributes) == 8, "statx.stx_attributes");
_Static_assert(offsetof(struct statx, stx_nlink) == 16, "statx.stx_nlink");
_Static_assert(offsetof(struct statx, stx_uid) == 20, "statx.stx_uid");
_Static_assert(offsetof(struct statx, stx_gid) == 24, "statx.stx_gid");
_Static_assert(offsetof(struct statx, stx_mode) == 28, "statx.stx_mode");
_Static_assert(offsetof(struct statx, stx_ino) == 32, "statx.stx_ino");
_Static_assert(offsetof(struct statx, stx_size) == 40, "statx.stx_size");
_Static_assert(offsetof(struct statx, stx_blocks) == 48, "statx.stx_blocks");

_Static_assert(sizeof(struct sockaddr_in) == 16, "sockaddr_in size");
_Static_assert(offsetof(struct sockaddr_in, sin_family) == 0, "sockaddr_in.sin_family");
_Static_assert(offsetof(struct sockaddr_in, sin_port) == 2, "sockaddr_in.sin_port");
_Static_assert(offsetof(struct sockaddr_in, sin_addr) == 4, "sockaddr_in.sin_addr");

_Static_assert(sizeof(struct linger) == 8, "linger size");
_Static_assert(offsetof(struct linger, l_onoff) == 0, "linger.l_onoff");
_Static_assert(offsetof(struct linger, l_linger) == 4, "linger.l_linger");

_Static_assert(__NR_setsockopt == 208, "__NR_setsockopt");
_Static_assert(EDESTADDRREQ == 89, "EDESTADDRREQ");
_Static_assert(SHUT_RD == 0, "SHUT_RD");
_Static_assert(SHUT_WR == 1, "SHUT_WR");
_Static_assert(SHUT_RDWR == 2, "SHUT_RDWR");
_Static_assert(SO_BROADCAST == 6, "SO_BROADCAST");
_Static_assert(SO_SNDBUF == 7, "SO_SNDBUF");
_Static_assert(SO_RCVBUF == 8, "SO_RCVBUF");
_Static_assert(SO_LINGER == 13, "SO_LINGER");

_Static_assert(sizeof(struct timespec) == 16, "timespec size");
_Static_assert(offsetof(struct timespec, tv_sec) == 0, "timespec.tv_sec");
_Static_assert(offsetof(struct timespec, tv_nsec) == 8, "timespec.tv_nsec");

_Static_assert(sizeof(struct pollfd) == 8, "pollfd size");
_Static_assert(offsetof(struct pollfd, fd) == 0, "pollfd.fd");
_Static_assert(offsetof(struct pollfd, events) == 4, "pollfd.events");
_Static_assert(offsetof(struct pollfd, revents) == 6, "pollfd.revents");

_Static_assert(offsetof(struct dirent, d_ino) == 0, "dirent.d_ino");
_Static_assert(offsetof(struct dirent, d_off) == 8, "dirent.d_off");
_Static_assert(offsetof(struct dirent, d_reclen) == 16, "dirent.d_reclen");
_Static_assert(offsetof(struct dirent, d_type) == 18, "dirent.d_type");
_Static_assert(offsetof(struct dirent, d_name) == 19, "dirent.d_name");

#ifdef HAVE_LINUX_UAPI
_Static_assert(sizeof(struct open_how) == 24, "open_how size");
_Static_assert(offsetof(struct open_how, flags) == 0, "open_how.flags");
_Static_assert(offsetof(struct open_how, mode) == 8, "open_how.mode");
_Static_assert(offsetof(struct open_how, resolve) == 16, "open_how.resolve");
#endif

static inline long raw_syscall6(long nr, long a0, long a1, long a2, long a3, long a4, long a5) {
    register long x8 __asm__("x8") = nr;
    register long x0 __asm__("x0") = a0;
    register long x1 __asm__("x1") = a1;
    register long x2 __asm__("x2") = a2;
    register long x3 __asm__("x3") = a3;
    register long x4 __asm__("x4") = a4;
    register long x5 __asm__("x5") = a5;
    __asm__ volatile("svc #0"
                     : "+r"(x0)
                     : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5)
                     : "memory");
    return x0;
}

static char out_buf[16384];
static size_t out_len = 0;

static void flush_out(void) {
    size_t off = 0;
    while (off < out_len) {
        long n = raw_syscall6(__NR_write, 1, (long)(out_buf + off), (long)(out_len - off), 0, 0, 0);
        if (n <= 0) {
            raw_syscall6(__NR_exit_group, 2, 0, 0, 0, 0, 0);
        }
        off += (size_t)n;
    }
    out_len = 0;
}

static void put_char(char c) {
    if (out_len == sizeof(out_buf)) {
        flush_out();
    }
    out_buf[out_len++] = c;
}

static void put_str(const char *s) {
    while (*s != '\0') {
        put_char(*s++);
    }
}

static void put_u64(uint64_t v) {
    char digits[32];
    size_t n = 0;
    if (v == 0) {
        put_char('0');
        return;
    }
    while (v > 0) {
        digits[n++] = (char)('0' + (v % 10));
        v /= 10;
    }
    while (n > 0) {
        put_char(digits[--n]);
    }
}

static void emit_kv(const char *key, uint64_t val) {
    put_str(key);
    put_char('=');
    put_u64(val);
    put_char('\n');
}

__attribute__((noreturn)) void _start(void) {
    /* Modeled Linux AArch64 syscall numbers. */
    emit_kv("SYS_BRK", (uint64_t)__NR_brk);
    emit_kv("SYS_CLOCK_GETTIME", (uint64_t)__NR_clock_gettime);
    emit_kv("SYS_CLOSE", (uint64_t)__NR_close);
    emit_kv("SYS_CONNECT", (uint64_t)__NR_connect);
    emit_kv("SYS_EXIT", (uint64_t)__NR_exit);
    emit_kv("SYS_EXIT_GROUP", (uint64_t)__NR_exit_group);
    emit_kv("SYS_FALLOCATE", (uint64_t)__NR_fallocate);
    emit_kv("SYS_FCHDIR", (uint64_t)__NR_fchdir);
    emit_kv("SYS_FCHMOD", (uint64_t)__NR_fchmod);
    emit_kv("SYS_FCHMODAT", (uint64_t)__NR_fchmodat);
    emit_kv("SYS_FCNTL", (uint64_t)__NR_fcntl);
    emit_kv("SYS_FSTAT", (uint64_t)__NR_fstat);
    emit_kv("SYS_FSYNC", (uint64_t)__NR_fsync);
    emit_kv("SYS_FTRUNCATE", (uint64_t)__NR_ftruncate);
    emit_kv("SYS_FUTEX", (uint64_t)__NR_futex);
    emit_kv("SYS_GETDENTS64", (uint64_t)__NR_getdents64);
    emit_kv("SYS_GETPID", (uint64_t)__NR_getpid);
    emit_kv("SYS_GETRANDOM", (uint64_t)__NR_getrandom);
    emit_kv("SYS_GETSOCKOPT", (uint64_t)__NR_getsockopt);
    emit_kv("SYS_GETTID", (uint64_t)__NR_gettid);
    emit_kv("SYS_IOCTL", (uint64_t)__NR_ioctl);
    emit_kv("SYS_LSEEK", (uint64_t)__NR_lseek);
    emit_kv("SYS_MADVISE", (uint64_t)__NR_madvise);
    emit_kv("SYS_MKDIRAT", (uint64_t)__NR_mkdirat);
    emit_kv("SYS_MMAP", (uint64_t)__NR_mmap);
    emit_kv("SYS_MPROTECT", (uint64_t)__NR_mprotect);
    emit_kv("SYS_MREMAP", (uint64_t)__NR_mremap);
    emit_kv("SYS_MUNMAP", (uint64_t)__NR_munmap);
    emit_kv("SYS_OPENAT", (uint64_t)__NR_openat);
    emit_kv("SYS_OPENAT2", (uint64_t)__NR_openat2);
    emit_kv("SYS_PPOLL", (uint64_t)__NR_ppoll);
    emit_kv("SYS_PREAD64", (uint64_t)__NR_pread64);
    emit_kv("SYS_PWRITE64", (uint64_t)__NR_pwrite64);
    emit_kv("SYS_READ", (uint64_t)__NR_read);
    emit_kv("SYS_READLINKAT", (uint64_t)__NR_readlinkat);
    emit_kv("SYS_READV", (uint64_t)__NR_readv);
    emit_kv("SYS_RECVFROM", (uint64_t)__NR_recvfrom);
    emit_kv("SYS_RENAMEAT2", (uint64_t)__NR_renameat2);
    emit_kv("SYS_RT_SIGACTION", (uint64_t)__NR_rt_sigaction);
    emit_kv("SYS_RT_SIGPROCMASK", (uint64_t)__NR_rt_sigprocmask);
    emit_kv("SYS_SCHED_GETAFFINITY", (uint64_t)__NR_sched_getaffinity);
    emit_kv("SYS_SENDTO", (uint64_t)__NR_sendto);
    emit_kv("SYS_SET_TID_ADDRESS", (uint64_t)__NR_set_tid_address);
    emit_kv("SYS_SETSOCKOPT", (uint64_t)__NR_setsockopt);
    emit_kv("SYS_SHUTDOWN", (uint64_t)__NR_shutdown);
    emit_kv("SYS_SIGALTSTACK", (uint64_t)__NR_sigaltstack);
    emit_kv("SYS_SOCKET", (uint64_t)__NR_socket);
    emit_kv("SYS_STATX", (uint64_t)__NR_statx);
    emit_kv("SYS_SYMLINKAT", (uint64_t)__NR_symlinkat);
    emit_kv("SYS_TGKILL", (uint64_t)__NR_tgkill);
    emit_kv("SYS_TKILL", (uint64_t)__NR_tkill);
    emit_kv("SYS_UMASK", (uint64_t)__NR_umask);
    emit_kv("SYS_UNLINKAT", (uint64_t)__NR_unlinkat);
    emit_kv("SYS_UTIMENSAT", (uint64_t)__NR_utimensat);
    emit_kv("SYS_WRITE", (uint64_t)__NR_write);
    emit_kv("SYS_WRITEV", (uint64_t)__NR_writev);

    /* Musl-provided AArch64 UAPI flags and constants. */
    emit_kv("O_PATH", (uint32_t)O_PATH);
    emit_kv("O_DIRECTORY", (uint32_t)O_DIRECTORY);
    emit_kv("O_NOFOLLOW", (uint32_t)O_NOFOLLOW);
    emit_kv("O_CLOEXEC", (uint32_t)O_CLOEXEC);
    emit_kv("O_NONBLOCK", (uint32_t)O_NONBLOCK);
    emit_kv("AT_FDCWD", (uint32_t)AT_FDCWD);
    emit_kv("AT_SYMLINK_NOFOLLOW", (uint32_t)AT_SYMLINK_NOFOLLOW);
    emit_kv("AT_REMOVEDIR", (uint32_t)AT_REMOVEDIR);
    emit_kv("AT_EMPTY_PATH", (uint32_t)AT_EMPTY_PATH);
    emit_kv("STATX_BASIC_STATS", (uint32_t)STATX_BASIC_STATS);
    emit_kv("DT_DIR", (uint32_t)DT_DIR);
    emit_kv("DT_REG", (uint32_t)DT_REG);
    emit_kv("DT_LNK", (uint32_t)DT_LNK);
    emit_kv("UTIME_NOW", (uint32_t)UTIME_NOW);
    emit_kv("UTIME_OMIT", (uint32_t)UTIME_OMIT);
    emit_kv("POLLIN", (uint32_t)POLLIN);
    emit_kv("POLLOUT", (uint32_t)POLLOUT);
    emit_kv("POLLERR", (uint32_t)POLLERR);
    emit_kv("POLLHUP", (uint32_t)POLLHUP);
    emit_kv("POLLNVAL", (uint32_t)POLLNVAL);
    emit_kv("AF_UNIX", (uint32_t)AF_UNIX);
    emit_kv("AF_INET", (uint32_t)AF_INET);
    emit_kv("SOCK_STREAM", (uint32_t)SOCK_STREAM);
    emit_kv("SOCK_DGRAM", (uint32_t)SOCK_DGRAM);
    emit_kv("SOCK_SEQPACKET", (uint32_t)SOCK_SEQPACKET);
    emit_kv("SOL_SOCKET", (uint32_t)SOL_SOCKET);
    emit_kv("SO_ERROR", (uint32_t)SO_ERROR);
    emit_kv("SO_BROADCAST", (uint32_t)SO_BROADCAST);
    emit_kv("SO_SNDBUF", (uint32_t)SO_SNDBUF);
    emit_kv("SO_RCVBUF", (uint32_t)SO_RCVBUF);
    emit_kv("SO_LINGER", (uint32_t)SO_LINGER);
    emit_kv("SHUT_RD", (uint32_t)SHUT_RD);
    emit_kv("SHUT_WR", (uint32_t)SHUT_WR);
    emit_kv("SHUT_RDWR", (uint32_t)SHUT_RDWR);
    emit_kv("MSG_TRUNC", (uint32_t)MSG_TRUNC);
    emit_kv("MSG_DONTWAIT", (uint32_t)MSG_DONTWAIT);
    emit_kv("MSG_NOSIGNAL", (uint32_t)MSG_NOSIGNAL);

#ifdef HAVE_LINUX_UAPI
    /* Linux kernel UAPI constants (`third_party/linux-7.3`). */
    emit_kv("RESOLVE_NO_MAGICLINKS", (uint64_t)RESOLVE_NO_MAGICLINKS);
    emit_kv("RESOLVE_NO_SYMLINKS", (uint64_t)RESOLVE_NO_SYMLINKS);
    emit_kv("RESOLVE_BENEATH", (uint64_t)RESOLVE_BENEATH);
    emit_kv("RESOLVE_IN_ROOT", (uint64_t)RESOLVE_IN_ROOT);
    emit_kv("RENAME_NOREPLACE", (uint32_t)RENAME_NOREPLACE);
#endif

    /* All 51 modeled Linux AArch64 errnos. */
    emit_kv("EPERM", (uint32_t)EPERM);
    emit_kv("ENOENT", (uint32_t)ENOENT);
    emit_kv("ESRCH", (uint32_t)ESRCH);
    emit_kv("EINTR", (uint32_t)EINTR);
    emit_kv("ENXIO", (uint32_t)ENXIO);
    emit_kv("E2BIG", (uint32_t)E2BIG);
    emit_kv("EBADF", (uint32_t)EBADF);
    emit_kv("EAGAIN", (uint32_t)EAGAIN);
    emit_kv("ENOMEM", (uint32_t)ENOMEM);
    emit_kv("EACCES", (uint32_t)EACCES);
    emit_kv("EFAULT", (uint32_t)EFAULT);
    emit_kv("EBUSY", (uint32_t)EBUSY);
    emit_kv("EEXIST", (uint32_t)EEXIST);
    emit_kv("EXDEV", (uint32_t)EXDEV);
    emit_kv("ENODEV", (uint32_t)ENODEV);
    emit_kv("ENOTDIR", (uint32_t)ENOTDIR);
    emit_kv("EISDIR", (uint32_t)EISDIR);
    emit_kv("EINVAL", (uint32_t)EINVAL);
    emit_kv("EMFILE", (uint32_t)EMFILE);
    emit_kv("ENOTTY", (uint32_t)ENOTTY);
    emit_kv("EFBIG", (uint32_t)EFBIG);
    emit_kv("ESPIPE", (uint32_t)ESPIPE);
    emit_kv("EPIPE", (uint32_t)EPIPE);
    emit_kv("ENAMETOOLONG", (uint32_t)ENAMETOOLONG);
    emit_kv("ENOTEMPTY", (uint32_t)ENOTEMPTY);
    emit_kv("ELOOP", (uint32_t)ELOOP);
    emit_kv("ENONET", (uint32_t)ENONET);
    emit_kv("EPROTO", (uint32_t)EPROTO);
    emit_kv("ENOTSOCK", (uint32_t)ENOTSOCK);
    emit_kv("EDESTADDRREQ", (uint32_t)EDESTADDRREQ);
    emit_kv("EMSGSIZE", (uint32_t)EMSGSIZE);
    emit_kv("EPROTOTYPE", (uint32_t)EPROTOTYPE);
    emit_kv("ENOPROTOOPT", (uint32_t)ENOPROTOOPT);
    emit_kv("EPROTONOSUPPORT", (uint32_t)EPROTONOSUPPORT);
    emit_kv("ESOCKTNOSUPPORT", (uint32_t)ESOCKTNOSUPPORT);
    emit_kv("EOPNOTSUPP", (uint32_t)EOPNOTSUPP);
    emit_kv("EAFNOSUPPORT", (uint32_t)EAFNOSUPPORT);
    emit_kv("EADDRINUSE", (uint32_t)EADDRINUSE);
    emit_kv("EADDRNOTAVAIL", (uint32_t)EADDRNOTAVAIL);
    emit_kv("ENETDOWN", (uint32_t)ENETDOWN);
    emit_kv("ENETUNREACH", (uint32_t)ENETUNREACH);
    emit_kv("ECONNABORTED", (uint32_t)ECONNABORTED);
    emit_kv("ECONNRESET", (uint32_t)ECONNRESET);
    emit_kv("ENOBUFS", (uint32_t)ENOBUFS);
    emit_kv("EISCONN", (uint32_t)EISCONN);
    emit_kv("ENOTCONN", (uint32_t)ENOTCONN);
    emit_kv("ETIMEDOUT", (uint32_t)ETIMEDOUT);
    emit_kv("ECONNREFUSED", (uint32_t)ECONNREFUSED);
    emit_kv("EHOSTDOWN", (uint32_t)EHOSTDOWN);
    emit_kv("EHOSTUNREACH", (uint32_t)EHOSTUNREACH);
    emit_kv("EALREADY", (uint32_t)EALREADY);
    emit_kv("EINPROGRESS", (uint32_t)EINPROGRESS);

    /* Live `svc #0` syscall round-trip probes under `qemu-aarch64`. */
    put_str("---PROBE---\n");
    long sock_fd = raw_syscall6(__NR_socket, AF_INET, SOCK_DGRAM | SOCK_CLOEXEC, 0, 0, 0, 0);
    int opt_one = 1;
    struct linger linger_off = { 0, 0 };
    long setsockopt_bc_rc = (sock_fd >= 0)
        ? raw_syscall6(__NR_setsockopt, sock_fd, SOL_SOCKET, SO_BROADCAST, (long)&opt_one, (long)sizeof(opt_one), 0)
        : -1;
    long setsockopt_lg_rc = (sock_fd >= 0)
        ? raw_syscall6(__NR_setsockopt, sock_fd, SOL_SOCKET, SO_LINGER, (long)&linger_off, (long)sizeof(linger_off), 0)
        : -1;
    long close_rc = (sock_fd >= 0) ? raw_syscall6(__NR_close, sock_fd, 0, 0, 0, 0, 0) : -1;
    long umask_orig = raw_syscall6(__NR_umask, 01777, 0, 0, 0, 0, 0);
    long umask_after_1777 = raw_syscall6(__NR_umask, 0077, 0, 0, 0, 0, 0);
    long umask_after_077 = raw_syscall6(__NR_umask, umask_orig, 0, 0, 0, 0, 0);

    emit_kv("PROBE_SOCK_OK", (sock_fd >= 3) ? 1 : 0);
    emit_kv("PROBE_SETSOCKOPT_OK", (setsockopt_bc_rc == 0 && setsockopt_lg_rc == 0) ? 1 : 0);
    emit_kv("PROBE_CLOSE_OK", (close_rc == 0) ? 1 : 0);
    emit_kv("PROBE_UMASK_1", (umask_after_1777 >= 0) ? (uint64_t)umask_after_1777 : 999999);
    emit_kv("PROBE_UMASK_2", (umask_after_077 >= 0) ? (uint64_t)umask_after_077 : 999999);

    flush_out();
    raw_syscall6(__NR_exit_group, 0, 0, 0, 0, 0, 0);
    __builtin_unreachable();
}
"#;

/// Standalone compile-only layout verification directly against `third_party/linux-7.3`'s
/// `<linux/stat.h>` (kept separate from `<sys/stat.h>` to avoid `struct statx` redefinition).
const LINUX_UAPI_STATX_CHECK_C: &str = r#"
#include <stddef.h>
#include <linux/stat.h>

_Static_assert(sizeof(struct statx) == 256, "uapi statx size");
_Static_assert(offsetof(struct statx, stx_mask) == 0, "uapi statx.stx_mask");
_Static_assert(offsetof(struct statx, stx_blksize) == 4, "uapi statx.stx_blksize");
_Static_assert(offsetof(struct statx, stx_attributes) == 8, "uapi statx.stx_attributes");
_Static_assert(offsetof(struct statx, stx_nlink) == 16, "uapi statx.stx_nlink");
_Static_assert(offsetof(struct statx, stx_uid) == 20, "uapi statx.stx_uid");
_Static_assert(offsetof(struct statx, stx_gid) == 24, "uapi statx.stx_gid");
_Static_assert(offsetof(struct statx, stx_mode) == 28, "uapi statx.stx_mode");
_Static_assert(offsetof(struct statx, stx_ino) == 32, "uapi statx.stx_ino");
_Static_assert(offsetof(struct statx, stx_size) == 40, "uapi statx.stx_size");
_Static_assert(offsetof(struct statx, stx_blocks) == 48, "uapi statx.stx_blocks");
_Static_assert(STATX_BASIC_STATS == 0x7ffU, "uapi STATX_BASIC_STATS");
"#;

fn write_linux_uapi_shims(shim_dir: &Path) {
    let asm_dir = shim_dir.join("asm");
    let linux_dir = shim_dir.join("linux");
    fs::create_dir_all(&asm_dir).expect("create uapi shim asm/");
    fs::create_dir_all(&linux_dir).expect("create uapi shim linux/");
    fs::write(asm_dir.join("types.h"), "#include <asm-generic/types.h>\n").expect("write asm/types.h");
    fs::write(asm_dir.join("ioctl.h"), "#include <asm-generic/ioctl.h>\n").expect("write asm/ioctl.h");
    fs::write(asm_dir.join("swab.h"), "#include <asm-generic/swab.h>\n").expect("write asm/swab.h");
    fs::write(
        linux_dir.join("compiler.h"),
        "#ifndef __user\n#define __user\n#endif\n#ifndef __force\n#define __force\n#endif\n",
    )
    .expect("write linux/compiler.h");
}

fn parse_kv_lines(text: &str, label: &str) -> BTreeMap<String, u64> {
    let mut map = BTreeMap::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let (k, v) = trimmed
            .split_once('=')
            .unwrap_or_else(|| panic!("{label}: malformed KEY=VAL line: {trimmed:?}"));
        let parsed = v
            .parse::<u64>()
            .unwrap_or_else(|e| panic!("{label}: non-u64 value for {k:?} ({v:?}): {e}"));
        let prev = map.insert(k.to_owned(), parsed);
        assert!(
            prev.is_none(),
            "{label}: duplicate key {k:?}"
        );
    }
    map
}

fn load_lean_aarch64_abi_constants(repo_root: &Path) -> BTreeMap<String, u64> {
    let diff_eval = crate::ensure_diff_eval_bin(repo_root, None).expect("ensure `diff_eval` binary");
    let out = Command::new(&diff_eval)
        .arg("--aarch64-abi-constants")
        .output()
        .expect("execute `diff_eval --aarch64-abi-constants`");
    assert!(
        out.status.success(),
        "diff_eval --aarch64-abi-constants failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).expect("utf8 stdout from diff_eval");
    let map = parse_kv_lines(&stdout, "diff_eval --aarch64-abi-constants");
    assert!(
        !map.is_empty(),
        "diff_eval --aarch64-abi-constants returned no entries"
    );
    map
}

/// Compiles a freestanding AArch64 C probe with `clang` + `ld.lld` against the hermetic AArch64
/// `musl` sysroot (and `third_party/linux-7.3` UAPI headers when present), runs it under
/// `qemu-aarch64`, verifies every emitted `KEY=VAL` against `diff_eval --aarch64-abi-constants`,
/// validates AArch64 struct `sizeof`/`offsetof` invariants, and executes live `svc #0`
/// `socket`/`close`/`umask` calls under `qemu-aarch64`.
#[test]
fn aarch64_abi_constants_and_layouts_match_qemu_probe() {
    crate::host_assumptions::assert_host_linux_assumptions_once();
    let repo_root = crate::default_repo_root();
    let (qemu_bin, _qemu_ver) = match crate::process_e2e::qemu::resolve_qemu_aarch64(&repo_root) {
        Ok(q) => q,
        Err(err) => {
            skip_probe(&format!("qemu-aarch64 unavailable: {err}"));
            return;
        }
    };
    let Some(clang) = find_clang() else {
        skip_probe("clang not found");
        return;
    };
    let Some(lld) = find_ld_lld(&clang) else {
        skip_probe("ld.lld not found");
        return;
    };
    let Some(sysroot) = find_musl_sysroot() else {
        skip_probe("aarch64 musl sysroot not found");
        return;
    };

    let tmp = tempfile::tempdir().expect("create tempdir");
    let src_path = tmp.path().join("abi_probe.c");
    let bin_path = tmp.path().join("abi_probe.elf");
    fs::write(&src_path, AARCH64_ABI_PROBE_C).expect("write abi_probe.c");

    let uapi_arch = repo_root.join("third_party/linux-7.3/arch/arm64/include/uapi");
    let uapi_inc = repo_root.join("third_party/linux-7.3/include/uapi");
    let have_linux_uapi = uapi_arch.is_dir() && uapi_inc.is_dir();
    let shim_dir = tmp.path().join("uapi_shim");
    if have_linux_uapi {
        write_linux_uapi_shims(&shim_dir);
    }

    let mut cmd = Command::new(&clang);
    cmd.args([
        "--target=aarch64-linux-musl",
        "-ffreestanding",
        "-fno-builtin",
        "-nostdlib",
        "-static",
        "-fno-pie",
        "-O2",
    ]);
    if lld.parent().is_some_and(|p| !p.as_os_str().is_empty()) {
        cmd.arg(format!("--ld-path={}", lld.display()));
    } else {
        cmd.arg("-fuse-ld=lld");
    }
    cmd.arg("-isystem").arg(sysroot.join("include"));
    if have_linux_uapi {
        cmd.args(["-DHAVE_LINUX_UAPI=1", "-D__EXPORTED_HEADERS__=1"]);
        cmd.arg("-I").arg(&uapi_arch);
        cmd.arg("-I").arg(&uapi_inc);
        cmd.arg("-I").arg(&shim_dir);
    }
    cmd.arg(&src_path).arg("-o").arg(&bin_path);

    let build_out = cmd.output().expect("invoke clang for AArch64 ABI probe");
    assert!(
        build_out.status.success(),
        "clang failed compiling AArch64 ABI probe:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );

    if have_linux_uapi {
        let statx_src = tmp.path().join("uapi_statx_check.c");
        fs::write(&statx_src, LINUX_UAPI_STATX_CHECK_C).expect("write uapi_statx_check.c");
        let statx_out = Command::new(&clang)
            .args([
                "--target=aarch64-linux-musl",
                "-ffreestanding",
                "-fsyntax-only",
                "-D__EXPORTED_HEADERS__=1",
            ])
            .arg("-isystem")
            .arg(sysroot.join("include"))
            .arg("-I")
            .arg(&uapi_arch)
            .arg("-I")
            .arg(&uapi_inc)
            .arg("-I")
            .arg(&shim_dir)
            .arg(&statx_src)
            .output()
            .expect("invoke clang for linux/stat.h layout check");
        assert!(
            statx_out.status.success(),
            "clang failed validating third_party/linux-7.3 <linux/stat.h> layout:\n{}",
            String::from_utf8_lossy(&statx_out.stderr)
        );
    }

    let run_out = Command::new(&qemu_bin)
        .arg(&bin_path)
        .output()
        .expect("execute AArch64 ABI probe under qemu-aarch64");
    assert!(
        run_out.status.success(),
        "qemu-aarch64 failed running AArch64 ABI probe ({}):\nstdout:\n{}\nstderr:\n{}",
        run_out.status,
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );

    let stdout = String::from_utf8(run_out.stdout).expect("utf8 stdout from qemu-aarch64 probe");
    let (consts_part, probe_part) = stdout
        .split_once("---PROBE---\n")
        .unwrap_or_else(|| panic!("missing ---PROBE--- marker in probe output:\n{stdout}"));
    let probe_consts = parse_kv_lines(consts_part, "qemu-aarch64 ABI probe constants");
    let live_probes = parse_kv_lines(probe_part, "qemu-aarch64 live svc #0 probes");
    let lean_consts = load_lean_aarch64_abi_constants(&repo_root);

    let mut mismatches = Vec::new();
    for (k, &probe_val) in &probe_consts {
        match lean_consts.get(k) {
            Some(&lean_val) if lean_val == probe_val => {}
            Some(&lean_val) => mismatches.push(format!(
                "{k}: qemu-aarch64 probe={probe_val}, Lean diff_eval={lean_val}"
            )),
            None => mismatches.push(format!(
                "{k}: emitted by qemu-aarch64 probe ({probe_val}) but missing from Lean diff_eval"
            )),
        }
    }
    if have_linux_uapi {
        for (k, &lean_val) in &lean_consts {
            if !probe_consts.contains_key(k) {
                mismatches.push(format!(
                    "{k}: present in Lean diff_eval ({lean_val}) but not emitted by qemu-aarch64 probe"
                ));
            }
        }
    }
    assert!(
        mismatches.is_empty(),
        "AArch64 ABI constant mismatches ({}):\n{}",
        mismatches.len(),
        mismatches.join("\n")
    );

    assert_eq!(probe_consts.get("SYS_SETSOCKOPT"), Some(&208));
    assert_eq!(probe_consts.get("EDESTADDRREQ"), Some(&89));
    assert_eq!(probe_consts.get("SHUT_RD"), Some(&0));
    assert_eq!(probe_consts.get("SHUT_WR"), Some(&1));
    assert_eq!(probe_consts.get("SHUT_RDWR"), Some(&2));
    assert_eq!(probe_consts.get("SO_BROADCAST"), Some(&6));
    assert_eq!(probe_consts.get("SO_SNDBUF"), Some(&7));
    assert_eq!(probe_consts.get("SO_RCVBUF"), Some(&8));
    assert_eq!(probe_consts.get("SO_LINGER"), Some(&13));

    assert_eq!(
        live_probes.get("PROBE_SOCK_OK"),
        Some(&1),
        "live svc #0 socket(AF_INET, SOCK_DGRAM|SOCK_CLOEXEC, 0) failed under qemu-aarch64"
    );
    assert_eq!(
        live_probes.get("PROBE_SETSOCKOPT_OK"),
        Some(&1),
        "live svc #0 setsockopt(SO_BROADCAST/SO_LINGER) failed under qemu-aarch64"
    );
    assert_eq!(
        live_probes.get("PROBE_CLOSE_OK"),
        Some(&1),
        "live svc #0 close(sock_fd) failed under qemu-aarch64"
    );
    assert_eq!(
        live_probes.get("PROBE_UMASK_1"),
        Some(&0o777),
        "live svc #0 umask(0o1777) -> umask(0o077) did not return masked 0o777 (511)"
    );
    assert_eq!(
        live_probes.get("PROBE_UMASK_2"),
        Some(&0o077),
        "live svc #0 umask(0o077) -> umask(orig) did not return 0o077 (63)"
    );
}
