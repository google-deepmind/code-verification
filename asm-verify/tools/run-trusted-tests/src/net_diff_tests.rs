// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Live-kernel differential validation of Linux networking and I/O multiplexing `SVC #0`
//! syscalls (`socket`, `connect`, `sendto`, `recvfrom`, `setsockopt`, `getsockopt`, `shutdown`,
//! `ppoll`) plus opaque-content relational FS syscalls (`pread64`, `readlinkat`) (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (validates the Linux AArch64 socket/poll syscall semantics and
//!   relational checkers in `Arm64/Trusted/Syscalls/` and `Arm64/Testing/Harness/SyscallRelCheck.lean`
//!   against the live host Linux kernel via `diff_eval --net-diff-trace` and
//!   `diff_eval --check-nondet-syscalls`).

use std::ffi::{CStr, c_void};
use std::io::{Read, Write};
use std::mem::{offset_of, size_of};
use std::net::{TcpListener, UdpSocket};
use std::os::unix::fs::symlink;
use std::os::unix::io::AsRawFd;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::ptr::{null, null_mut};
use std::time::Duration;

// Host Linux syscall numbers (x86-64 vs AArch64).
#[cfg(target_arch = "x86_64")]
const HOST_NR_CLOSE: i64 = 3;
#[cfg(target_arch = "x86_64")]
const HOST_NR_LSEEK: i64 = 8;
#[cfg(target_arch = "x86_64")]
const HOST_NR_PREAD64: i64 = 17;
#[cfg(target_arch = "x86_64")]
const HOST_NR_SOCKET: i64 = 41;
#[cfg(target_arch = "x86_64")]
const HOST_NR_CONNECT: i64 = 42;
#[cfg(target_arch = "x86_64")]
const HOST_NR_SENDTO: i64 = 44;
#[cfg(target_arch = "x86_64")]
const HOST_NR_RECVFROM: i64 = 45;
#[cfg(target_arch = "x86_64")]
const HOST_NR_SHUTDOWN: i64 = 48;
#[cfg(target_arch = "x86_64")]
const HOST_NR_SOCKETPAIR: i64 = 53;
#[cfg(target_arch = "x86_64")]
const HOST_NR_SETSOCKOPT: i64 = 54;
#[cfg(target_arch = "x86_64")]
const HOST_NR_GETSOCKOPT: i64 = 55;
#[cfg(target_arch = "x86_64")]
const HOST_NR_FSYNC: i64 = 74;
#[cfg(target_arch = "x86_64")]
const HOST_NR_OPENAT: i64 = 257;
#[cfg(target_arch = "x86_64")]
const HOST_NR_UNLINKAT: i64 = 263;
#[cfg(target_arch = "x86_64")]
const HOST_NR_READLINKAT: i64 = 267;
#[cfg(target_arch = "x86_64")]
const HOST_NR_PPOLL: i64 = 271;

#[cfg(target_arch = "aarch64")]
const HOST_NR_UNLINKAT: i64 = 35;
#[cfg(target_arch = "aarch64")]
const HOST_NR_OPENAT: i64 = 56;
#[cfg(target_arch = "aarch64")]
const HOST_NR_CLOSE: i64 = 57;
#[cfg(target_arch = "aarch64")]
const HOST_NR_LSEEK: i64 = 62;
#[cfg(target_arch = "aarch64")]
const HOST_NR_PREAD64: i64 = 67;
#[cfg(target_arch = "aarch64")]
const HOST_NR_PPOLL: i64 = 73;
#[cfg(target_arch = "aarch64")]
const HOST_NR_READLINKAT: i64 = 78;
#[cfg(target_arch = "aarch64")]
const HOST_NR_FSYNC: i64 = 82;
#[cfg(target_arch = "aarch64")]
const HOST_NR_SOCKET: i64 = 198;
#[cfg(target_arch = "aarch64")]
const HOST_NR_SOCKETPAIR: i64 = 199;
#[cfg(target_arch = "aarch64")]
const HOST_NR_CONNECT: i64 = 203;
#[cfg(target_arch = "aarch64")]
const HOST_NR_SENDTO: i64 = 206;
#[cfg(target_arch = "aarch64")]
const HOST_NR_RECVFROM: i64 = 207;
#[cfg(target_arch = "aarch64")]
const HOST_NR_SETSOCKOPT: i64 = 208;
#[cfg(target_arch = "aarch64")]
const HOST_NR_GETSOCKOPT: i64 = 209;
#[cfg(target_arch = "aarch64")]
const HOST_NR_SHUTDOWN: i64 = 210;

// AArch64 open/socket flag constants (used in Lean traces).
const AARCH64_O_CREAT: u64 = 0x40;
const AARCH64_O_NONBLOCK: u64 = 0x800;
const AARCH64_O_CLOEXEC: u64 = 0x80000;

// Host Linux open/socket flag constants.
const HOST_O_RDWR: u64 = 2;
const HOST_O_CREAT: u64 = 0x40;
const HOST_O_NONBLOCK: u64 = 0x800;
const HOST_O_CLOEXEC: u64 = 0x80000;
#[cfg(target_arch = "x86_64")]
const HOST_O_DIRECTORY: u64 = 0x10000;
#[cfg(target_arch = "aarch64")]
const HOST_O_DIRECTORY: u64 = 0x4000;

// Linux UAPI socket and poll constants (identical on x86-64 and AArch64).
const AF_UNIX: u64 = 1;
const AF_INET: u64 = 2;
const SOCK_STREAM: u64 = 1;
const SOCK_DGRAM: u64 = 2;
const SOCK_SEQPACKET: u64 = 5;
const SOL_SOCKET: u64 = 1;
const SO_ERROR: u64 = 4;
const SO_BROADCAST: u64 = 6;
const SO_SNDBUF: u64 = 7;
const SO_RCVBUF: u64 = 8;
const SO_LINGER: u64 = 13;
const MSG_TRUNC: u64 = 0x20;
const MSG_DONTWAIT: u64 = 0x40;
const MSG_NOSIGNAL: u64 = 0x4000;
const POLLIN: u16 = 0x0001;
const POLLPRI: u16 = 0x0002;
const POLLOUT: u16 = 0x0004;
const EINTR: i32 = 4;

unsafe extern "C" {
    fn __errno_location() -> *mut i32;
    fn syscall(num: i64, ...) -> i64;
    fn mmap(
        addr: *mut c_void,
        len: usize,
        prot: i32,
        flags: i32,
        fd: i32,
        off: i64,
    ) -> *mut c_void;
    fn mprotect(addr: *mut c_void, len: usize, prot: i32) -> i32;
    fn munmap(addr: *mut c_void, len: usize) -> i32;
    fn pipe2(fds: *mut i32, flags: i32) -> i32;
    fn fork() -> i32;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn close(fd: i32) -> i32;
    #[link_name = "read"]
    fn host_read(fd: i32, buf: *mut c_void, count: usize) -> isize;
    #[link_name = "write"]
    fn host_write(fd: i32, buf: *const c_void, count: usize) -> isize;
    fn sysconf(name: i32) -> i64;
    fn _exit(status: i32) -> !;
}

/// Canonical 16-byte Linux `struct sockaddr_in` UAPI layout (`include/uapi/linux/in.h`).
#[repr(C)]
#[derive(Clone, Copy)]
struct LinuxSockaddrIn {
    sin_family: u16,
    sin_port: u16,
    sin_addr: u32,
    sin_zero: [u8; 8],
}

const _: () = assert!(size_of::<LinuxSockaddrIn>() == 16);
const _: () = assert!(offset_of!(LinuxSockaddrIn, sin_family) == 0);
const _: () = assert!(offset_of!(LinuxSockaddrIn, sin_port) == 2);
const _: () = assert!(offset_of!(LinuxSockaddrIn, sin_addr) == 4);

/// Linux `struct linger` UAPI layout (`include/linux/socket.h`).
#[repr(C)]
#[derive(Clone, Copy)]
struct LinuxLinger {
    l_onoff: i32,
    l_linger: i32,
}

const _: () = assert!(size_of::<LinuxLinger>() == 8);
const _: () = assert!(offset_of!(LinuxLinger, l_onoff) == 0);
const _: () = assert!(offset_of!(LinuxLinger, l_linger) == 4);

/// Linux `struct pollfd` UAPI layout (`include/uapi/asm-generic/poll.h`).
#[repr(C)]
#[derive(Clone, Copy)]
struct LinuxPollFd {
    fd: i32,
    events: i16,
    revents: i16,
}

const _: () = assert!(size_of::<LinuxPollFd>() == 8);
const _: () = assert!(offset_of!(LinuxPollFd, fd) == 0);
const _: () = assert!(offset_of!(LinuxPollFd, events) == 4);
const _: () = assert!(offset_of!(LinuxPollFd, revents) == 6);

/// Linux 64-bit `struct timespec` UAPI layout.
#[repr(C)]
#[derive(Clone, Copy)]
struct LinuxTimespec {
    tv_sec: i64,
    tv_nsec: i64,
}

const _: () = assert!(size_of::<LinuxTimespec>() == 16);
const _: () = assert!(offset_of!(LinuxTimespec, tv_sec) == 0);
const _: () = assert!(offset_of!(LinuxTimespec, tv_nsec) == 8);

impl LinuxSockaddrIn {
    fn new(sin_family: u16, port_host: u16, ip: [u8; 4]) -> Self {
        Self {
            sin_family,
            sin_port: port_host.to_be(),
            sin_addr: u32::from_ne_bytes(ip),
            sin_zero: [0u8; 8],
        }
    }

    fn loopback(port_host: u16) -> Self {
        Self::new(AF_INET as u16, port_host, [127, 0, 0, 1])
    }

    fn to_bytes(self) -> [u8; 16] {
        // SAFETY: `LinuxSockaddrIn` is a `#[repr(C)]` plain-old-data struct of size 16 with
        // no padding bytes.
        unsafe { core::mem::transmute::<Self, [u8; 16]>(self) }
    }
}

/// Translate AArch64 `socket` / `openat` flag bits (`O_NONBLOCK`, `O_CLOEXEC`, `O_CREAT`)
/// into the host Linux architecture's flag values.
fn aarch64_flags_to_host(flags: u64) -> u64 {
    let mut out = flags & !(AARCH64_O_NONBLOCK | AARCH64_O_CLOEXEC | AARCH64_O_CREAT);
    if (flags & AARCH64_O_NONBLOCK) != 0 {
        out |= HOST_O_NONBLOCK;
    }
    if (flags & AARCH64_O_CLOEXEC) != 0 {
        out |= HOST_O_CLOEXEC;
    }
    if (flags & AARCH64_O_CREAT) != 0 {
        out |= HOST_O_CREAT;
    }
    out
}

fn lean_diff_eval_bin() -> PathBuf {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .expect("locate repo root");
    crate::ensure_diff_eval_bin(repo_root, None).expect("ensure `diff_eval` binary")
}

/// Run `diff_eval <flag>` and parse its comma-separated integer output.
fn lean_trace(flag: &str) -> Vec<i128> {
    let out = Command::new(lean_diff_eval_bin())
        .arg(flag)
        .output()
        .unwrap_or_else(|e| panic!("execute `diff_eval {flag}`: {e}"));
    assert!(
        out.status.success(),
        "diff_eval {flag} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).expect("utf8 stdout from diff_eval");
    stdout
        .trim()
        .split(',')
        .map(|s| s.parse::<i128>().expect("parse integer from Lean trace"))
        .collect()
}

fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn pollfd_bytes(fd: i32, events: u16, revents: u16) -> [u8; 8] {
    let mut out = [0u8; 8];
    out[0..4].copy_from_slice(&fd.to_le_bytes());
    out[4..6].copy_from_slice(&events.to_le_bytes());
    out[6..8].copy_from_slice(&revents.to_le_bytes());
    out
}

fn timespec_bytes(tv_sec: i64, tv_nsec: i64) -> [u8; 16] {
    let mut out = [0u8; 16];
    out[0..8].copy_from_slice(&tv_sec.to_le_bytes());
    out[8..16].copy_from_slice(&tv_nsec.to_le_bytes());
    out
}

#[inline]
unsafe fn raw_ret_i128(r: i64) -> i128 {
    // SAFETY: `__errno_location()` returns the thread-local errno pointer.
    unsafe {
        if r < 0 {
            -(*__errno_location() as i128)
        } else {
            r as i128
        }
    }
}

#[inline]
fn ok_fd_val(r: i128) -> i128 {
    if r < 0 { r } else { 1 }
}

/// Validates the 65-value deterministic networking and `ppoll` syscall trace (`socket`,
/// `getsockopt`, `connect`, `sendto`, `recvfrom`, `shutdown`, `ppoll`, `lseek`, `fsync`,
/// `close`) against the live host Linux kernel and compares step-by-step with Lean's
/// `execSyscallDefault` evaluator (`diff_eval --net-diff-trace`, `dumpNetDiffTrace`).
///
/// The kernel probe runs in a single-threaded `fork`ed child process so `close(sTcp)` twice
/// cannot race with sibling test threads reusing the freed file descriptor slot.
#[test]
fn net_syscall_trace_matches_linux_kernel() {
    crate::host_assumptions::assert_host_linux_assumptions_once();
    const PROT_NONE: i32 = 0;
    const PROT_RW: i32 = 3;
    const MAP_PRIVATE_ANON: i32 = 0x22;
    const SC_PAGESIZE: i32 = 30;
    const NUM_RESULTS: usize = 65;
    const RESULT_BYTES: usize = NUM_RESULTS * size_of::<i128>();

    // SAFETY: `sysconf(_SC_PAGESIZE)` has no preconditions.
    let page = unsafe { sysconf(SC_PAGESIZE) } as usize;
    assert!(page >= 0x1000, "unexpected host page size {page}");

    let tmp = tempfile::tempdir().expect("create tempdir");
    let dir_c = std::ffi::CString::new(tmp.path().as_os_str().as_encoded_bytes())
        .expect("tempdir path contains NUL");
    // SAFETY: Opens the temporary directory with `O_RDONLY | O_DIRECTORY | O_CLOEXEC`.
    let dir_fd = unsafe {
        syscall(
            HOST_NR_OPENAT,
            -100i64,
            dir_c.as_ptr(),
            HOST_O_DIRECTORY | HOST_O_CLOEXEC,
            0u64,
        )
    };
    assert!(dir_fd >= 0, "open tempdir failed: {dir_fd}");
    let dir_fd = dir_fd as i32;

    let tcp_sock_flags = aarch64_flags_to_host(SOCK_STREAM | AARCH64_O_CLOEXEC | AARCH64_O_NONBLOCK);
    let unix_sock_flags = aarch64_flags_to_host(SOCK_STREAM | AARCH64_O_CLOEXEC);
    let open_reg_flags = aarch64_flags_to_host(HOST_O_RDWR | AARCH64_O_CREAT);

    let kernel_vals: Vec<i128> = unsafe {
        let mut pipe_fds = [-1i32; 2];
        assert_eq!(
            pipe2(pipe_fds.as_mut_ptr(), HOST_O_CLOEXEC as i32),
            0,
            "pipe2 failed"
        );
        let pid = fork();
        if pid < 0 {
            let err = *__errno_location();
            close(pipe_fds[0]);
            close(pipe_fds[1]);
            close(dir_fd);
            panic!("fork failed with errno {err}");
        }
        if pid == 0 {
            close(pipe_fds[0]);

            // Map 2 pages: page 0 is RW scratch, page 1 is a `PROT_NONE` guard page (`guard_va`).
            let base = mmap(null_mut(), 2 * page, PROT_RW, MAP_PRIVATE_ANON, -1, 0);
            if base as isize == -1 {
                _exit(10);
            }
            let guard_va = (base as *mut u8).add(page).cast::<c_void>();
            if mprotect(guard_va, page, PROT_NONE) != 0 {
                _exit(11);
            }

            let sa_valid = LinuxSockaddrIn::loopback(80);
            let sa_bad_fam = LinuxSockaddrIn::new(99, 80, [127, 0, 0, 1]);
            let sa_port0 = LinuxSockaddrIn::loopback(0);
            let data_ptr = (base as *mut u8).add(0x0c0);
            core::ptr::copy_nonoverlapping(b"ping".as_ptr(), data_ptr, 4);
            let mut opt_val: u32 = 0xdead_beef;
            let mut opt_len4: i32 = 4;
            let mut opt_len_neg: i32 = -1;
            let ts_zero = LinuxTimespec {
                tv_sec: 0,
                tv_nsec: 0,
            };
            let ts_neg_sec = LinuxTimespec {
                tv_sec: -1,
                tv_nsec: 0,
            };
            let ts_bad_nsec = LinuxTimespec {
                tv_sec: 0,
                tv_nsec: 1_000_000_000,
            };
            let sig_mask_buf: u64 = 0;
            let mut poll_neg = LinuxPollFd {
                fd: -1,
                events: POLLIN as i16,
                revents: 0x55,
            };
            let mut poll_std = LinuxPollFd {
                fd: 1,
                events: 0,
                revents: 0x55,
            };
            let reg_name: &CStr = c"net_reg";

            // Steps 1-3: socket creation.
            let s_tcp = raw_ret_i128(syscall(HOST_NR_SOCKET, AF_INET, tcp_sock_flags, 0u64));
            let s_udp = raw_ret_i128(syscall(HOST_NR_SOCKET, AF_INET, SOCK_DGRAM, 0u64));
            let s_unix = raw_ret_i128(syscall(HOST_NR_SOCKET, AF_UNIX, unix_sock_flags, 0u64));

            // Step 4: socket error paths.
            let s4a = raw_ret_i128(syscall(HOST_NR_SOCKET, 0u64, SOCK_STREAM, 0u64));
            let s4b = raw_ret_i128(syscall(HOST_NR_SOCKET, 99u64, SOCK_STREAM, 0u64));
            let s4c = raw_ret_i128(syscall(HOST_NR_SOCKET, AF_INET, 7u64, 0u64));
            let s4d = raw_ret_i128(syscall(HOST_NR_SOCKET, AF_INET, SOCK_STREAM, 17u64));
            let s4e = raw_ret_i128(syscall(HOST_NR_SOCKET, AF_INET, SOCK_STREAM | 0x100, 0u64));

            // Step 5: open regular file for `-ENOTSOCK` checks.
            let f_reg = raw_ret_i128(syscall(
                HOST_NR_OPENAT,
                dir_fd as i64,
                reg_name.as_ptr(),
                open_reg_flags,
                0o644u64,
            ));

            // Step 6: `getsockopt` deterministic checks.
            let s6a = raw_ret_i128(syscall(
                HOST_NR_GETSOCKOPT,
                -1i64,
                SOL_SOCKET,
                SO_ERROR,
                &mut opt_val as *mut u32,
                &mut opt_len4 as *mut i32,
            ));
            let s6b = raw_ret_i128(syscall(
                HOST_NR_GETSOCKOPT,
                f_reg as i64,
                SOL_SOCKET,
                SO_ERROR,
                &mut opt_val as *mut u32,
                &mut opt_len4 as *mut i32,
            ));
            let s6c = raw_ret_i128(syscall(
                HOST_NR_GETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_ERROR,
                &mut opt_val as *mut u32,
                guard_va,
            ));
            let s6d = raw_ret_i128(syscall(
                HOST_NR_GETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_ERROR,
                &mut opt_val as *mut u32,
                &mut opt_len_neg as *mut i32,
            ));
            let s6e = raw_ret_i128(syscall(
                HOST_NR_GETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_ERROR,
                guard_va,
                &mut opt_len4 as *mut i32,
            ));
            let s6f = raw_ret_i128(syscall(
                HOST_NR_GETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_ERROR,
                &mut opt_val as *mut u32,
                &mut opt_len4 as *mut i32,
            ));
            let so_err_val = opt_val as i128;
            let so_err_len = (opt_len4 as u32) as i128;

            // Step 7: `connect` deterministic error paths.
            let s7a = raw_ret_i128(syscall(
                HOST_NR_CONNECT,
                -1i64,
                &sa_valid as *const LinuxSockaddrIn,
                16i64,
            ));
            let s7b = raw_ret_i128(syscall(
                HOST_NR_CONNECT,
                f_reg as i64,
                &sa_valid as *const LinuxSockaddrIn,
                16i64,
            ));
            let s7c = raw_ret_i128(syscall(
                HOST_NR_CONNECT,
                s_tcp as i64,
                &sa_valid as *const LinuxSockaddrIn,
                -1i64,
            ));
            let s7d = raw_ret_i128(syscall(
                HOST_NR_CONNECT,
                s_tcp as i64,
                &sa_valid as *const LinuxSockaddrIn,
                129i64,
            ));
            let s7e = raw_ret_i128(syscall(HOST_NR_CONNECT, s_tcp as i64, guard_va, 16i64));
            let s7f = raw_ret_i128(syscall(
                HOST_NR_CONNECT,
                s_tcp as i64,
                &sa_valid as *const LinuxSockaddrIn,
                4i64,
            ));
            let s7g = raw_ret_i128(syscall(
                HOST_NR_CONNECT,
                s_tcp as i64,
                &sa_bad_fam as *const LinuxSockaddrIn,
                16i64,
            ));

            // Step 8: `sendto` deterministic error paths.
            let s8a = raw_ret_i128(syscall(
                HOST_NR_SENDTO,
                -1i64,
                data_ptr,
                4usize,
                0u64,
                null::<c_void>(),
                0i64,
            ));
            let s8b = raw_ret_i128(syscall(
                HOST_NR_SENDTO,
                f_reg as i64,
                data_ptr,
                4usize,
                0u64,
                null::<c_void>(),
                0i64,
            ));
            let s8c = raw_ret_i128(syscall(
                HOST_NR_SENDTO,
                s_tcp as i64,
                data_ptr,
                4usize,
                MSG_NOSIGNAL,
                null::<c_void>(),
                0i64,
            ));
            let s8d = raw_ret_i128(syscall(
                HOST_NR_SENDTO,
                s_udp as i64,
                data_ptr,
                4usize,
                0u64,
                null::<c_void>(),
                0i64,
            ));
            let s8e = raw_ret_i128(syscall(
                HOST_NR_SENDTO,
                s_udp as i64,
                data_ptr,
                65536usize,
                0u64,
                null::<c_void>(),
                0i64,
            ));
            let s8f = raw_ret_i128(syscall(
                HOST_NR_SENDTO,
                s_udp as i64,
                data_ptr,
                4usize,
                0u64,
                guard_va,
                16i64,
            ));
            let s8g = raw_ret_i128(syscall(
                HOST_NR_SENDTO,
                s_udp as i64,
                data_ptr,
                4usize,
                0u64,
                &sa_valid as *const LinuxSockaddrIn,
                129i64,
            ));
            let s8h = raw_ret_i128(syscall(
                HOST_NR_SENDTO,
                s_udp as i64,
                data_ptr,
                4usize,
                0u64,
                &sa_valid as *const LinuxSockaddrIn,
                4i64,
            ));
            let s8i = raw_ret_i128(syscall(
                HOST_NR_SENDTO,
                s_udp as i64,
                data_ptr,
                4usize,
                0u64,
                &sa_port0 as *const LinuxSockaddrIn,
                16i64,
            ));

            // Step 9: `recvfrom` deterministic error paths.
            let s9a = raw_ret_i128(syscall(
                HOST_NR_RECVFROM,
                -1i64,
                data_ptr,
                4usize,
                0u64,
                null_mut::<c_void>(),
                null_mut::<c_void>(),
            ));
            let s9b = raw_ret_i128(syscall(
                HOST_NR_RECVFROM,
                f_reg as i64,
                data_ptr,
                4usize,
                0u64,
                null_mut::<c_void>(),
                null_mut::<c_void>(),
            ));
            let s9c = raw_ret_i128(syscall(
                HOST_NR_RECVFROM,
                s_tcp as i64,
                data_ptr,
                4usize,
                0u64,
                null_mut::<c_void>(),
                null_mut::<c_void>(),
            ));
            let s9d = raw_ret_i128(syscall(
                HOST_NR_RECVFROM,
                -1i64,
                0x8000_0000_0000_0000u64,
                4usize,
                0u64,
                null_mut::<c_void>(),
                null_mut::<c_void>(),
            ));

            // Step 10: `shutdown` deterministic paths.
            let s10a = raw_ret_i128(syscall(HOST_NR_SHUTDOWN, -1i64, 0i64));
            let s10b = raw_ret_i128(syscall(HOST_NR_SHUTDOWN, f_reg as i64, 0i64));
            let s10c = raw_ret_i128(syscall(HOST_NR_SHUTDOWN, s_tcp as i64, 3i64));
            let s10d = raw_ret_i128(syscall(HOST_NR_SHUTDOWN, s_tcp as i64, 2i64));
            let s10e = raw_ret_i128(syscall(HOST_NR_SHUTDOWN, s_udp as i64, 2i64));
            let s10f = raw_ret_i128(syscall(HOST_NR_SHUTDOWN, s_unix as i64, 2i64));

            // Step 11: `ppoll` deterministic paths.
            let s11a = raw_ret_i128(syscall(
                HOST_NR_PPOLL,
                &mut poll_neg as *mut LinuxPollFd,
                0u64,
                &ts_zero as *const LinuxTimespec,
                null::<c_void>(),
                0u64,
            ));
            let s11b = raw_ret_i128(syscall(
                HOST_NR_PPOLL,
                &mut poll_neg as *mut LinuxPollFd,
                1u64,
                &ts_neg_sec as *const LinuxTimespec,
                null::<c_void>(),
                0u64,
            ));
            let s11c = raw_ret_i128(syscall(
                HOST_NR_PPOLL,
                &mut poll_neg as *mut LinuxPollFd,
                1u64,
                &ts_bad_nsec as *const LinuxTimespec,
                null::<c_void>(),
                0u64,
            ));
            let s11d = raw_ret_i128(syscall(
                HOST_NR_PPOLL,
                &mut poll_neg as *mut LinuxPollFd,
                1u64,
                guard_va,
                null::<c_void>(),
                0u64,
            ));
            let s11e = raw_ret_i128(syscall(
                HOST_NR_PPOLL,
                &mut poll_neg as *mut LinuxPollFd,
                1u64,
                &ts_zero as *const LinuxTimespec,
                &sig_mask_buf as *const u64,
                4u64,
            ));
            let s11f = raw_ret_i128(syscall(
                HOST_NR_PPOLL,
                &mut poll_neg as *mut LinuxPollFd,
                1u64,
                &ts_zero as *const LinuxTimespec,
                guard_va,
                8u64,
            ));
            let s11g = raw_ret_i128(syscall(
                HOST_NR_PPOLL,
                &mut poll_neg as *mut LinuxPollFd,
                0xffff_ffffu64,
                &ts_zero as *const LinuxTimespec,
                null::<c_void>(),
                0u64,
            ));
            let s11h = raw_ret_i128(syscall(
                HOST_NR_PPOLL,
                guard_va,
                1u64,
                &ts_zero as *const LinuxTimespec,
                null::<c_void>(),
                0u64,
            ));
            let s11i = raw_ret_i128(syscall(
                HOST_NR_PPOLL,
                &mut poll_neg as *mut LinuxPollFd,
                1u64,
                &ts_zero as *const LinuxTimespec,
                null::<c_void>(),
                0u64,
            ));
            let poll_neg_rev = (poll_neg.revents as u16) as i128;
            let s11j = raw_ret_i128(syscall(
                HOST_NR_PPOLL,
                &mut poll_std as *mut LinuxPollFd,
                1u64,
                &ts_zero as *const LinuxTimespec,
                null::<c_void>(),
                0u64,
            ));
            let poll_std_rev = (poll_std.revents as u16) as i128;

            // Step 12: `lseek`, `fsync`, `close`, `unlinkat`, `munmap`.
            let s12a = raw_ret_i128(syscall(HOST_NR_LSEEK, s_tcp as i64, 0i64, 1i64));
            let s12b = raw_ret_i128(syscall(HOST_NR_LSEEK, s_udp as i64, 0i64, 0i64));
            let s12c = raw_ret_i128(syscall(HOST_NR_FSYNC, s_tcp as i64));
            let s12d = raw_ret_i128(syscall(HOST_NR_CLOSE, s_tcp as i64));
            let s12e = raw_ret_i128(syscall(HOST_NR_CLOSE, s_tcp as i64));
            let s12f = raw_ret_i128(syscall(HOST_NR_CLOSE, s_udp as i64));
            let s12g = raw_ret_i128(syscall(HOST_NR_CLOSE, s_unix as i64));
            let s12h = raw_ret_i128(syscall(HOST_NR_CLOSE, f_reg as i64));
            let s12i = raw_ret_i128(syscall(
                HOST_NR_UNLINKAT,
                dir_fd as i64,
                reg_name.as_ptr(),
                0i64,
            ));
            let s12j = raw_ret_i128(munmap(base, 2 * page) as i64);

            close(dir_fd);

            let results: [i128; NUM_RESULTS] = [
                ok_fd_val(s_tcp),
                ok_fd_val(s_udp),
                ok_fd_val(s_unix),
                s4a,
                s4b,
                s4c,
                s4d,
                s4e,
                ok_fd_val(f_reg),
                s6a,
                s6b,
                s6c,
                s6d,
                s6e,
                s6f,
                so_err_val,
                so_err_len,
                s7a,
                s7b,
                s7c,
                s7d,
                s7e,
                s7f,
                s7g,
                s8a,
                s8b,
                s8c,
                s8d,
                s8e,
                s8f,
                s8g,
                s8h,
                s8i,
                s9a,
                s9b,
                s9c,
                s9d,
                s10a,
                s10b,
                s10c,
                s10d,
                s10e,
                s10f,
                s11a,
                s11b,
                s11c,
                s11d,
                s11e,
                s11f,
                s11g,
                s11h,
                s11i,
                poll_neg_rev,
                s11j,
                poll_std_rev,
                s12a,
                s12b,
                s12c,
                s12d,
                s12e,
                s12f,
                s12g,
                s12h,
                s12i,
                s12j,
            ];

            let mut buf = [0u8; RESULT_BYTES];
            for (chunk, &val) in buf.chunks_exact_mut(size_of::<i128>()).zip(&results) {
                chunk.copy_from_slice(&val.to_ne_bytes());
            }
            let mut written = 0usize;
            while written < buf.len() {
                let n = host_write(
                    pipe_fds[1],
                    buf.as_ptr().add(written).cast::<c_void>(),
                    buf.len() - written,
                );
                if n < 0 {
                    if *__errno_location() == EINTR {
                        continue;
                    }
                    _exit(12);
                }
                if n == 0 {
                    _exit(13);
                }
                written += n as usize;
            }
            close(pipe_fds[1]);
            _exit(0);
        }

        close(pipe_fds[1]);
        close(dir_fd);

        let mut buf = [0u8; RESULT_BYTES];
        let mut got = 0usize;
        while got < buf.len() {
            let n = host_read(
                pipe_fds[0],
                buf.as_mut_ptr().add(got).cast::<c_void>(),
                buf.len() - got,
            );
            if n < 0 {
                if *__errno_location() == EINTR {
                    continue;
                }
                break;
            }
            if n == 0 {
                break;
            }
            got += n as usize;
        }
        close(pipe_fds[0]);

        let mut status = 0i32;
        loop {
            let w = waitpid(pid, &mut status, 0);
            if w < 0 && *__errno_location() == EINTR {
                continue;
            }
            assert_eq!(w, pid, "waitpid for net probe child failed");
            break;
        }
        assert_eq!(
            status, 0,
            "net probe child exited abnormally (raw wait status = {status:#x})"
        );
        assert_eq!(got, buf.len(), "short read from net probe child pipe");
        buf.chunks_exact(size_of::<i128>())
            .map(|c| i128::from_ne_bytes(c.try_into().expect("16-byte i128 chunk")))
            .collect()
    };

    assert_eq!(
        kernel_vals,
        lean_trace("--net-diff-trace"),
        "host Linux kernel net/ppoll syscall trace diverged from Lean execSyscallDefault"
    );
}

/// Validates live host Linux kernel `setsockopt(2)` behavior across modeled `SOL_SOCKET` options
/// (`SO_BROADCAST`, `SO_SNDBUF`, `SO_RCVBUF`, `SO_LINGER`) and error/precedence paths (`-EBADF`,
/// `-ENOTSOCK`, short/negative `optlen` -> `-EINVAL`, unreadable `optval` -> `-EFAULT`) against
/// the deterministic outcomes of `AsmCore.execSetsockopt` (`Arm64/Trusted/Syscalls/Net/Socket.lean`).
#[test]
fn setsockopt_live_kernel_matches_model() {
    crate::host_assumptions::assert_host_linux_assumptions_once();
    const PROT_NONE: i32 = 0;
    const PROT_RW: i32 = 3;
    const MAP_PRIVATE_ANON: i32 = 0x22;
    const SC_PAGESIZE: i32 = 30;
    const NUM_RESULTS: usize = 21;
    const RESULT_BYTES: usize = NUM_RESULTS * size_of::<i128>();

    // SAFETY: `sysconf(_SC_PAGESIZE)` has no preconditions.
    let page = unsafe { sysconf(SC_PAGESIZE) } as usize;
    assert!(page >= 0x1000, "unexpected host page size {page}");

    let tmp = tempfile::tempdir().expect("create tempdir for setsockopt test");
    let dir_c = std::ffi::CString::new(tmp.path().as_os_str().as_encoded_bytes())
        .expect("tempdir path contains NUL");
    // SAFETY: Opens temporary directory with `O_RDONLY | O_DIRECTORY | O_CLOEXEC`.
    let dir_fd = unsafe {
        syscall(
            HOST_NR_OPENAT,
            -100i64,
            dir_c.as_ptr(),
            HOST_O_DIRECTORY | HOST_O_CLOEXEC,
            0u64,
        )
    };
    assert!(dir_fd >= 0, "open tempdir failed: {dir_fd}");
    let dir_fd = dir_fd as i32;

    let tcp_sock_flags = aarch64_flags_to_host(SOCK_STREAM | AARCH64_O_CLOEXEC);
    let udp_sock_flags = aarch64_flags_to_host(SOCK_DGRAM | AARCH64_O_CLOEXEC);
    let unix_sock_flags = aarch64_flags_to_host(SOCK_STREAM | AARCH64_O_CLOEXEC);
    let open_reg_flags = aarch64_flags_to_host(HOST_O_RDWR | AARCH64_O_CREAT);

    let kernel_vals: Vec<i128> = unsafe {
        let mut pipe_fds = [-1i32; 2];
        assert_eq!(
            pipe2(pipe_fds.as_mut_ptr(), HOST_O_CLOEXEC as i32),
            0,
            "pipe2 failed"
        );
        let pid = fork();
        if pid < 0 {
            let err = *__errno_location();
            close(pipe_fds[0]);
            close(pipe_fds[1]);
            close(dir_fd);
            panic!("fork failed with errno {err}");
        }
        if pid == 0 {
            close(pipe_fds[0]);

            let base = mmap(null_mut(), 2 * page, PROT_RW, MAP_PRIVATE_ANON, -1, 0);
            if base as isize == -1 {
                _exit(10);
            }
            let guard_va = (base as *mut u8).add(page).cast::<c_void>();
            if mprotect(guard_va, page, PROT_NONE) != 0 {
                _exit(11);
            }

            let s_tcp = raw_ret_i128(syscall(HOST_NR_SOCKET, AF_INET, tcp_sock_flags, 0u64));
            let s_udp = raw_ret_i128(syscall(HOST_NR_SOCKET, AF_INET, udp_sock_flags, 0u64));
            let s_unix = raw_ret_i128(syscall(HOST_NR_SOCKET, AF_UNIX, unix_sock_flags, 0u64));
            let reg_name: &CStr = c"setsockopt_reg";
            let f_reg = raw_ret_i128(syscall(
                HOST_NR_OPENAT,
                dir_fd as i64,
                reg_name.as_ptr(),
                open_reg_flags,
                0o644u64,
            ));
            let s_closed = raw_ret_i128(syscall(HOST_NR_SOCKET, AF_INET, udp_sock_flags, 0u64));
            if s_tcp < 0 || s_udp < 0 || s_unix < 0 || f_reg < 0 || s_closed < 0 {
                _exit(12);
            }
            let _ = syscall(HOST_NR_CLOSE, s_closed as i64);

            let opt_one: i32 = 1;
            let opt_bufsz: i32 = 16384;
            let linger_on = LinuxLinger {
                l_onoff: 1,
                l_linger: 0,
            };
            let linger_off = LinuxLinger {
                l_onoff: 0,
                l_linger: 0,
            };

            // Valid `SOL_SOCKET` options across TCP, UDP, and AF_UNIX sockets.
            let r_bc_tcp = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_BROADCAST,
                &opt_one as *const i32,
                4i64,
            ));
            let r_bc_udp = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_udp as i64,
                SOL_SOCKET,
                SO_BROADCAST,
                &opt_one as *const i32,
                4i64,
            ));
            let r_sndbuf = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_SNDBUF,
                &opt_bufsz as *const i32,
                4i64,
            ));
            let r_rcvbuf_tcp = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_RCVBUF,
                &opt_bufsz as *const i32,
                4i64,
            ));
            let r_rcvbuf_unix = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_unix as i64,
                SOL_SOCKET,
                SO_RCVBUF,
                &opt_bufsz as *const i32,
                4i64,
            ));
            let r_linger_on = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_LINGER,
                &linger_on as *const LinuxLinger,
                8i64,
            ));
            let r_linger_off = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_LINGER,
                &linger_off as *const LinuxLinger,
                8i64,
            ));

            // Short and negative `optlen` -> `-EINVAL` (`-22`).
            let r_bc_short = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_BROADCAST,
                &opt_one as *const i32,
                2i64,
            ));
            let r_sndbuf_short = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_SNDBUF,
                &opt_bufsz as *const i32,
                3i64,
            ));
            let r_rcvbuf_zero = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_RCVBUF,
                &opt_bufsz as *const i32,
                0i64,
            ));
            let r_linger_short = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_LINGER,
                &linger_on as *const LinuxLinger,
                4i64,
            ));
            let r_bc_neg = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_BROADCAST,
                &opt_one as *const i32,
                -1i64,
            ));
            let r_linger_neg = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_LINGER,
                &linger_on as *const LinuxLinger,
                -8i64,
            ));

            // Unreadable `optval` -> `-EFAULT` (`-14`).
            let r_bc_fault = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_BROADCAST,
                guard_va,
                4i64,
            ));
            let r_linger_fault = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_tcp as i64,
                SOL_SOCKET,
                SO_LINGER,
                guard_va,
                8i64,
            ));

            // Regular file -> `-ENOTSOCK` (`-88`). When `optlen < 0` simultaneously, Linux 7.3
            // (`net/socket.c:2371,2408-2423`) checks `fd` before `optlen < 0` (`-ENOTSOCK`),
            // while pre-refactor kernels checked `optlen < 0` first (`-EINVAL`).
            let r_enotsock = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                f_reg as i64,
                SOL_SOCKET,
                SO_BROADCAST,
                &opt_one as *const i32,
                4i64,
            ));
            let r_enotsock_neg_len = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                f_reg as i64,
                SOL_SOCKET,
                SO_BROADCAST,
                &opt_one as *const i32,
                -1i64,
            ));

            // Invalid / closed fds -> `-EBADF` (`-9`); same kernel-version note on `optlen < 0`.
            let r_ebadf_neg = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                -1i64,
                SOL_SOCKET,
                SO_BROADCAST,
                &opt_one as *const i32,
                4i64,
            ));
            let r_ebadf_neg_len = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                -1i64,
                SOL_SOCKET,
                SO_BROADCAST,
                &opt_one as *const i32,
                -1i64,
            ));
            let r_ebadf_closed = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_closed as i64,
                SOL_SOCKET,
                SO_BROADCAST,
                &opt_one as *const i32,
                4i64,
            ));
            let r_ebadf_closed_linger = raw_ret_i128(syscall(
                HOST_NR_SETSOCKOPT,
                s_closed as i64,
                SOL_SOCKET,
                SO_LINGER,
                &linger_off as *const LinuxLinger,
                8i64,
            ));

            let _ = syscall(HOST_NR_CLOSE, s_tcp as i64);
            let _ = syscall(HOST_NR_CLOSE, s_udp as i64);
            let _ = syscall(HOST_NR_CLOSE, s_unix as i64);
            let _ = syscall(HOST_NR_CLOSE, f_reg as i64);
            let _ = syscall(HOST_NR_UNLINKAT, dir_fd as i64, reg_name.as_ptr(), 0i64);
            let _ = munmap(base, 2 * page);
            close(dir_fd);

            let results: [i128; NUM_RESULTS] = [
                r_bc_tcp,
                r_bc_udp,
                r_sndbuf,
                r_rcvbuf_tcp,
                r_rcvbuf_unix,
                r_linger_on,
                r_linger_off,
                r_bc_short,
                r_sndbuf_short,
                r_rcvbuf_zero,
                r_linger_short,
                r_bc_neg,
                r_linger_neg,
                r_bc_fault,
                r_linger_fault,
                r_enotsock,
                r_enotsock_neg_len,
                r_ebadf_neg,
                r_ebadf_neg_len,
                r_ebadf_closed,
                r_ebadf_closed_linger,
            ];

            let mut buf = [0u8; RESULT_BYTES];
            for (chunk, &val) in buf.chunks_exact_mut(size_of::<i128>()).zip(&results) {
                chunk.copy_from_slice(&val.to_ne_bytes());
            }
            let mut written = 0usize;
            while written < buf.len() {
                let n = host_write(
                    pipe_fds[1],
                    buf.as_ptr().add(written).cast::<c_void>(),
                    buf.len() - written,
                );
                if n < 0 {
                    if *__errno_location() == EINTR {
                        continue;
                    }
                    _exit(14);
                }
                if n == 0 {
                    _exit(15);
                }
                written += n as usize;
            }
            close(pipe_fds[1]);
            _exit(0);
        }

        close(pipe_fds[1]);
        close(dir_fd);

        let mut buf = [0u8; RESULT_BYTES];
        let mut got = 0usize;
        while got < buf.len() {
            let n = host_read(
                pipe_fds[0],
                buf.as_mut_ptr().add(got).cast::<c_void>(),
                buf.len() - got,
            );
            if n < 0 {
                if *__errno_location() == EINTR {
                    continue;
                }
                break;
            }
            if n == 0 {
                break;
            }
            got += n as usize;
        }
        close(pipe_fds[0]);

        let mut status = 0i32;
        loop {
            let w = waitpid(pid, &mut status, 0);
            if w < 0 && *__errno_location() == EINTR {
                continue;
            }
            assert_eq!(w, pid, "waitpid for setsockopt probe child failed");
            break;
        }
        assert_eq!(
            status, 0,
            "setsockopt probe child exited abnormally (raw wait status = {status:#x})"
        );
        assert_eq!(got, buf.len(), "short read from setsockopt probe child pipe");
        buf.chunks_exact(size_of::<i128>())
            .map(|c| i128::from_ne_bytes(c.try_into().expect("16-byte i128 chunk")))
            .collect()
    };

    const EBADF: i128 = -9;
    const EFAULT: i128 = -14;
    const EINVAL: i128 = -22;
    const ENOTSOCK: i128 = -88;
    // All 19 valid and single-fault cases are kernel-version invariant and must match
    // `execSetsockopt` identically. The two multi-fault cases (`f_reg` + `optlen = -1` at index 16
    // and `fd = -1` + `optlen = -1` at index 18) depend on an undocumented error-priority change:
    // Linux 7.3 (`net/socket.c:2371,2408-2423`, modeled by `execSetsockopt`) checks `fd` lookup
    // in `__sys_setsockopt` before `optlen < 0` in `do_sock_setsockopt` (`(ENOTSOCK, EBADF)`),
    // whereas older kernels checked `optlen < 0` first in `__sys_setsockopt` (`(EINVAL, EINVAL)`).
    let release = std::fs::read_to_string("/proc/sys/kernel/osrelease").unwrap_or_default();
    let mut kver_nums = release
        .trim()
        .split(|c: char| !c.is_ascii_digit())
        .filter(|s| !s.is_empty())
        .map(|v| v.parse::<u32>());
    let kver = match (kver_nums.next(), kver_nums.next()) {
        (Some(Ok(major)), Some(Ok(minor))) => (major, minor),
        _ => (0, 0),
    };
    let (exp_enotsock_neg_len, exp_ebadf_neg_len) =
        if kver < (7, 0) && (kernel_vals[16], kernel_vals[18]) == (EINVAL, EINVAL) {
            (EINVAL, EINVAL)
        } else {
            (ENOTSOCK, EBADF)
        };
    let expected: Vec<i128> = vec![
        0, 0, 0, 0, 0, 0, 0, // SO_BROADCAST, SO_SNDBUF, SO_RCVBUF, SO_LINGER valid
        EINVAL, EINVAL, EINVAL, EINVAL, // short optlen (2, 3, 0, 4 for SO_LINGER)
        EINVAL, EINVAL, // negative optlen (-1, -8)
        EFAULT, EFAULT, // unreadable optval (guard_va)
        ENOTSOCK, exp_enotsock_neg_len, // regular file (valid and negative optlen)
        EBADF, exp_ebadf_neg_len, EBADF, EBADF, // -1 and closed fd
    ];
    assert_eq!(
        kernel_vals, expected,
        "host Linux kernel setsockopt outcomes diverged from execSetsockopt model"
    );
}

/// Validates real host Linux kernel outcomes for relational networking and opaque-FS syscalls
/// (`connect`, `ppoll`, `getsockopt`, `sendto`, `recvfrom`, `shutdown`, `pread64`, `readlinkat`)
/// against Lean's kernel-sound relational checker (`diff_eval --check-nondet-syscalls`, backed by
/// `checkNondetSyscallRel_sound`), and asserts that synthetic invalid outcomes are rejected.
#[test]
fn nondet_net_and_fs_real_linux_relational_diff_test() {
    crate::host_assumptions::assert_host_linux_assumptions_once();
    const PAGE: usize = 0x1000;
    const BUF_ADDR: u64 = 0x20000;
    const SA_ADDR: u64 = 0x20100;
    const ADDRLEN_ADDR: u64 = 0x20120;
    const OPTVAL_ADDR: u64 = 0x20140;
    const OPTLEN_ADDR: u64 = 0x20148;
    const POLLFD_ADDR: u64 = 0x20160;
    const TSP_ADDR: u64 = 0x201a0;
    const PATH_ADDR: u64 = 0x201c0;
    const LOOPBACK_BE: u32 = 0x7f00_0001;

    let raw_ret = |r: i64| -> i64 {
        // SAFETY: Reads thread-local errno when `r < 0`.
        unsafe { raw_ret_i128(r) as i64 }
    };

    let mut cases: Vec<serde_json::Value> = Vec::new();

    // 1. Real host TCP loopback (`TcpListener::bind("127.0.0.1:0")`):
    //    nonblocking `connect`, `ppoll`, `getsockopt(SO_ERROR)`, `sendto`, `recvfrom`, `shutdown`.
    {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback TcpListener");
        let port = listener.local_addr().expect("listener local_addr").port();
        let sa = LinuxSockaddrIn::loopback(port);
        let sa_bytes = sa.to_bytes();

        let nb_stream_flags =
            aarch64_flags_to_host(SOCK_STREAM | AARCH64_O_NONBLOCK | AARCH64_O_CLOEXEC);
        // SAFETY: Creates a nonblocking AF_INET SOCK_STREAM socket.
        let client_fd = raw_ret(unsafe { syscall(HOST_NR_SOCKET, AF_INET, nb_stream_flags, 0u64) });
        assert!(client_fd >= 0, "TCP client socket failed: {client_fd}");
        let client_fd = client_fd as i32;

        // Nonblocking `connect` -> `0` or `-EINPROGRESS` (`-115`).
        // SAFETY: Connects `client_fd` to our live loopback `TcpListener`.
        let rc_conn = raw_ret(unsafe {
            syscall(
                HOST_NR_CONNECT,
                client_fd as i64,
                &sa as *const LinuxSockaddrIn,
                16i64,
            )
        });
        assert!(
            rc_conn == 0 || rc_conn == -115,
            "expected nonblocking TCP connect to return 0 or -EINPROGRESS, got {rc_conn}"
        );
        cases.push(serde_json::json!({
            "name": "host_tcp_connect_nonblock",
            "syscall": "connect",
            "x0": 3,
            "x1": SA_ADDR,
            "x2": 16,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[SA_ADDR, bytes_to_hex(&sa_bytes)]],
            "fds": [{"fd": 3, "kind": "inetStreamUnconn", "nonblock": true}],
            "ret": rc_conn.to_string(),
            "out_bytes": "",
            "expect_valid": true
        }));

        // `ppoll` waiting for writability (`POLLOUT`).
        let mut pfd = LinuxPollFd {
            fd: client_fd,
            events: POLLOUT as i16,
            revents: 0,
        };
        let ts = LinuxTimespec {
            tv_sec: 2,
            tv_nsec: 0,
        };
        // SAFETY: Polls `client_fd` with a 2-second timeout.
        let rc_poll = raw_ret(unsafe {
            syscall(
                HOST_NR_PPOLL,
                &mut pfd as *mut LinuxPollFd,
                1u64,
                &ts as *const LinuxTimespec,
                null::<c_void>(),
                0u64,
            )
        });
        assert_eq!(rc_poll, 1, "TCP connect ppoll failed: {rc_poll}");
        cases.push(serde_json::json!({
            "name": "host_tcp_ppoll_writable",
            "syscall": "ppoll",
            "x0": POLLFD_ADDR,
            "x1": 1,
            "x2": TSP_ADDR,
            "x3": 0,
            "x4": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [
                [POLLFD_ADDR, bytes_to_hex(&pollfd_bytes(3, POLLOUT, 0))],
                [TSP_ADDR, bytes_to_hex(&timespec_bytes(2, 0))]
            ],
            "fds": [{"fd": 3, "kind": "inetStreamConn", "nonblock": true, "peerAddr": LOOPBACK_BE, "peerPort": port}],
            "ret": rc_poll.to_string(),
            "out_bytes": bytes_to_hex(&(pfd.revents as u16).to_le_bytes()),
            "expect_valid": true
        }));

        // `getsockopt(SOL_SOCKET, SO_ERROR)` after connect.
        let mut so_err: u32 = 0xdead_beef;
        let mut opt_len: u32 = 4;
        // SAFETY: Reads `SO_ERROR` from `client_fd`.
        let rc_opt = raw_ret(unsafe {
            syscall(
                HOST_NR_GETSOCKOPT,
                client_fd as i64,
                SOL_SOCKET,
                SO_ERROR,
                &mut so_err as *mut u32,
                &mut opt_len as *mut u32,
            )
        });
        assert_eq!(rc_opt, 0, "TCP getsockopt(SO_ERROR) failed: {rc_opt}");
        assert_eq!(opt_len, 4);
        assert_eq!(so_err, 0, "unexpected non-zero TCP SO_ERROR: {so_err}");
        cases.push(serde_json::json!({
            "name": "host_tcp_getsockopt_so_error",
            "syscall": "getsockopt",
            "x0": 3,
            "x1": SOL_SOCKET,
            "x2": SO_ERROR,
            "x3": OPTVAL_ADDR,
            "x4": OPTLEN_ADDR,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[OPTLEN_ADDR, bytes_to_hex(&4u32.to_le_bytes())]],
            "fds": [{"fd": 3, "kind": "inetStreamConn", "nonblock": true, "peerAddr": LOOPBACK_BE, "peerPort": port}],
            "ret": rc_opt.to_string(),
            "out_bytes": bytes_to_hex(&so_err.to_le_bytes()),
            "expect_valid": true
        }));

        let (mut server, _) = listener.accept().expect("accept loopback TCP connection");
        server
            .set_read_timeout(Some(Duration::from_secs(2)))
            .expect("set read timeout");
        server
            .set_write_timeout(Some(Duration::from_secs(2)))
            .expect("set write timeout");

        // `sendto` on connected TCP client.
        let send_payload = b"hello tcp";
        // SAFETY: Sends `send_payload` on connected `client_fd`.
        let rc_send = raw_ret(unsafe {
            syscall(
                HOST_NR_SENDTO,
                client_fd as i64,
                send_payload.as_ptr(),
                send_payload.len(),
                MSG_NOSIGNAL,
                null::<c_void>(),
                0i64,
            )
        });
        assert!(
            rc_send >= 1 && (rc_send as usize) <= send_payload.len(),
            "TCP sendto returned {rc_send}"
        );
        cases.push(serde_json::json!({
            "name": "host_tcp_sendto",
            "syscall": "sendto",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": send_payload.len() as u64,
            "x3": MSG_NOSIGNAL,
            "x4": 0,
            "x5": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[BUF_ADDR, bytes_to_hex(send_payload)]],
            "fds": [{"fd": 3, "kind": "inetStreamConn", "nonblock": true, "peerAddr": LOOPBACK_BE, "peerPort": port}],
            "ret": rc_send.to_string(),
            "out_bytes": "",
            "expect_valid": true
        }));

        let mut srv_rx = vec![0u8; rc_send as usize];
        server
            .read_exact(&mut srv_rx)
            .expect("server read_exact TCP payload");
        assert_eq!(&srv_rx, &send_payload[..rc_send as usize]);

        // Server replies, then client waits via `ppoll(POLLIN)` and calls `recvfrom`.
        let reply = b"reply tcp";
        server.write_all(reply).expect("server write_all TCP reply");

        let mut pfd_in = LinuxPollFd {
            fd: client_fd,
            events: POLLIN as i16,
            revents: 0,
        };
        // SAFETY: Waits for `client_fd` to become readable.
        let rc_poll_in = raw_ret(unsafe {
            syscall(
                HOST_NR_PPOLL,
                &mut pfd_in as *mut LinuxPollFd,
                1u64,
                &ts as *const LinuxTimespec,
                null::<c_void>(),
                0u64,
            )
        });
        assert_eq!(rc_poll_in, 1, "TCP ppoll(POLLIN) failed: {rc_poll_in}");
        cases.push(serde_json::json!({
            "name": "host_tcp_ppoll_readable",
            "syscall": "ppoll",
            "x0": POLLFD_ADDR,
            "x1": 1,
            "x2": TSP_ADDR,
            "x3": 0,
            "x4": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [
                [POLLFD_ADDR, bytes_to_hex(&pollfd_bytes(3, POLLIN, 0))],
                [TSP_ADDR, bytes_to_hex(&timespec_bytes(2, 0))]
            ],
            "fds": [{"fd": 3, "kind": "inetStreamConn", "nonblock": true, "peerAddr": LOOPBACK_BE, "peerPort": port}],
            "ret": rc_poll_in.to_string(),
            "out_bytes": bytes_to_hex(&(pfd_in.revents as u16).to_le_bytes()),
            "expect_valid": true
        }));

        let mut recv_buf = [0u8; 64];
        // SAFETY: Receives server reply into `recv_buf`.
        let rc_recv = raw_ret(unsafe {
            syscall(
                HOST_NR_RECVFROM,
                client_fd as i64,
                recv_buf.as_mut_ptr(),
                recv_buf.len(),
                0u64,
                null_mut::<c_void>(),
                null_mut::<c_void>(),
            )
        });
        assert!(
            rc_recv >= 1 && (rc_recv as usize) <= recv_buf.len(),
            "TCP recvfrom returned {rc_recv}"
        );
        cases.push(serde_json::json!({
            "name": "host_tcp_recvfrom",
            "syscall": "recvfrom",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": recv_buf.len() as u64,
            "x3": 0,
            "x4": 0,
            "x5": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "fds": [{"fd": 3, "kind": "inetStreamConn", "nonblock": true, "peerAddr": LOOPBACK_BE, "peerPort": port}],
            "ret": rc_recv.to_string(),
            "out_bytes": bytes_to_hex(&recv_buf[..rc_recv as usize]),
            "expect_valid": true
        }));

        // `shutdown(SHUT_RDWR)` on connected TCP client.
        // SAFETY: Shuts down both halves of `client_fd`.
        let rc_shut = raw_ret(unsafe { syscall(HOST_NR_SHUTDOWN, client_fd as i64, 2i64) });
        assert!(
            rc_shut == 0 || rc_shut == -107,
            "TCP shutdown returned {rc_shut}"
        );
        cases.push(serde_json::json!({
            "name": "host_tcp_shutdown",
            "syscall": "shutdown",
            "x0": 3,
            "x1": 2,
            "mapped_rw": [],
            "fds": [{"fd": 3, "kind": "inetStreamConn", "nonblock": true, "peerAddr": LOOPBACK_BE, "peerPort": port}],
            "ret": rc_shut.to_string(),
            "out_bytes": "",
            "expect_valid": true
        }));

        // SAFETY: Closes `client_fd`.
        unsafe {
            close(client_fd);
        }
    }

    // 1b. Closed-port TCP `connect` (`-ECONNREFUSED` or `-EINPROGRESS` + `ppoll` + `SO_ERROR`).
    {
        let ephemeral = TcpListener::bind("127.0.0.1:0").expect("bind ephemeral TcpListener");
        let closed_port = ephemeral.local_addr().expect("ephemeral local_addr").port();
        drop(ephemeral);

        let sa_closed = LinuxSockaddrIn::loopback(closed_port);
        let nb_stream_flags =
            aarch64_flags_to_host(SOCK_STREAM | AARCH64_O_NONBLOCK | AARCH64_O_CLOEXEC);
        // SAFETY: Creates a nonblocking AF_INET SOCK_STREAM socket.
        let closed_fd = raw_ret(unsafe { syscall(HOST_NR_SOCKET, AF_INET, nb_stream_flags, 0u64) });
        assert!(closed_fd >= 0, "closed-port TCP socket failed: {closed_fd}");
        let closed_fd = closed_fd as i32;

        // SAFETY: Connects `closed_fd` to the just-closed loopback port.
        let rc_conn = raw_ret(unsafe {
            syscall(
                HOST_NR_CONNECT,
                closed_fd as i64,
                &sa_closed as *const LinuxSockaddrIn,
                16i64,
            )
        });
        assert!(
            rc_conn == -111 || rc_conn == -115,
            "expected closed-port TCP connect to return -ECONNREFUSED or -EINPROGRESS, got {rc_conn}"
        );
        cases.push(serde_json::json!({
            "name": "host_tcp_closed_connect",
            "syscall": "connect",
            "x0": 3,
            "x1": SA_ADDR,
            "x2": 16,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[SA_ADDR, bytes_to_hex(&sa_closed.to_bytes())]],
            "fds": [{"fd": 3, "kind": "inetStreamUnconn", "nonblock": true}],
            "ret": rc_conn.to_string(),
            "out_bytes": "",
            "expect_valid": true
        }));

        if rc_conn == -115 {
            let mut pfd = LinuxPollFd {
                fd: closed_fd,
                events: POLLOUT as i16,
                revents: 0,
            };
            let ts = LinuxTimespec {
                tv_sec: 2,
                tv_nsec: 0,
            };
            // SAFETY: Waits for async connect failure on `closed_fd`.
            let rc_poll = raw_ret(unsafe {
                syscall(
                    HOST_NR_PPOLL,
                    &mut pfd as *mut LinuxPollFd,
                    1u64,
                    &ts as *const LinuxTimespec,
                    null::<c_void>(),
                    0u64,
                )
            });
            assert_eq!(rc_poll, 1, "closed-port ppoll failed: {rc_poll}");
            cases.push(serde_json::json!({
                "name": "host_tcp_closed_ppoll",
                "syscall": "ppoll",
                "x0": POLLFD_ADDR,
                "x1": 1,
                "x2": TSP_ADDR,
                "x3": 0,
                "x4": 0,
                "mapped_rw": [[BUF_ADDR, PAGE]],
                "mem_writes": [
                    [POLLFD_ADDR, bytes_to_hex(&pollfd_bytes(3, POLLOUT, 0))],
                    [TSP_ADDR, bytes_to_hex(&timespec_bytes(2, 0))]
                ],
                "fds": [{"fd": 3, "kind": "inetStreamConn", "nonblock": true, "peerAddr": LOOPBACK_BE, "peerPort": closed_port}],
                "ret": rc_poll.to_string(),
                "out_bytes": bytes_to_hex(&(pfd.revents as u16).to_le_bytes()),
                "expect_valid": true
            }));
        }

        let mut so_err: u32 = 0xdead_beef;
        let mut opt_len: u32 = 4;
        // SAFETY: Reads pending `SO_ERROR` from `closed_fd`.
        let rc_opt = raw_ret(unsafe {
            syscall(
                HOST_NR_GETSOCKOPT,
                closed_fd as i64,
                SOL_SOCKET,
                SO_ERROR,
                &mut so_err as *mut u32,
                &mut opt_len as *mut u32,
            )
        });
        assert_eq!(rc_opt, 0, "closed-port getsockopt(SO_ERROR) failed: {rc_opt}");
        assert_eq!(opt_len, 4);
        if rc_conn == -115 {
            assert_eq!(so_err, 111, "expected SO_ERROR == ECONNREFUSED (111)");
        }
        let post_kind = if rc_conn == -115 {
            "inetStreamConn"
        } else {
            "inetStreamFailed"
        };
        cases.push(serde_json::json!({
            "name": "host_tcp_closed_getsockopt_so_error",
            "syscall": "getsockopt",
            "x0": 3,
            "x1": SOL_SOCKET,
            "x2": SO_ERROR,
            "x3": OPTVAL_ADDR,
            "x4": OPTLEN_ADDR,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[OPTLEN_ADDR, bytes_to_hex(&4u32.to_le_bytes())]],
            "fds": [{"fd": 3, "kind": post_kind, "nonblock": true, "peerAddr": LOOPBACK_BE, "peerPort": closed_port}],
            "ret": rc_opt.to_string(),
            "out_bytes": bytes_to_hex(&so_err.to_le_bytes()),
            "expect_valid": true
        }));

        // SAFETY: Closes `closed_fd`.
        unsafe {
            close(closed_fd);
        }
    }

    // 2. Real host loopback UDP (`UdpSocket::bind("127.0.0.1:0")`):
    //    `connect`, `sendto`, `recvfrom` (normal AND `MSG_TRUNC` with short buffer), `-EAGAIN`.
    {
        let udp_a = UdpSocket::bind("127.0.0.1:0").expect("bind loopback UdpSocket A");
        let udp_b = UdpSocket::bind("127.0.0.1:0").expect("bind loopback UdpSocket B");
        let port_a = udp_a.local_addr().expect("udp_a local_addr").port();
        let port_b = udp_b.local_addr().expect("udp_b local_addr").port();
        let fd_a = udp_a.as_raw_fd();
        let fd_b = udp_b.as_raw_fd();

        let sa_a = LinuxSockaddrIn::loopback(port_a);
        let sa_b = LinuxSockaddrIn::loopback(port_b);

        // SAFETY: Connects `fd_a` -> `sa_b` and `fd_b` -> `sa_a` on loopback.
        let rc_conn_a = raw_ret(unsafe {
            syscall(
                HOST_NR_CONNECT,
                fd_a as i64,
                &sa_b as *const LinuxSockaddrIn,
                16i64,
            )
        });
        assert_eq!(rc_conn_a, 0, "UDP connect A->B failed: {rc_conn_a}");
        let rc_conn_b = raw_ret(unsafe {
            syscall(
                HOST_NR_CONNECT,
                fd_b as i64,
                &sa_a as *const LinuxSockaddrIn,
                16i64,
            )
        });
        assert_eq!(rc_conn_b, 0, "UDP connect B->A failed: {rc_conn_b}");
        cases.push(serde_json::json!({
            "name": "host_udp_connect",
            "syscall": "connect",
            "x0": 3,
            "x1": SA_ADDR,
            "x2": 16,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[SA_ADDR, bytes_to_hex(&sa_b.to_bytes())]],
            "fds": [{"fd": 3, "kind": "inetDgramUnconn"}],
            "ret": rc_conn_a.to_string(),
            "out_bytes": "",
            "expect_valid": true
        }));

        // `sendto` on connected UDP socket A.
        let dgram1 = b"hello udp";
        // SAFETY: Sends `dgram1` from connected `fd_a` to `fd_b`.
        let rc_send1 = raw_ret(unsafe {
            syscall(
                HOST_NR_SENDTO,
                fd_a as i64,
                dgram1.as_ptr(),
                dgram1.len(),
                0u64,
                null::<c_void>(),
                0i64,
            )
        });
        assert_eq!(rc_send1, dgram1.len() as i64, "UDP sendto failed: {rc_send1}");
        cases.push(serde_json::json!({
            "name": "host_udp_sendto",
            "syscall": "sendto",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": dgram1.len() as u64,
            "x3": 0,
            "x4": 0,
            "x5": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[BUF_ADDR, bytes_to_hex(dgram1)]],
            "fds": [{"fd": 3, "kind": "inetDgramConn", "peerAddr": LOOPBACK_BE, "peerPort": port_b}],
            "ret": rc_send1.to_string(),
            "out_bytes": "",
            "expect_valid": true
        }));

        // Normal `recvfrom` with non-null `src_addr` and `addrlen`.
        let mut rbuf = [0u8; 64];
        let mut src_sa = LinuxSockaddrIn::new(0, 0, [0; 4]);
        let mut src_len: u32 = 16;
        // SAFETY: Receives `dgram1` on connected `fd_b` and captures peer address.
        let rc_recv1 = raw_ret(unsafe {
            syscall(
                HOST_NR_RECVFROM,
                fd_b as i64,
                rbuf.as_mut_ptr(),
                rbuf.len(),
                0u64,
                &mut src_sa as *mut LinuxSockaddrIn,
                &mut src_len as *mut u32,
            )
        });
        assert_eq!(rc_recv1, dgram1.len() as i64);
        assert_eq!(&rbuf[..dgram1.len()], dgram1);
        assert_eq!(src_len, 16);
        assert_eq!(src_sa.sin_family, AF_INET as u16);
        assert_eq!(u16::from_be(src_sa.sin_port), port_a);
        cases.push(serde_json::json!({
            "name": "host_udp_recvfrom_normal",
            "syscall": "recvfrom",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": rbuf.len() as u64,
            "x3": 0,
            "x4": SA_ADDR,
            "x5": ADDRLEN_ADDR,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[ADDRLEN_ADDR, bytes_to_hex(&16u32.to_le_bytes())]],
            "fds": [{"fd": 3, "kind": "inetDgramConn", "peerAddr": LOOPBACK_BE, "peerPort": port_a}],
            "ret": rc_recv1.to_string(),
            "out_bytes": bytes_to_hex(&rbuf[..rc_recv1 as usize]),
            "expect_valid": true
        }));

        // `recvfrom` with `MSG_TRUNC` into a short 4-byte buffer returns full 26-byte length.
        let dgram2 = b"truncated-udp-datagram-26b";
        // SAFETY: Sends 26-byte datagram from `fd_a` to `fd_b`.
        let rc_send2 = raw_ret(unsafe {
            syscall(
                HOST_NR_SENDTO,
                fd_a as i64,
                dgram2.as_ptr(),
                dgram2.len(),
                0u64,
                null::<c_void>(),
                0i64,
            )
        });
        assert_eq!(rc_send2, dgram2.len() as i64);
        let mut short_buf = [0u8; 4];
        // SAFETY: Receives into 4-byte buffer with `MSG_TRUNC`.
        let rc_trunc = raw_ret(unsafe {
            syscall(
                HOST_NR_RECVFROM,
                fd_b as i64,
                short_buf.as_mut_ptr(),
                short_buf.len(),
                MSG_TRUNC,
                null_mut::<c_void>(),
                null_mut::<c_void>(),
            )
        });
        assert_eq!(rc_trunc, dgram2.len() as i64);
        assert_eq!(&short_buf, &dgram2[..4]);
        cases.push(serde_json::json!({
            "name": "host_udp_recvfrom_msg_trunc",
            "syscall": "recvfrom",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": short_buf.len() as u64,
            "x3": MSG_TRUNC,
            "x4": 0,
            "x5": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "fds": [{"fd": 3, "kind": "inetDgramConn", "peerAddr": LOOPBACK_BE, "peerPort": port_a}],
            "ret": rc_trunc.to_string(),
            "out_bytes": bytes_to_hex(&short_buf),
            "expect_valid": true
        }));

        // Nonblocking `recvfrom` (`MSG_DONTWAIT`) on empty queue -> `-EAGAIN` (`-11`).
        // SAFETY: Nonblocking receive on empty loopback UDP socket.
        let rc_eagain = raw_ret(unsafe {
            syscall(
                HOST_NR_RECVFROM,
                fd_b as i64,
                rbuf.as_mut_ptr(),
                rbuf.len(),
                MSG_DONTWAIT,
                null_mut::<c_void>(),
                null_mut::<c_void>(),
            )
        });
        assert_eq!(rc_eagain, -11, "expected -EAGAIN (-11), got {rc_eagain}");
        cases.push(serde_json::json!({
            "name": "host_udp_recvfrom_eagain",
            "syscall": "recvfrom",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": rbuf.len() as u64,
            "x3": MSG_DONTWAIT,
            "x4": 0,
            "x5": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "fds": [{"fd": 3, "kind": "inetDgramConn", "peerAddr": LOOPBACK_BE, "peerPort": port_a}],
            "ret": rc_eagain.to_string(),
            "out_bytes": "",
            "expect_valid": true
        }));
    }

    // 3. Real host `socketpair(AF_UNIX, SOCK_STREAM)` and `socketpair(AF_UNIX, SOCK_SEQPACKET)`:
    //    `sendto`, `ppoll`, `recvfrom`, `shutdown`.
    for &(sock_type, fd_kind, label) in &[
        (SOCK_STREAM, "unixStream", "unix_stream"),
        (SOCK_SEQPACKET, "unixSeqpacket", "unix_seqpacket"),
    ] {
        let mut sv = [-1i32; 2];
        let sp_flags = aarch64_flags_to_host(sock_type | AARCH64_O_CLOEXEC);
        // SAFETY: Allocates an `AF_UNIX` socketpair into `sv`.
        let rc_sp = raw_ret(unsafe {
            syscall(HOST_NR_SOCKETPAIR, AF_UNIX, sp_flags, 0u64, sv.as_mut_ptr())
        });
        assert_eq!(rc_sp, 0, "socketpair({label}) failed: {rc_sp}");

        let msg = b"unix-msg";
        // SAFETY: Sends `msg` across `sv[0]`.
        let rc_send = raw_ret(unsafe {
            syscall(
                HOST_NR_SENDTO,
                sv[0] as i64,
                msg.as_ptr(),
                msg.len(),
                MSG_NOSIGNAL,
                null::<c_void>(),
                0i64,
            )
        });
        assert_eq!(rc_send, msg.len() as i64, "{label} sendto failed: {rc_send}");
        cases.push(serde_json::json!({
            "name": format!("host_{label}_sendto"),
            "syscall": "sendto",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": msg.len() as u64,
            "x3": MSG_NOSIGNAL,
            "x4": 0,
            "x5": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[BUF_ADDR, bytes_to_hex(msg)]],
            "fds": [{"fd": 3, "kind": fd_kind}],
            "ret": rc_send.to_string(),
            "out_bytes": "",
            "expect_valid": true
        }));

        let mut pfd = LinuxPollFd {
            fd: sv[1],
            events: POLLIN as i16,
            revents: 0,
        };
        let ts0 = LinuxTimespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: Polls `sv[1]` with zero timeout now that `msg` is queued.
        let rc_poll = raw_ret(unsafe {
            syscall(
                HOST_NR_PPOLL,
                &mut pfd as *mut LinuxPollFd,
                1u64,
                &ts0 as *const LinuxTimespec,
                null::<c_void>(),
                0u64,
            )
        });
        assert_eq!(rc_poll, 1, "{label} ppoll failed: {rc_poll}");
        cases.push(serde_json::json!({
            "name": format!("host_{label}_ppoll"),
            "syscall": "ppoll",
            "x0": POLLFD_ADDR,
            "x1": 1,
            "x2": TSP_ADDR,
            "x3": 0,
            "x4": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [
                [POLLFD_ADDR, bytes_to_hex(&pollfd_bytes(3, POLLIN, 0))],
                [TSP_ADDR, bytes_to_hex(&timespec_bytes(0, 0))]
            ],
            "fds": [{"fd": 3, "kind": fd_kind}],
            "ret": rc_poll.to_string(),
            "out_bytes": bytes_to_hex(&(pfd.revents as u16).to_le_bytes()),
            "expect_valid": true
        }));

        let mut rbuf = [0u8; 64];
        // SAFETY: Receives `msg` from `sv[1]`.
        let rc_recv = raw_ret(unsafe {
            syscall(
                HOST_NR_RECVFROM,
                sv[1] as i64,
                rbuf.as_mut_ptr(),
                rbuf.len(),
                0u64,
                null_mut::<c_void>(),
                null_mut::<c_void>(),
            )
        });
        assert_eq!(rc_recv, msg.len() as i64);
        assert_eq!(&rbuf[..msg.len()], msg);
        cases.push(serde_json::json!({
            "name": format!("host_{label}_recvfrom"),
            "syscall": "recvfrom",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": rbuf.len() as u64,
            "x3": 0,
            "x4": 0,
            "x5": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "fds": [{"fd": 3, "kind": fd_kind}],
            "ret": rc_recv.to_string(),
            "out_bytes": bytes_to_hex(&rbuf[..rc_recv as usize]),
            "expect_valid": true
        }));

        // SAFETY: Shuts down `sv[0]`.
        let rc_shut = raw_ret(unsafe { syscall(HOST_NR_SHUTDOWN, sv[0] as i64, 2i64) });
        assert_eq!(rc_shut, 0, "{label} shutdown failed: {rc_shut}");
        cases.push(serde_json::json!({
            "name": format!("host_{label}_shutdown"),
            "syscall": "shutdown",
            "x0": 3,
            "x1": 2,
            "mapped_rw": [],
            "fds": [{"fd": 3, "kind": fd_kind}],
            "ret": rc_shut.to_string(),
            "out_bytes": "",
            "expect_valid": true
        }));

        // SAFETY: Closes both socketpair ends.
        unsafe {
            close(sv[0]);
            close(sv[1]);
        }
    }

    // 4. Real host `pread64` and `readlinkat` checked against `"opaque_files"` / `"opaque_symlinks"`.
    {
        let tmp = tempfile::tempdir().expect("create tempdir for opaque FS checks");
        let file_path = tmp.path().join("opaque.bin");
        let file_data = b"0123456789ab";
        std::fs::write(&file_path, file_data).expect("write opaque.bin");
        let file = std::fs::File::open(&file_path).expect("open opaque.bin");
        let fd = file.as_raw_fd();

        let mut buf = [0u8; 16];
        // SAFETY: Invokes host `pread64` at offset 3 for 5 bytes.
        let rc_mid = raw_ret(unsafe {
            syscall(HOST_NR_PREAD64, fd as i64, buf.as_mut_ptr(), 5usize, 3i64)
        });
        assert_eq!(rc_mid, 5);
        assert_eq!(&buf[..5], b"34567");
        cases.push(serde_json::json!({
            "name": "host_pread64_opaque_mid",
            "syscall": "pread64",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": 5,
            "x3": 3,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "opaque_files": [["opaque.bin", 10, file_data.len() as u64]],
            "fds": [{"fd": 3, "kind": "localFile", "accMode": "rdonly", "ino": 10}],
            "ret": rc_mid.to_string(),
            "out_bytes": bytes_to_hex(&buf[..rc_mid as usize]),
            "expect_valid": true
        }));

        // SAFETY: Invokes host `pread64` crossing EOF (offset 10, count 8 -> 2 bytes).
        let rc_tail = raw_ret(unsafe {
            syscall(HOST_NR_PREAD64, fd as i64, buf.as_mut_ptr(), 8usize, 10i64)
        });
        assert_eq!(rc_tail, 2);
        assert_eq!(&buf[..2], b"ab");
        cases.push(serde_json::json!({
            "name": "host_pread64_opaque_tail",
            "syscall": "pread64",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": 8,
            "x3": 10,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "opaque_files": [["opaque.bin", 10, file_data.len() as u64]],
            "fds": [{"fd": 3, "kind": "localFile", "accMode": "rdonly", "ino": 10}],
            "ret": rc_tail.to_string(),
            "out_bytes": bytes_to_hex(&buf[..rc_tail as usize]),
            "expect_valid": true
        }));

        // SAFETY: Invokes host `pread64` at EOF (offset 12, count 4 -> 0 bytes).
        let rc_eof = raw_ret(unsafe {
            syscall(HOST_NR_PREAD64, fd as i64, buf.as_mut_ptr(), 4usize, 12i64)
        });
        assert_eq!(rc_eof, 0);
        cases.push(serde_json::json!({
            "name": "host_pread64_opaque_eof",
            "syscall": "pread64",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": 4,
            "x3": 12,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "opaque_files": [["opaque.bin", 10, file_data.len() as u64]],
            "fds": [{"fd": 3, "kind": "localFile", "accMode": "rdonly", "ino": 10}],
            "ret": rc_eof.to_string(),
            "out_bytes": "",
            "expect_valid": true
        }));

        // Real host `readlinkat` checked against `"opaque_symlinks"`.
        let target = "target/hello.txt";
        symlink(target, tmp.path().join("link")).expect("create test symlink");
        let dir_c = std::ffi::CString::new(tmp.path().as_os_str().as_encoded_bytes())
            .expect("tempdir path contains NUL");
        // SAFETY: Opens temporary directory for `readlinkat`.
        let dir_fd = raw_ret(unsafe {
            syscall(
                HOST_NR_OPENAT,
                -100i64,
                dir_c.as_ptr(),
                HOST_O_DIRECTORY | HOST_O_CLOEXEC,
                0u64,
            )
        });
        assert!(dir_fd >= 0, "open tempdir for readlinkat failed: {dir_fd}");
        let dir_fd = dir_fd as i32;

        let mut link_buf = [0u8; 64];
        // SAFETY: Reads full symlink target via `readlinkat`.
        let rc_rl_full = raw_ret(unsafe {
            syscall(
                HOST_NR_READLINKAT,
                dir_fd as i64,
                c"link".as_ptr(),
                link_buf.as_mut_ptr(),
                link_buf.len(),
            )
        });
        assert_eq!(rc_rl_full, target.len() as i64);
        assert_eq!(&link_buf[..target.len()], target.as_bytes());
        cases.push(serde_json::json!({
            "name": "host_readlinkat_opaque_full",
            "syscall": "readlinkat",
            "x0": "-100",
            "x1": PATH_ADDR,
            "x2": BUF_ADDR,
            "x3": link_buf.len() as u64,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[PATH_ADDR, bytes_to_hex(b"link\0")]],
            "opaque_symlinks": [["link", 20, target.len() as u64]],
            "ret": rc_rl_full.to_string(),
            "out_bytes": bytes_to_hex(&link_buf[..rc_rl_full as usize]),
            "expect_valid": true
        }));

        // SAFETY: Reads truncated 6-byte prefix of symlink target via `readlinkat`.
        let rc_rl_trunc = raw_ret(unsafe {
            syscall(
                HOST_NR_READLINKAT,
                dir_fd as i64,
                c"link".as_ptr(),
                link_buf.as_mut_ptr(),
                6usize,
            )
        });
        assert_eq!(rc_rl_trunc, 6);
        assert_eq!(&link_buf[..6], b"target");
        cases.push(serde_json::json!({
            "name": "host_readlinkat_opaque_trunc",
            "syscall": "readlinkat",
            "x0": "-100",
            "x1": PATH_ADDR,
            "x2": BUF_ADDR,
            "x3": 6,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[PATH_ADDR, bytes_to_hex(b"link\0")]],
            "opaque_symlinks": [["link", 20, target.len() as u64]],
            "ret": rc_rl_trunc.to_string(),
            "out_bytes": bytes_to_hex(&link_buf[..rc_rl_trunc as usize]),
            "expect_valid": true
        }));

        // SAFETY: Closes `dir_fd`.
        unsafe {
            close(dir_fd);
        }
    }

    // 5. Synthetic negative rejection cases (`expect_valid: false`).
    let sa_80_hex = bytes_to_hex(&LinuxSockaddrIn::loopback(80).to_bytes());
    cases.extend([
        // `connect` with out-of-range errno (`-9999`).
        serde_json::json!({
            "name": "bogus_connect_out_of_range_errno",
            "syscall": "connect",
            "x0": 3,
            "x1": SA_ADDR,
            "x2": 16,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[SA_ADDR, sa_80_hex]],
            "fds": [{"fd": 3, "kind": "inetStreamUnconn", "nonblock": true}],
            "ret": "-9999",
            "out_bytes": "",
            "expect_valid": false
        }),
        // `sendto` returning `ret > len`.
        serde_json::json!({
            "name": "bogus_sendto_ret_gt_len",
            "syscall": "sendto",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": 4,
            "x3": 0,
            "x4": 0,
            "x5": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "fds": [{"fd": 3, "kind": "inetStreamConn", "peerAddr": LOOPBACK_BE, "peerPort": 80}],
            "ret": "5",
            "out_bytes": "",
            "expect_valid": false
        }),
        // `recvfrom` returning `ret > len` without `MSG_TRUNC`.
        serde_json::json!({
            "name": "bogus_recvfrom_ret_gt_len_without_msg_trunc",
            "syscall": "recvfrom",
            "x0": 3,
            "x1": BUF_ADDR,
            "x2": 4,
            "x3": 0,
            "x4": 0,
            "x5": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "fds": [{"fd": 3, "kind": "inetDgramConn", "peerAddr": LOOPBACK_BE, "peerPort": 80}],
            "ret": "8",
            "out_bytes": "01020304",
            "expect_valid": false
        }),
        // `readlinkat` returning a NUL byte (`0x00`) on `"opaque_symlinks"`.
        serde_json::json!({
            "name": "bogus_readlinkat_nul_byte_opaque_symlink",
            "syscall": "readlinkat",
            "x0": "-100",
            "x1": PATH_ADDR,
            "x2": BUF_ADDR,
            "x3": 4,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[PATH_ADDR, bytes_to_hex(b"link\0")]],
            "opaque_symlinks": [["link", 20, 16]],
            "ret": "4",
            "out_bytes": "61006263",
            "expect_valid": false
        }),
        // `ppoll` returning `-EINTR` (`-4`) on zero-timeout `{0,1,2}` `events = 0` probe.
        serde_json::json!({
            "name": "bogus_ppoll_stdio_zero_timeout_eintr",
            "syscall": "ppoll",
            "x0": POLLFD_ADDR,
            "x1": 1,
            "x2": TSP_ADDR,
            "x3": 0,
            "x4": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [
                [POLLFD_ADDR, bytes_to_hex(&pollfd_bytes(1, 0, 0))],
                [TSP_ADDR, bytes_to_hex(&timespec_bytes(0, 0))]
            ],
            "fds": [{"fd": 1, "kind": "stdio"}],
            "ret": "-4",
            "out_bytes": "",
            "expect_valid": false
        }),
        // `ppoll` returning `-ENOMEM` (`-12`) on zero-timeout `{0,1,2}` `events = 0` probe.
        serde_json::json!({
            "name": "bogus_ppoll_stdio_zero_timeout_enomem",
            "syscall": "ppoll",
            "x0": POLLFD_ADDR,
            "x1": 1,
            "x2": TSP_ADDR,
            "x3": 0,
            "x4": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [
                [POLLFD_ADDR, bytes_to_hex(&pollfd_bytes(2, 0, 0))],
                [TSP_ADDR, bytes_to_hex(&timespec_bytes(0, 0))]
            ],
            "fds": [{"fd": 2, "kind": "stdio"}],
            "ret": "-12",
            "out_bytes": "",
            "expect_valid": false
        }),
        // `ppoll` returning unrequested `POLLOUT` bit when only `POLLIN` was requested.
        serde_json::json!({
            "name": "bogus_ppoll_unrequested_revents_bit",
            "syscall": "ppoll",
            "x0": POLLFD_ADDR,
            "x1": 1,
            "x2": TSP_ADDR,
            "x3": 0,
            "x4": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [
                [POLLFD_ADDR, bytes_to_hex(&pollfd_bytes(3, POLLIN, 0))],
                [TSP_ADDR, bytes_to_hex(&timespec_bytes(0, 0))]
            ],
            "fds": [{"fd": 3, "kind": "unixStream"}],
            "ret": "1",
            "out_bytes": bytes_to_hex(&POLLOUT.to_le_bytes()),
            "expect_valid": false
        }),
        // `ppoll` returning bogus `POLLPRI` revents bit.
        serde_json::json!({
            "name": "bogus_ppoll_pollpri_revents_bit",
            "syscall": "ppoll",
            "x0": POLLFD_ADDR,
            "x1": 1,
            "x2": TSP_ADDR,
            "x3": 0,
            "x4": 0,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [
                [POLLFD_ADDR, bytes_to_hex(&pollfd_bytes(3, POLLIN, 0))],
                [TSP_ADDR, bytes_to_hex(&timespec_bytes(0, 0))]
            ],
            "fds": [{"fd": 3, "kind": "unixStream"}],
            "ret": "1",
            "out_bytes": bytes_to_hex(&POLLPRI.to_le_bytes()),
            "expect_valid": false
        }),
        // `getsockopt` claiming success with negative `optlen`.
        serde_json::json!({
            "name": "bogus_getsockopt_negative_optlen_ret0",
            "syscall": "getsockopt",
            "x0": 3,
            "x1": SOL_SOCKET,
            "x2": SO_ERROR,
            "x3": OPTVAL_ADDR,
            "x4": OPTLEN_ADDR,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[OPTLEN_ADDR, bytes_to_hex(&(-1i32).to_le_bytes())]],
            "fds": [{"fd": 3, "kind": "inetStreamConn", "peerAddr": LOOPBACK_BE, "peerPort": 80}],
            "ret": "0",
            "out_bytes": "00000000",
            "expect_valid": false
        }),
        // `getsockopt` returning truncated `out_bytes` when `optlen == 4`.
        serde_json::json!({
            "name": "bogus_getsockopt_short_out_bytes",
            "syscall": "getsockopt",
            "x0": 3,
            "x1": SOL_SOCKET,
            "x2": SO_ERROR,
            "x3": OPTVAL_ADDR,
            "x4": OPTLEN_ADDR,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[OPTLEN_ADDR, bytes_to_hex(&4u32.to_le_bytes())]],
            "fds": [{"fd": 3, "kind": "inetStreamConn", "peerAddr": LOOPBACK_BE, "peerPort": 80}],
            "ret": "0",
            "out_bytes": "0000",
            "expect_valid": false
        }),
        // `getsockopt` returning an invalid `SO_ERROR` value (`9999`).
        serde_json::json!({
            "name": "bogus_getsockopt_invalid_so_error",
            "syscall": "getsockopt",
            "x0": 3,
            "x1": SOL_SOCKET,
            "x2": SO_ERROR,
            "x3": OPTVAL_ADDR,
            "x4": OPTLEN_ADDR,
            "mapped_rw": [[BUF_ADDR, PAGE]],
            "mem_writes": [[OPTLEN_ADDR, bytes_to_hex(&4u32.to_le_bytes())]],
            "fds": [{"fd": 3, "kind": "inetStreamConn", "peerAddr": LOOPBACK_BE, "peerPort": 80}],
            "ret": "0",
            "out_bytes": bytes_to_hex(&9999u32.to_le_bytes()),
            "expect_valid": false
        }),
        // `shutdown` returning `-ENOTCONN` (`-107`) on an `AF_UNIX` socket.
        serde_json::json!({
            "name": "bogus_shutdown_unix_enotconn",
            "syscall": "shutdown",
            "x0": 3,
            "x1": 2,
            "mapped_rw": [],
            "fds": [{"fd": 3, "kind": "unixStream"}],
            "ret": "-107",
            "out_bytes": "",
            "expect_valid": false
        }),
    ]);

    let total_cases = cases.len();
    let payload = serde_json::to_string(&cases).expect("serialize relational syscall cases");
    let mut child = Command::new(lean_diff_eval_bin())
        .arg("--check-nondet-syscalls")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn `diff_eval --check-nondet-syscalls`");
    child
        .stdin
        .as_mut()
        .expect("stdin pipe")
        .write_all(payload.as_bytes())
        .expect("write payload to diff_eval");
    let out = child
        .wait_with_output()
        .expect("wait on `diff_eval --check-nondet-syscalls`");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "diff_eval --check-nondet-syscalls failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let expected_summary = format!("OK ({total_cases}/{total_cases} relational syscall checks matched)");
    assert!(
        stdout.contains(&expected_summary),
        "expected `{expected_summary}` from diff_eval --check-nondet-syscalls, got:\n{stdout}"
    );
    for case in &cases {
        let name = case["name"].as_str().expect("case name");
        let expect_valid = case["expect_valid"].as_bool().expect("expect_valid");
        let needle = format!("[OK] {name}: accepted={expect_valid} (expected={expect_valid})");
        assert!(
            stdout.contains(&needle),
            "missing expected per-case check line `{needle}` in stdout:\n{stdout}"
        );
    }
}
