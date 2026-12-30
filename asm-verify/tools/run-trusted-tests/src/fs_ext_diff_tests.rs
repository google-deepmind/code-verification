// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Differential validation of extended Linux VFS syscalls (`openat2`, `statx`, `getdents64`,
//! `pwrite64`, `pread64`, `ftruncate`, `fallocate`, `fsync`, `mkdirat`, `unlinkat`, `symlinkat`,
//! `readlinkat`, `renameat2`, `fchmod`, `fchmodat`, `utimensat`, `fchdir`, `umask`) against the
//! live host Linux kernel and Lean's `execSyscallDefault` evaluator (`diff_eval --fs-ext-diff-trace`)
//! (`[TEST ONLY]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[TEST ONLY]` (validates the Linux AArch64 UAPI struct layouts and 24-step
//!   extended VFS syscall behavior modeled in `Arm64/Trusted/Syscalls/` directly against the live
//!   host Linux kernel in an isolated `fork`ed child process).

use std::ffi::{CString, c_char, c_void};
use std::fs::{self, Permissions};
use std::mem::{offset_of, size_of};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::PermissionsExt;
use std::path::PathBuf;
use std::process::Command;
use std::ptr::{null, null_mut};

/// Linux `struct open_how` (`include/uapi/linux/openat2.h`).
#[repr(C)]
#[derive(Clone, Copy)]
struct LinuxOpenHow {
    flags: u64,
    mode: u64,
    resolve: u64,
}

const _: () = assert!(size_of::<LinuxOpenHow>() == 24);
const _: () = assert!(offset_of!(LinuxOpenHow, flags) == 0);
const _: () = assert!(offset_of!(LinuxOpenHow, mode) == 8);
const _: () = assert!(offset_of!(LinuxOpenHow, resolve) == 16);

/// Linux `struct statx_timestamp` (`include/uapi/linux/stat.h`).
#[repr(C)]
#[derive(Clone, Copy)]
struct LinuxStatxTimestamp {
    tv_sec: i64,
    tv_nsec: u32,
    __reserved: i32,
}

/// Linux 256-byte `struct statx` (`include/uapi/linux/stat.h`).
#[repr(C)]
#[derive(Clone, Copy)]
#[allow(dead_code)]
struct LinuxStatx {
    stx_mask: u32,
    stx_blksize: u32,
    stx_attributes: u64,
    stx_nlink: u32,
    stx_uid: u32,
    stx_gid: u32,
    stx_mode: u16,
    __spare0: [u16; 1],
    stx_ino: u64,
    stx_size: u64,
    stx_blocks: u64,
    stx_attributes_mask: u64,
    stx_atime: LinuxStatxTimestamp,
    stx_btime: LinuxStatxTimestamp,
    stx_ctime: LinuxStatxTimestamp,
    stx_mtime: LinuxStatxTimestamp,
    stx_rdev_major: u32,
    stx_rdev_minor: u32,
    stx_dev_major: u32,
    stx_dev_minor: u32,
    stx_mnt_id: u64,
    stx_dio_mem_align: u32,
    stx_dio_offset_align: u32,
    stx_subvol: u64,
    stx_atomic_write_unit_min: u32,
    stx_atomic_write_unit_max: u32,
    stx_atomic_write_segments_max: u32,
    stx_dio_read_offset_align: u32,
    __spare3: [u64; 9],
}

const _: () = assert!(size_of::<LinuxStatxTimestamp>() == 16);
const _: () = assert!(size_of::<LinuxStatx>() == 256);
const _: () = assert!(offset_of!(LinuxStatx, stx_mask) == 0);
const _: () = assert!(offset_of!(LinuxStatx, stx_blksize) == 4);
const _: () = assert!(offset_of!(LinuxStatx, stx_nlink) == 16);
const _: () = assert!(offset_of!(LinuxStatx, stx_uid) == 20);
const _: () = assert!(offset_of!(LinuxStatx, stx_gid) == 24);
const _: () = assert!(offset_of!(LinuxStatx, stx_mode) == 28);
const _: () = assert!(offset_of!(LinuxStatx, stx_ino) == 32);
const _: () = assert!(offset_of!(LinuxStatx, stx_size) == 40);
const _: () = assert!(offset_of!(LinuxStatx, stx_blocks) == 48);

impl LinuxStatx {
    const fn zeroed() -> Self {
        let zero_ts = LinuxStatxTimestamp {
            tv_sec: 0,
            tv_nsec: 0,
            __reserved: 0,
        };
        Self {
            stx_mask: 0,
            stx_blksize: 0,
            stx_attributes: 0,
            stx_nlink: 0,
            stx_uid: 0,
            stx_gid: 0,
            stx_mode: 0,
            __spare0: [0; 1],
            stx_ino: 0,
            stx_size: 0,
            stx_blocks: 0,
            stx_attributes_mask: 0,
            stx_atime: zero_ts,
            stx_btime: zero_ts,
            stx_ctime: zero_ts,
            stx_mtime: zero_ts,
            stx_rdev_major: 0,
            stx_rdev_minor: 0,
            stx_dev_major: 0,
            stx_dev_minor: 0,
            stx_mnt_id: 0,
            stx_dio_mem_align: 0,
            stx_dio_offset_align: 0,
            stx_subvol: 0,
            stx_atomic_write_unit_min: 0,
            stx_atomic_write_unit_max: 0,
            stx_atomic_write_segments_max: 0,
            stx_dio_read_offset_align: 0,
            __spare3: [0; 9],
        }
    }
}

/// Header prefix of Linux `struct linux_dirent64` (`include/linux/dirent.h`).
#[repr(C)]
#[derive(Clone, Copy)]
#[allow(dead_code)]
struct LinuxDirent64Hdr {
    d_ino: u64,
    d_off: i64,
    d_reclen: u16,
    d_type: u8,
    d_name: [u8; 1],
}

const _: () = assert!(offset_of!(LinuxDirent64Hdr, d_ino) == 0);
const _: () = assert!(offset_of!(LinuxDirent64Hdr, d_off) == 8);
const _: () = assert!(offset_of!(LinuxDirent64Hdr, d_reclen) == 16);
const _: () = assert!(offset_of!(LinuxDirent64Hdr, d_type) == 18);
const _: () = assert!(offset_of!(LinuxDirent64Hdr, d_name) == 19);

/// 64-bit Linux `struct timespec` (`include/uapi/linux/time_types.h`).
#[repr(C)]
#[derive(Clone, Copy)]
struct LinuxTimespec {
    tv_sec: i64,
    tv_nsec: i64,
}

const _: () = assert!(size_of::<LinuxTimespec>() == 16);
const _: () = assert!(offset_of!(LinuxTimespec, tv_sec) == 0);
const _: () = assert!(offset_of!(LinuxTimespec, tv_nsec) == 8);
const _: () = assert!(size_of::<[LinuxTimespec; 2]>() == 32);

unsafe extern "C" {
    fn syscall(num: i64, ...) -> i64;
    fn fork() -> i32;
    fn pipe2(fds: *mut i32, flags: i32) -> i32;
    fn chdir(path: *const c_char) -> i32;
    fn umask(mask: u32) -> u32;
    #[link_name = "read"]
    fn host_read(fd: i32, buf: *mut c_void, count: usize) -> isize;
    #[link_name = "write"]
    fn host_write(fd: i32, buf: *const c_void, count: usize) -> isize;
    fn close(fd: i32) -> i32;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    fn geteuid() -> u32;
    fn getpagesize() -> i32;
    fn mmap(addr: *mut c_void, len: usize, prot: i32, flags: i32, fd: i32, off: i64) -> *mut c_void;
    fn mprotect(addr: *mut c_void, len: usize, prot: i32) -> i32;
    fn munmap(addr: *mut c_void, len: usize) -> i32;
    fn _exit(code: i32) -> !;
    fn __errno_location() -> *mut i32;
}

fn lean_diff_eval_bin() -> PathBuf {
    let repo_root = crate::default_repo_root();
    crate::ensure_diff_eval_bin(&repo_root, None).expect("ensure `diff_eval` binary")
}

fn lean_fs_ext_trace() -> Vec<i128> {
    let out = Command::new(lean_diff_eval_bin())
        .arg("--fs-ext-diff-trace")
        .output()
        .expect("execute `Arm64/Testing/.lake/build/bin/diff_eval --fs-ext-diff-trace`");
    assert!(
        out.status.success(),
        "diff_eval --fs-ext-diff-trace failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).expect("utf8 stdout from diff_eval");
    let mut lines = stdout.trim().lines();
    let vals_line = lines.next().expect("Lean fs-ext trace values line");
    assert!(
        lines.next().is_none(),
        "unexpected extra lines from diff_eval --fs-ext-diff-trace"
    );
    vals_line
        .split(',')
        .map(|s| s.parse::<i128>().expect("parse integer from Lean trace"))
        .collect()
}

fn count_dirents64(buf: &[u8], total_len: usize) -> usize {
    let mut off = 0usize;
    let mut count = 0usize;
    let reclen_off = offset_of!(LinuxDirent64Hdr, d_reclen);
    while off + reclen_off + 2 <= total_len && off + reclen_off + 2 <= buf.len() {
        let reclen = u16::from_ne_bytes([buf[off + reclen_off], buf[off + reclen_off + 1]]) as usize;
        if reclen == 0 || off + reclen > total_len {
            break;
        }
        count += 1;
        off += reclen;
    }
    count
}

fn host_kernel_version() -> (u32, u32) {
    let release = fs::read_to_string("/proc/sys/kernel/osrelease").unwrap_or_default();
    let mut nums = release
        .trim()
        .split(|c: char| !c.is_ascii_digit())
        .filter(|s| !s.is_empty())
        .map(|v| v.parse::<u32>());
    match (nums.next(), nums.next()) {
        (Some(Ok(major)), Some(Ok(minor))) => (major, minor),
        _ => (0, 0),
    }
}

/// Validates the 24-step (93-value) extended VFS syscall trace (`openat2`, `statx`, `getdents64`,
/// `pwrite64`, `pread64`, `ftruncate`, `fallocate`, `fsync`, `mkdirat`, `unlinkat`, `symlinkat`,
/// `readlinkat`, `renameat2`, `fchmod`, `fchmodat` with garbage 4th arg, `utimensat`) directly
/// between the live host Linux kernel (in an isolated `fork`ed child with `chdir` + `umask(0o022)`)
/// and Lean's `execSyscallDefault` evaluator (`diff_eval --fs-ext-diff-trace`).
#[test]
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
fn fs_ext_syscall_trace_matches_linux_kernel() {
    crate::host_assumptions::assert_host_linux_assumptions_once();
    // `openat2(2)` was introduced in Linux 5.6.
    let kver = host_kernel_version();
    if kver < (5, 6) {
        eprintln!(
            "skipping fs_ext_syscall_trace_matches_linux_kernel: host kernel {}.{} is older than 5.6",
            kver.0, kver.1
        );
        return;
    }

    // Host Linux syscall numbers (`x86_64` vs `aarch64`).
    #[cfg(target_arch = "x86_64")]
    const NR_CLOSE: i64 = 3;
    #[cfg(target_arch = "x86_64")]
    const NR_LSEEK: i64 = 8;
    #[cfg(target_arch = "x86_64")]
    const NR_PREAD64: i64 = 17;
    #[cfg(target_arch = "x86_64")]
    const NR_PWRITE64: i64 = 18;
    #[cfg(target_arch = "x86_64")]
    const NR_FSYNC: i64 = 74;
    #[cfg(target_arch = "x86_64")]
    const NR_FTRUNCATE: i64 = 77;
    #[cfg(target_arch = "x86_64")]
    const NR_FCHMOD: i64 = 91;
    #[cfg(target_arch = "x86_64")]
    const NR_GETDENTS64: i64 = 217;
    #[cfg(target_arch = "x86_64")]
    const NR_MKDIRAT: i64 = 258;
    #[cfg(target_arch = "x86_64")]
    const NR_UNLINKAT: i64 = 263;
    #[cfg(target_arch = "x86_64")]
    const NR_SYMLINKAT: i64 = 266;
    #[cfg(target_arch = "x86_64")]
    const NR_READLINKAT: i64 = 267;
    #[cfg(target_arch = "x86_64")]
    const NR_FCHMODAT: i64 = 268;
    #[cfg(target_arch = "x86_64")]
    const NR_UTIMENSAT: i64 = 280;
    #[cfg(target_arch = "x86_64")]
    const NR_FALLOCATE: i64 = 285;
    #[cfg(target_arch = "x86_64")]
    const NR_RENAMEAT2: i64 = 316;
    #[cfg(target_arch = "x86_64")]
    const NR_STATX: i64 = 332;
    #[cfg(target_arch = "x86_64")]
    const NR_OPENAT2: i64 = 437;

    #[cfg(target_arch = "aarch64")]
    const NR_MKDIRAT: i64 = 34;
    #[cfg(target_arch = "aarch64")]
    const NR_UNLINKAT: i64 = 35;
    #[cfg(target_arch = "aarch64")]
    const NR_SYMLINKAT: i64 = 36;
    #[cfg(target_arch = "aarch64")]
    const NR_FTRUNCATE: i64 = 46;
    #[cfg(target_arch = "aarch64")]
    const NR_FALLOCATE: i64 = 47;
    #[cfg(target_arch = "aarch64")]
    const NR_FCHMOD: i64 = 52;
    #[cfg(target_arch = "aarch64")]
    const NR_FCHMODAT: i64 = 53;
    #[cfg(target_arch = "aarch64")]
    const NR_CLOSE: i64 = 57;
    #[cfg(target_arch = "aarch64")]
    const NR_GETDENTS64: i64 = 61;
    #[cfg(target_arch = "aarch64")]
    const NR_LSEEK: i64 = 62;
    #[cfg(target_arch = "aarch64")]
    const NR_PREAD64: i64 = 67;
    #[cfg(target_arch = "aarch64")]
    const NR_PWRITE64: i64 = 68;
    #[cfg(target_arch = "aarch64")]
    const NR_READLINKAT: i64 = 78;
    #[cfg(target_arch = "aarch64")]
    const NR_FSYNC: i64 = 82;
    #[cfg(target_arch = "aarch64")]
    const NR_UTIMENSAT: i64 = 88;
    #[cfg(target_arch = "aarch64")]
    const NR_RENAMEAT2: i64 = 276;
    #[cfg(target_arch = "aarch64")]
    const NR_STATX: i64 = 291;
    #[cfg(target_arch = "aarch64")]
    const NR_OPENAT2: i64 = 437;

    // `O_DIRECTORY` and `O_NOFOLLOW` differ between `x86_64` (`asm-generic/fcntl.h`) and
    // `aarch64` (`arch/arm64/include/uapi/asm/fcntl.h`). The AArch64 values themselves are
    // independently verified by `aarch64_abi_probe_tests`.
    #[cfg(target_arch = "x86_64")]
    const HOST_O_DIRECTORY: u64 = 0x10000;
    #[cfg(target_arch = "x86_64")]
    const HOST_O_NOFOLLOW: u64 = 0x20000;
    #[cfg(target_arch = "aarch64")]
    const HOST_O_DIRECTORY: u64 = 0x4000;
    #[cfg(target_arch = "aarch64")]
    const HOST_O_NOFOLLOW: u64 = 0x8000;

    const O_RDONLY: u64 = 0;
    const O_RDWR: u64 = 2;
    const O_CREAT: u64 = 0x40;
    const O_EXCL: u64 = 0x80;
    const O_CLOEXEC: i32 = 0x80000;
    const O_PATH: u64 = 0x200000;

    const AT_FDCWD: i64 = -100;
    const AT_REMOVEDIR: u64 = 0x200;
    const AT_EMPTY_PATH: u64 = 0x1000;

    const RESOLVE_NO_SYMLINKS: u64 = 0x04;
    const RESOLVE_BENEATH: u64 = 0x08;
    const STATX_BASIC_STATS: u32 = 0x7ff;
    const RENAME_NOREPLACE: u64 = 1;
    const UTIME_NOW: i64 = 0x3fff_ffff;
    const UTIME_OMIT: i64 = 0x3fff_fffe;
    const SEEK_SET: u64 = 0;
    const SEEK_CUR: u64 = 1;
    const EINTR: i32 = 4;

    const NUM_RESULTS: usize = 93;
    const RESULT_BYTES: usize = NUM_RESULTS * size_of::<i128>();

    // Prefer `/dev/shm` (`tmpfs`, where `fallocate(0, 0, 4096)` allocates exactly 8 x 512B blocks
    // and empty directories have `stx_nlink = 2`) over `/tmp`.
    let tmp = tempfile::tempdir_in("/dev/shm")
        .or_else(|_| tempfile::tempdir())
        .expect("create tempdir");
    // Clear any inherited `S_ISGID` bit so `mkdirat("dir_a", 0o777)` yields `0o40755`.
    fs::set_permissions(tmp.path(), Permissions::from_mode(0o700))
        .expect("set tempdir mode 0700");
    let tmp_cstr = CString::new(tmp.path().as_os_str().as_bytes())
        .expect("tempdir path contains interior NUL");

    // Isolate `chdir(tmp)` and `umask(0o022)` in a single-threaded `fork`ed child so sibling
    // `cargo test` threads never race on process-global cwd or umask. Only async-signal-safe
    // syscalls and stack buffers are used inside the child.
    let kernel_vals: Vec<i128> = unsafe {
        let mut pipe_fds = [-1i32; 2];
        assert_eq!(pipe2(pipe_fds.as_mut_ptr(), O_CLOEXEC), 0, "pipe2 failed");
        let pid = fork();
        if pid < 0 {
            let err = *__errno_location();
            close(pipe_fds[0]);
            close(pipe_fds[1]);
            panic!("fork failed with errno {err}");
        }
        if pid == 0 {
            close(pipe_fds[0]);
            if chdir(tmp_cstr.as_ptr()) != 0 {
                _exit(10);
            }
            umask(0o022);

            let to_i128 = |r: i64| -> i128 {
                if r < 0 {
                    -(*__errno_location() as i128)
                } else {
                    r as i128
                }
            };
            let ok_fd = |v: i128| -> i128 { if v < 0 { v } else { 1 } };

            let p_f1 = c"f1".as_ptr();
            let p_esc = c"../escape".as_ptr();
            let p_empty = c"".as_ptr();
            let p_dir_a = c"dir_a".as_ptr();
            let p_dir_a_ch = c"dir_a/child".as_ptr();
            let p_sym = c"sym".as_ptr();
            let p_dot = c".".as_ptr();
            let p_f1_ren = c"f1_ren".as_ptr();
            let p_dir_b = c"dir_b".as_ptr();
            let p_dir_b_sub = c"dir_b/sub".as_ptr();
            let p_ro_f = c"ro_f".as_ptr();
            let p_missing = c"no_such_file".as_ptr();
            let hello = b"HELLO!";
            let z_byte = b"Z";

            let mut read_buf = [0u8; 64];
            let mut link_buf = [0u8; 32];
            let mut dent_buf = [0u8; 4096];

            // Step 1: `openat2` bad `usize = 16 < 24` -> `-EINVAL`
            let how_create = LinuxOpenHow {
                flags: O_RDWR | O_CREAT | O_EXCL,
                mode: 0o666,
                resolve: RESOLVE_BENEATH,
            };
            let r1 = to_i128(syscall(
                NR_OPENAT2,
                AT_FDCWD,
                p_f1,
                &how_create as *const LinuxOpenHow,
                16usize,
            ));

            // Step 2: `openat2` create `"f1"` (`O_RDWR|O_CREAT|O_EXCL`, `0o666` & ~`0o022` -> `0o644`)
            let fd1_raw = to_i128(syscall(
                NR_OPENAT2,
                AT_FDCWD,
                p_f1,
                &how_create as *const LinuxOpenHow,
                size_of::<LinuxOpenHow>(),
            ));
            let fd1 = fd1_raw as i64;

            // Step 3: `openat2` `RESOLVE_BENEATH` escape `"../escape"` -> `-EXDEV`
            let how_beneath = LinuxOpenHow {
                flags: O_RDONLY,
                mode: 0,
                resolve: RESOLVE_BENEATH,
            };
            let r3 = to_i128(syscall(
                NR_OPENAT2,
                AT_FDCWD,
                p_esc,
                &how_beneath as *const LinuxOpenHow,
                size_of::<LinuxOpenHow>(),
            ));

            // Step 4: `fallocate(fd1, 0, 0, 0)` -> `-EINVAL`
            let r4 = to_i128(syscall(NR_FALLOCATE, fd1, 0i64, 0i64, 0i64));
            // Step 5: `fallocate(fd1, 0, 0, 4096)` -> `0`
            let r5 = to_i128(syscall(NR_FALLOCATE, fd1, 0i64, 0i64, 4096i64));
            // Step 6: `pwrite64(fd1, "HELLO!", 6, -1)` -> `-EINVAL`
            let r6 = to_i128(syscall(NR_PWRITE64, fd1, hello.as_ptr(), 6usize, -1i64));

            // Step 7: `pwrite64` @4 -> 6, `lseek(SEEK_CUR)` -> 0, `pread64` @4 -> 6 ("H..!")
            let r7a = to_i128(syscall(NR_PWRITE64, fd1, hello.as_ptr(), 6usize, 4i64));
            let r7b = to_i128(syscall(NR_LSEEK, fd1, 0i64, SEEK_CUR));
            let r7c = to_i128(syscall(NR_PREAD64, fd1, read_buf.as_mut_ptr(), 6usize, 4i64));
            let p7_first = read_buf[0] as i128;
            let p7_last = read_buf[5] as i128;

            // Step 8: `fsync(fd1)` -> `0`
            let r8 = to_i128(syscall(NR_FSYNC, fd1));

            // Step 9: `statx(fd1, "", AT_EMPTY_PATH, STATX_BASIC_STATS, &stx)`
            let mut stx = LinuxStatx::zeroed();
            let r9 = to_i128(syscall(
                NR_STATX,
                fd1,
                p_empty,
                AT_EMPTY_PATH,
                STATX_BASIC_STATS as u64,
                &mut stx as *mut LinuxStatx,
            ));
            let stx9_mask = (stx.stx_mask & STATX_BASIC_STATS) as i128;
            let stx9_mode = stx.stx_mode as i128;
            let stx9_nlink = stx.stx_nlink as i128;
            let stx9_size = stx.stx_size as i128;
            let stx9_blocks = stx.stx_blocks as i128;
            let stx9_ino = stx.stx_ino;
            let stx9_ino_nz = if stx9_ino != 0 { 1i128 } else { 0i128 };

            // Step 10: `fchmod(fd1, 0o600)` -> `0`, verify via `statx`
            let r10a = to_i128(syscall(NR_FCHMOD, fd1, 0o600u64));
            stx = LinuxStatx::zeroed();
            let _ = syscall(
                NR_STATX,
                fd1,
                p_empty,
                AT_EMPTY_PATH,
                STATX_BASIC_STATS as u64,
                &mut stx as *mut LinuxStatx,
            );
            let stx10_mode = stx.stx_mode as i128;

            // Step 11: raw `fchmodat(AT_FDCWD, "f1", 0o640, 0xdeadbeef)` (garbage 4th arg ignored)
            let r11a = to_i128(syscall(NR_FCHMODAT, AT_FDCWD, p_f1, 0o640u64, 0xdead_beefu64));
            stx = LinuxStatx::zeroed();
            let _ = syscall(
                NR_STATX,
                AT_FDCWD,
                p_f1,
                0u64,
                STATX_BASIC_STATS as u64,
                &mut stx as *mut LinuxStatx,
            );
            let stx11_mode = stx.stx_mode as i128;

            // Step 12: `mkdirat("dir_a", 0o777)` -> `0`, `statx("dir_a")` (`0o40755`, `nlink=2`)
            let r12a = to_i128(syscall(NR_MKDIRAT, AT_FDCWD, p_dir_a, 0o777u64));
            stx = LinuxStatx::zeroed();
            let _ = syscall(
                NR_STATX,
                AT_FDCWD,
                p_dir_a,
                0u64,
                STATX_BASIC_STATS as u64,
                &mut stx as *mut LinuxStatx,
            );
            let stx12_mode = stx.stx_mode as i128;
            let stx12_nlink = stx.stx_nlink as i128;

            // Step 13: `mkdirat("dir_a/child", 0o755)` -> `0`, duplicate `"dir_a"` -> `-EEXIST`
            let r13a = to_i128(syscall(NR_MKDIRAT, AT_FDCWD, p_dir_a_ch, 0o755u64));
            let r13b = to_i128(syscall(NR_MKDIRAT, AT_FDCWD, p_dir_a, 0o755u64));

            // Step 14: `unlinkat` (`-EISDIR`, `-ENOTEMPTY`, `AT_REMOVEDIR` on child -> `0`)
            let r14a = to_i128(syscall(NR_UNLINKAT, AT_FDCWD, p_dir_a, 0u64));
            let r14b = to_i128(syscall(NR_UNLINKAT, AT_FDCWD, p_dir_a, AT_REMOVEDIR));
            let r14c = to_i128(syscall(NR_UNLINKAT, AT_FDCWD, p_dir_a_ch, AT_REMOVEDIR));

            // Step 15: `symlinkat("f1", AT_FDCWD, "sym")` -> `0`, duplicate -> `-EEXIST`
            let r15a = to_i128(syscall(NR_SYMLINKAT, p_f1, AT_FDCWD, p_sym));
            let r15b = to_i128(syscall(NR_SYMLINKAT, p_f1, AT_FDCWD, p_sym));

            // Step 16: `readlinkat` concrete, truncated, non-symlink, `bufsiz=0`, `bufsiz=-1`
            let r16a = to_i128(syscall(
                NR_READLINKAT,
                AT_FDCWD,
                p_sym,
                link_buf.as_mut_ptr(),
                16i64,
            ));
            let rl_b0 = link_buf[0] as i128;
            let rl_b1 = link_buf[1] as i128;
            let r16b = to_i128(syscall(
                NR_READLINKAT,
                AT_FDCWD,
                p_sym,
                link_buf.as_mut_ptr().add(16),
                1i64,
            ));
            let rl_t0 = link_buf[16] as i128;
            let r16c = to_i128(syscall(
                NR_READLINKAT,
                AT_FDCWD,
                p_f1,
                link_buf.as_mut_ptr(),
                16i64,
            ));
            let r16d = to_i128(syscall(
                NR_READLINKAT,
                AT_FDCWD,
                p_sym,
                link_buf.as_mut_ptr(),
                0i64,
            ));
            let r16e = to_i128(syscall(
                NR_READLINKAT,
                AT_FDCWD,
                p_sym,
                link_buf.as_mut_ptr(),
                -1i64,
            ));

            // Step 17: `openat2("sym", O_RDONLY, RESOLVE_NO_SYMLINKS)` -> `-ELOOP`
            let how_nosym = LinuxOpenHow {
                flags: O_RDONLY,
                mode: 0,
                resolve: RESOLVE_NO_SYMLINKS,
            };
            let r17 = to_i128(syscall(
                NR_OPENAT2,
                AT_FDCWD,
                p_sym,
                &how_nosym as *const LinuxOpenHow,
                size_of::<LinuxOpenHow>(),
            ));

            // Step 18: `openat2("sym", O_PATH | O_NOFOLLOW)`, `statx`, `fsync` (`-EBADF`), `close`
            let how_opath = LinuxOpenHow {
                flags: O_PATH | HOST_O_NOFOLLOW,
                mode: 0,
                resolve: 0,
            };
            let sym_fd_raw = to_i128(syscall(
                NR_OPENAT2,
                AT_FDCWD,
                p_sym,
                &how_opath as *const LinuxOpenHow,
                size_of::<LinuxOpenHow>(),
            ));
            let sym_fd = sym_fd_raw as i64;
            stx = LinuxStatx::zeroed();
            let r18b = to_i128(syscall(
                NR_STATX,
                sym_fd,
                p_empty,
                AT_EMPTY_PATH,
                STATX_BASIC_STATS as u64,
                &mut stx as *mut LinuxStatx,
            ));
            let stx18_mode = stx.stx_mode as i128;
            let stx18_nlink = stx.stx_nlink as i128;
            let stx18_size = stx.stx_size as i128;
            let r18c = to_i128(syscall(NR_FSYNC, sym_fd));
            let r18d = to_i128(syscall(NR_CLOSE, sym_fd));

            // Step 19: `openat2(".", O_RDONLY | O_DIRECTORY, RESOLVE_BENEATH)`, `fsync(dir_fd)`
            let how_dir = LinuxOpenHow {
                flags: O_RDONLY | HOST_O_DIRECTORY,
                mode: 0,
                resolve: RESOLVE_BENEATH,
            };
            let dir_fd_raw = to_i128(syscall(
                NR_OPENAT2,
                AT_FDCWD,
                p_dot,
                &how_dir as *const LinuxOpenHow,
                size_of::<LinuxOpenHow>(),
            ));
            let dir_fd = dir_fd_raw as i64;
            let r19b = to_i128(syscall(NR_FSYNC, dir_fd));

            // Step 20: `getdents64` small buf (`-EINVAL`), full read (`128`B, `5` entries), EOF,
            // `lseek(0, SEEK_SET)` rewind, re-read (`128`B), `close`
            let r20a = to_i128(syscall(NR_GETDENTS64, dir_fd, dent_buf.as_mut_ptr(), 16usize));
            let r20b = to_i128(syscall(
                NR_GETDENTS64,
                dir_fd,
                dent_buf.as_mut_ptr(),
                dent_buf.len(),
            ));
            let dent_cnt = if r20b > 0 {
                count_dirents64(&dent_buf, r20b as usize) as i128
            } else {
                0
            };
            let r20c = to_i128(syscall(
                NR_GETDENTS64,
                dir_fd,
                dent_buf.as_mut_ptr(),
                dent_buf.len(),
            ));
            let r20d = to_i128(syscall(NR_LSEEK, dir_fd, 0i64, SEEK_SET));
            let r20e = to_i128(syscall(
                NR_GETDENTS64,
                dir_fd,
                dent_buf.as_mut_ptr(),
                dent_buf.len(),
            ));
            let r20f = to_i128(syscall(NR_CLOSE, dir_fd));

            // Step 21: `renameat2` (`RENAME_NOREPLACE` existing -> `-EEXIST`, file rename + inode
            // stability, dir rename, self-subtree -> `-EINVAL`, rmdir)
            let r21a = to_i128(syscall(
                NR_RENAMEAT2,
                AT_FDCWD,
                p_f1,
                AT_FDCWD,
                p_sym,
                RENAME_NOREPLACE,
            ));
            let r21b = to_i128(syscall(
                NR_RENAMEAT2,
                AT_FDCWD,
                p_f1,
                AT_FDCWD,
                p_f1_ren,
                RENAME_NOREPLACE,
            ));
            stx = LinuxStatx::zeroed();
            let r21c = to_i128(syscall(
                NR_STATX,
                fd1,
                p_empty,
                AT_EMPTY_PATH,
                STATX_BASIC_STATS as u64,
                &mut stx as *mut LinuxStatx,
            ));
            let stx21_ino_eq = if stx.stx_ino == stx9_ino { 1i128 } else { 0i128 };
            let stx21_nlink = stx.stx_nlink as i128;
            let stx21_size = stx.stx_size as i128;
            let stx21_blocks = stx.stx_blocks as i128;
            let r21d = to_i128(syscall(NR_RENAMEAT2, AT_FDCWD, p_dir_a, AT_FDCWD, p_dir_b, 0u64));
            let r21e = to_i128(syscall(
                NR_RENAMEAT2,
                AT_FDCWD,
                p_dir_b,
                AT_FDCWD,
                p_dir_b_sub,
                0u64,
            ));
            let r21f = to_i128(syscall(NR_UNLINKAT, AT_FDCWD, p_dir_b, AT_REMOVEDIR));

            // Step 22: unlink `"f1_ren"` while `fd1` is open -> `nlink = 0`, inode preserved, I/O works
            let r22a = to_i128(syscall(NR_UNLINKAT, AT_FDCWD, p_f1_ren, 0u64));
            stx = LinuxStatx::zeroed();
            let r22b = to_i128(syscall(
                NR_STATX,
                fd1,
                p_empty,
                AT_EMPTY_PATH,
                STATX_BASIC_STATS as u64,
                &mut stx as *mut LinuxStatx,
            ));
            let stx22_ino_eq = if stx.stx_ino == stx9_ino { 1i128 } else { 0i128 };
            let stx22_nlink = stx.stx_nlink as i128;
            let stx22_size = stx.stx_size as i128;
            let stx22_blocks = stx.stx_blocks as i128;
            let r22c = to_i128(syscall(NR_PWRITE64, fd1, z_byte.as_ptr(), 1usize, 4i64));
            let r22d = to_i128(syscall(NR_PREAD64, fd1, read_buf.as_mut_ptr(), 2usize, 4i64));
            let u_b0 = read_buf[0] as i128;
            let u_b1 = read_buf[1] as i128;

            // Step 23: `ftruncate` (`-1`, `10`, `0` with `stx_blocks = 0`), `close(fd1)`,
            // read-only `ftruncate` -> `-EINVAL`
            let r23a = to_i128(syscall(NR_FTRUNCATE, fd1, -1i64));
            let r23b = to_i128(syscall(NR_FTRUNCATE, fd1, 10i64));
            stx = LinuxStatx::zeroed();
            let _ = syscall(
                NR_STATX,
                fd1,
                p_empty,
                AT_EMPTY_PATH,
                STATX_BASIC_STATS as u64,
                &mut stx as *mut LinuxStatx,
            );
            let stx23c_size = stx.stx_size as i128;
            let r23d = to_i128(syscall(NR_FTRUNCATE, fd1, 0i64));
            stx = LinuxStatx::zeroed();
            let _ = syscall(
                NR_STATX,
                fd1,
                p_empty,
                AT_EMPTY_PATH,
                STATX_BASIC_STATS as u64,
                &mut stx as *mut LinuxStatx,
            );
            let stx23e_size = stx.stx_size as i128;
            let stx23e_blocks = stx.stx_blocks as i128;
            let r23f = to_i128(syscall(NR_CLOSE, fd1));
            let how_ro = LinuxOpenHow {
                flags: O_RDONLY | O_CREAT | O_EXCL,
                mode: 0o644,
                resolve: 0,
            };
            let ro_fd_raw = to_i128(syscall(
                NR_OPENAT2,
                AT_FDCWD,
                p_ro_f,
                &how_ro as *const LinuxOpenHow,
                size_of::<LinuxOpenHow>(),
            ));
            let ro_fd = ro_fd_raw as i64;
            let r23h = to_i128(syscall(NR_FTRUNCATE, ro_fd, 4i64));
            let r23i = to_i128(syscall(NR_CLOSE, ro_fd));

            // Step 24: `utimensat` (`UTIME_OMIT`/`UTIME_OMIT` short-circuit before path/flag checks,
            // invalid `tv_nsec`, valid `UTIME_NOW`/`UTIME_OMIT`), cleanup unlinks
            let ts_both_omit = [
                LinuxTimespec {
                    tv_sec: 0,
                    tv_nsec: UTIME_OMIT,
                },
                LinuxTimespec {
                    tv_sec: 0,
                    tv_nsec: UTIME_OMIT,
                },
            ];
            let ts_bad_nsec = [
                LinuxTimespec {
                    tv_sec: 0,
                    tv_nsec: 1_000_000_000,
                },
                LinuxTimespec {
                    tv_sec: 0,
                    tv_nsec: UTIME_OMIT,
                },
            ];
            let ts_valid = [
                LinuxTimespec {
                    tv_sec: 0,
                    tv_nsec: UTIME_NOW,
                },
                LinuxTimespec {
                    tv_sec: 0,
                    tv_nsec: UTIME_OMIT,
                },
            ];
            let r24a = to_i128(syscall(
                NR_UTIMENSAT,
                AT_FDCWD,
                p_missing,
                ts_both_omit.as_ptr(),
                0x1234u64,
            ));
            let r24b = to_i128(syscall(
                NR_UTIMENSAT,
                AT_FDCWD,
                p_ro_f,
                ts_bad_nsec.as_ptr(),
                0u64,
            ));
            let r24c = to_i128(syscall(
                NR_UTIMENSAT,
                AT_FDCWD,
                p_ro_f,
                ts_valid.as_ptr(),
                0u64,
            ));
            let r24d = to_i128(syscall(NR_UNLINKAT, AT_FDCWD, p_sym, 0u64));
            let r24e = to_i128(syscall(NR_UNLINKAT, AT_FDCWD, p_ro_f, 0u64));

            let results: [i128; NUM_RESULTS] = [
                r1,
                ok_fd(fd1_raw),
                r3,
                r4,
                r5,
                r6,
                r7a,
                r7b,
                r7c,
                p7_first,
                p7_last,
                r8,
                r9,
                stx9_mask,
                stx9_mode,
                stx9_nlink,
                stx9_size,
                stx9_blocks,
                stx9_ino_nz,
                r10a,
                stx10_mode,
                r11a,
                stx11_mode,
                r12a,
                stx12_mode,
                stx12_nlink,
                r13a,
                r13b,
                r14a,
                r14b,
                r14c,
                r15a,
                r15b,
                r16a,
                rl_b0,
                rl_b1,
                r16b,
                rl_t0,
                r16c,
                r16d,
                r16e,
                r17,
                ok_fd(sym_fd_raw),
                r18b,
                stx18_mode,
                stx18_nlink,
                stx18_size,
                r18c,
                r18d,
                ok_fd(dir_fd_raw),
                r19b,
                r20a,
                r20b,
                dent_cnt,
                r20c,
                r20d,
                r20e,
                r20f,
                r21a,
                r21b,
                r21c,
                stx21_ino_eq,
                stx21_nlink,
                stx21_size,
                stx21_blocks,
                r21d,
                r21e,
                r21f,
                r22a,
                r22b,
                stx22_ino_eq,
                stx22_nlink,
                stx22_size,
                stx22_blocks,
                r22c,
                r22d,
                u_b0,
                u_b1,
                r23a,
                r23b,
                stx23c_size,
                r23d,
                stx23e_size,
                stx23e_blocks,
                r23f,
                ok_fd(ro_fd_raw),
                r23h,
                r23i,
                r24a,
                r24b,
                r24c,
                r24d,
                r24e,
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
                    _exit(13);
                }
                if n == 0 {
                    _exit(14);
                }
                written += n as usize;
            }
            close(pipe_fds[1]);
            _exit(0);
        }

        close(pipe_fds[1]);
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
            assert_eq!(w, pid, "waitpid for fs-ext probe child failed");
            break;
        }
        assert_eq!(
            status, 0,
            "fs-ext probe child exited abnormally (raw wait status = {status:#x})"
        );
        assert_eq!(got, buf.len(), "short read from fs-ext probe child pipe");
        buf.chunks_exact(size_of::<i128>())
            .map(|c| i128::from_ne_bytes(c.try_into().expect("16-byte i128 chunk")))
            .collect()
    };

    let lean_vals = lean_fs_ext_trace();
    assert_eq!(
        kernel_vals.len(),
        NUM_RESULTS,
        "expected {NUM_RESULTS} host values"
    );
    assert_eq!(
        kernel_vals, lean_vals,
        "host Linux kernel extended FS syscall trace diverged from Lean execSyscallDefault"
    );
}

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
fn parse_dirents64_order_independent(buf: &[u8], total_len: usize) -> Vec<(u64, u8, String)> {
    let mut off = 0usize;
    let mut entries = Vec::new();
    while off < total_len {
        assert!(
            off + 19 < total_len && off + 19 < buf.len(),
            "truncated linux_dirent64 header at offset {off} (total_len={total_len})"
        );
        let d_ino = u64::from_ne_bytes(buf[off..off + 8].try_into().expect("d_ino bytes"));
        let d_reclen =
            u16::from_ne_bytes([buf[off + 16], buf[off + 17]]) as usize;
        let d_type = buf[off + 18];
        assert!(
            d_reclen >= 24 && d_reclen.is_multiple_of(8) && off + d_reclen <= total_len,
            "invalid linux_dirent64 d_reclen={d_reclen} at offset {off} (total_len={total_len})"
        );
        let name_slice = &buf[off + 19..off + d_reclen];
        let nul_pos = name_slice
            .iter()
            .position(|&b| b == 0)
            .expect("linux_dirent64 d_name missing NUL terminator");
        let name = String::from_utf8(name_slice[..nul_pos].to_vec())
            .expect("non-UTF-8 test dirent name");
        let expected_reclen = (19 + nul_pos + 1).div_ceil(8) * 8;
        assert_eq!(
            d_reclen, expected_reclen,
            "d_reclen mismatch for {name:?}: got {d_reclen}, expected {expected_reclen}"
        );
        entries.push((d_ino, d_type, name));
        off += d_reclen;
    }
    entries
}

/// Validates relational, order-independent `getdents64(2)` semantics (`AsmCore.execGetdents64Rel`
/// / `dirEntriesSpec`) against the live host Linux kernel:
/// - checks multiset equality of `(d_ino, d_type, d_name)` without pinning directory order or
///   `d_off` cookies,
/// - validates 8-byte aligned `d_reclen` and NUL termination,
/// - checks small-buffer `-EINVAL`, EOF `0`, `lseek(0, SEEK_SET)` rewind + re-read,
/// - checks `-ENOTDIR` on regular files, `-EBADF` on `O_PATH` and `-1`, and `-ENOENT` on unlinked
///   open directories (`IS_DEADDIR`).
#[test]
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
fn getdents64_relational_order_independent_matches_linux_kernel() {
    crate::host_assumptions::assert_host_linux_assumptions_once();
    #[cfg(target_arch = "x86_64")]
    const NR_CLOSE: i64 = 3;
    #[cfg(target_arch = "x86_64")]
    const NR_LSEEK: i64 = 8;
    #[cfg(target_arch = "x86_64")]
    const NR_GETDENTS64: i64 = 217;
    #[cfg(target_arch = "x86_64")]
    const NR_OPENAT: i64 = 257;
    #[cfg(target_arch = "x86_64")]
    const NR_MKDIRAT: i64 = 258;
    #[cfg(target_arch = "x86_64")]
    const NR_UNLINKAT: i64 = 263;
    #[cfg(target_arch = "x86_64")]
    const NR_SYMLINKAT: i64 = 266;
    #[cfg(target_arch = "x86_64")]
    const NR_STATX: i64 = 332;

    #[cfg(target_arch = "aarch64")]
    const NR_MKDIRAT: i64 = 34;
    #[cfg(target_arch = "aarch64")]
    const NR_UNLINKAT: i64 = 35;
    #[cfg(target_arch = "aarch64")]
    const NR_SYMLINKAT: i64 = 36;
    #[cfg(target_arch = "aarch64")]
    const NR_OPENAT: i64 = 56;
    #[cfg(target_arch = "aarch64")]
    const NR_CLOSE: i64 = 57;
    #[cfg(target_arch = "aarch64")]
    const NR_GETDENTS64: i64 = 61;
    #[cfg(target_arch = "aarch64")]
    const NR_LSEEK: i64 = 62;
    #[cfg(target_arch = "aarch64")]
    const NR_STATX: i64 = 291;

    #[cfg(target_arch = "x86_64")]
    const HOST_O_DIRECTORY: u64 = 0x10000;
    #[cfg(target_arch = "aarch64")]
    const HOST_O_DIRECTORY: u64 = 0x4000;

    const O_RDONLY: u64 = 0;
    const O_RDWR: u64 = 2;
    const O_CREAT: u64 = 0x40;
    const O_EXCL: u64 = 0x80;
    const O_CLOEXEC: i32 = 0x80000;
    const O_PATH: u64 = 0x200000;
    const AT_FDCWD: i64 = -100;
    const AT_SYMLINK_NOFOLLOW: u64 = 0x100;
    const AT_REMOVEDIR: u64 = 0x200;
    const STATX_BASIC_STATS: u64 = 0x7ff;
    const SEEK_SET: u64 = 0;
    const DT_DIR: u8 = 4;
    const DT_REG: u8 = 8;
    const DT_LNK: u8 = 10;
    const EINTR: i32 = 4;

    const META_COUNT: usize = 15;
    const DENT_CAP: usize = 1024;
    const META_BYTES: usize = META_COUNT * size_of::<i128>();
    const WIRE_BYTES: usize = META_BYTES + 2 * DENT_CAP;

    let tmp = tempfile::tempdir_in("/dev/shm")
        .or_else(|_| tempfile::tempdir())
        .expect("create tempdir");
    let tmp_cstr = CString::new(tmp.path().as_os_str().as_bytes())
        .expect("tempdir path contains interior NUL");

    let wire: Vec<u8> = unsafe {
        let mut pipe_fds = [-1i32; 2];
        assert_eq!(pipe2(pipe_fds.as_mut_ptr(), O_CLOEXEC), 0, "pipe2 failed");
        let pid = fork();
        if pid < 0 {
            let err = *__errno_location();
            close(pipe_fds[0]);
            close(pipe_fds[1]);
            panic!("fork failed with errno {err}");
        }
        if pid == 0 {
            close(pipe_fds[0]);
            if chdir(tmp_cstr.as_ptr()) != 0 {
                _exit(10);
            }
            umask(0o022);

            let to_i128 = |r: i64| -> i128 {
                if r < 0 {
                    -(*__errno_location() as i128)
                } else {
                    r as i128
                }
            };

            let _ = syscall(NR_MKDIRAT, AT_FDCWD, c"sub".as_ptr(), 0o755u64);
            let f_fd = to_i128(syscall(
                NR_OPENAT,
                AT_FDCWD,
                c"alpha".as_ptr(),
                O_RDWR | O_CREAT | O_EXCL,
                0o644u64,
            ));
            let _ = syscall(NR_SYMLINKAT, c"alpha".as_ptr(), AT_FDCWD, c"lnk".as_ptr());

            let mut stx = LinuxStatx::zeroed();
            let _ = syscall(
                NR_STATX,
                AT_FDCWD,
                c".".as_ptr(),
                0u64,
                STATX_BASIC_STATS,
                &mut stx as *mut LinuxStatx,
            );
            let ino_dot = stx.stx_ino as i128;
            stx = LinuxStatx::zeroed();
            let _ = syscall(
                NR_STATX,
                AT_FDCWD,
                c"..".as_ptr(),
                0u64,
                STATX_BASIC_STATS,
                &mut stx as *mut LinuxStatx,
            );
            let ino_dotdot = stx.stx_ino as i128;
            stx = LinuxStatx::zeroed();
            let _ = syscall(
                NR_STATX,
                AT_FDCWD,
                c"sub".as_ptr(),
                0u64,
                STATX_BASIC_STATS,
                &mut stx as *mut LinuxStatx,
            );
            let ino_sub = stx.stx_ino as i128;
            stx = LinuxStatx::zeroed();
            let _ = syscall(
                NR_STATX,
                AT_FDCWD,
                c"alpha".as_ptr(),
                0u64,
                STATX_BASIC_STATS,
                &mut stx as *mut LinuxStatx,
            );
            let ino_alpha = stx.stx_ino as i128;
            stx = LinuxStatx::zeroed();
            let _ = syscall(
                NR_STATX,
                AT_FDCWD,
                c"lnk".as_ptr(),
                AT_SYMLINK_NOFOLLOW,
                STATX_BASIC_STATS,
                &mut stx as *mut LinuxStatx,
            );
            let ino_lnk = stx.stx_ino as i128;

            let dir_fd = to_i128(syscall(
                NR_OPENAT,
                AT_FDCWD,
                c".".as_ptr(),
                O_RDONLY | HOST_O_DIRECTORY,
                0u64,
            ));
            let opath_fd = to_i128(syscall(
                NR_OPENAT,
                AT_FDCWD,
                c".".as_ptr(),
                O_PATH | HOST_O_DIRECTORY,
                0u64,
            ));

            let mut dent1 = [0u8; DENT_CAP];
            let mut dent2 = [0u8; DENT_CAP];

            // Error paths: invalid fd (`-EBADF`), regular file (`-ENOTDIR`), `O_PATH` (`-EBADF`),
            // small buffer (`-EINVAL`).
            let r_ebadf = to_i128(syscall(NR_GETDENTS64, -1i64, dent1.as_mut_ptr(), DENT_CAP));
            let r_enotdir = to_i128(syscall(
                NR_GETDENTS64,
                f_fd as i64,
                dent1.as_mut_ptr(),
                DENT_CAP,
            ));
            let r_opath = to_i128(syscall(
                NR_GETDENTS64,
                opath_fd as i64,
                dent1.as_mut_ptr(),
                DENT_CAP,
            ));
            let r_small = to_i128(syscall(NR_GETDENTS64, dir_fd as i64, dent1.as_mut_ptr(), 16usize));

            // Full read pass 1 (looping until EOF).
            let mut total1 = 0usize;
            loop {
                let n = to_i128(syscall(
                    NR_GETDENTS64,
                    dir_fd as i64,
                    dent1.as_mut_ptr().add(total1),
                    DENT_CAP - total1,
                ));
                if n <= 0 {
                    if n < 0 {
                        _exit(11);
                    }
                    break;
                }
                total1 += n as usize;
            }
            let r_eof = to_i128(syscall(
                NR_GETDENTS64,
                dir_fd as i64,
                dent2.as_mut_ptr(),
                DENT_CAP,
            ));
            let r_lseek = to_i128(syscall(NR_LSEEK, dir_fd as i64, 0i64, SEEK_SET));

            // Rewind + full read pass 2.
            let mut total2 = 0usize;
            loop {
                let n = to_i128(syscall(
                    NR_GETDENTS64,
                    dir_fd as i64,
                    dent2.as_mut_ptr().add(total2),
                    DENT_CAP - total2,
                ));
                if n <= 0 {
                    if n < 0 {
                        _exit(12);
                    }
                    break;
                }
                total2 += n as usize;
            }

            // Unlinked open directory (`IS_DEADDIR`) -> `-ENOENT`.
            let sub_fd = to_i128(syscall(
                NR_OPENAT,
                AT_FDCWD,
                c"sub".as_ptr(),
                O_RDONLY | HOST_O_DIRECTORY,
                0u64,
            ));
            let r_rmdir_sub = to_i128(syscall(NR_UNLINKAT, AT_FDCWD, c"sub".as_ptr(), AT_REMOVEDIR));
            let mut dead_buf = [0u8; 256];
            let r_deaddir = to_i128(syscall(
                NR_GETDENTS64,
                sub_fd as i64,
                dead_buf.as_mut_ptr(),
                dead_buf.len(),
            ));

            let _ = syscall(NR_CLOSE, sub_fd as i64);
            let _ = syscall(NR_CLOSE, opath_fd as i64);
            let _ = syscall(NR_CLOSE, dir_fd as i64);
            let _ = syscall(NR_CLOSE, f_fd as i64);

            let meta: [i128; META_COUNT] = [
                ino_dot,
                ino_dotdot,
                ino_sub,
                ino_alpha,
                ino_lnk,
                r_ebadf,
                r_enotdir,
                r_opath,
                r_small,
                total1 as i128,
                r_eof,
                r_lseek,
                total2 as i128,
                r_rmdir_sub,
                r_deaddir,
            ];

            let mut wire = [0u8; WIRE_BYTES];
            for (chunk, &val) in wire[..META_BYTES]
                .chunks_exact_mut(size_of::<i128>())
                .zip(&meta)
            {
                chunk.copy_from_slice(&val.to_ne_bytes());
            }
            wire[META_BYTES..META_BYTES + DENT_CAP].copy_from_slice(&dent1);
            wire[META_BYTES + DENT_CAP..].copy_from_slice(&dent2);

            let mut written = 0usize;
            while written < wire.len() {
                let n = host_write(
                    pipe_fds[1],
                    wire.as_ptr().add(written).cast::<c_void>(),
                    wire.len() - written,
                );
                if n < 0 {
                    if *__errno_location() == EINTR {
                        continue;
                    }
                    _exit(13);
                }
                if n == 0 {
                    _exit(14);
                }
                written += n as usize;
            }
            close(pipe_fds[1]);
            _exit(0);
        }

        close(pipe_fds[1]);
        let mut wire = vec![0u8; WIRE_BYTES];
        let mut got = 0usize;
        while got < wire.len() {
            let n = host_read(
                pipe_fds[0],
                wire.as_mut_ptr().add(got).cast::<c_void>(),
                wire.len() - got,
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
            assert_eq!(w, pid, "waitpid for getdents64 child failed");
            break;
        }
        assert_eq!(status, 0, "getdents64 child exited abnormally ({status:#x})");
        assert_eq!(got, wire.len(), "short read from getdents64 child pipe");
        wire
    };

    let meta: Vec<i128> = wire[..META_BYTES]
        .chunks_exact(size_of::<i128>())
        .map(|c| i128::from_ne_bytes(c.try_into().expect("i128 chunk")))
        .collect();
    let ino_dot = meta[0] as u64;
    let ino_dotdot = meta[1] as u64;
    let ino_sub = meta[2] as u64;
    let ino_alpha = meta[3] as u64;
    let ino_lnk = meta[4] as u64;

    assert_eq!(meta[5], -9, "getdents64(-1) should return -EBADF");
    assert_eq!(meta[6], -20, "getdents64(file) should return -ENOTDIR");
    assert_eq!(meta[7], -9, "getdents64(O_PATH) should return -EBADF");
    assert_eq!(meta[8], -22, "getdents64(count=16) should return -EINVAL");
    let total1 = meta[9] as usize;
    assert_eq!(meta[10], 0, "getdents64 at EOF should return 0");
    assert_eq!(meta[11], 0, "lseek(dir_fd, 0, SEEK_SET) should return 0");
    let total2 = meta[12] as usize;
    assert_eq!(meta[13], 0, "unlinkat(sub, AT_REMOVEDIR) should return 0");
    assert_eq!(
        meta[14], -2,
        "getdents64 on unlinked open directory should return -ENOENT"
    );
    assert_eq!(total1, 128, "expected 128 total dirent bytes for 5 entries");
    assert_eq!(total2, total1, "rewound getdents64 should return same byte total");

    let mut expected = vec![
        (ino_dot, DT_DIR, ".".to_string()),
        (ino_dotdot, DT_DIR, "..".to_string()),
        (ino_sub, DT_DIR, "sub".to_string()),
        (ino_alpha, DT_REG, "alpha".to_string()),
        (ino_lnk, DT_LNK, "lnk".to_string()),
    ];
    expected.sort();

    let mut pass1 = parse_dirents64_order_independent(&wire[META_BYTES..META_BYTES + DENT_CAP], total1);
    pass1.sort();
    assert_eq!(
        pass1, expected,
        "order-independent getdents64 pass 1 multiset diverged from dirEntriesSpec"
    );

    let mut pass2 = parse_dirents64_order_independent(&wire[META_BYTES + DENT_CAP..], total2);
    pass2.sort();
    assert_eq!(
        pass2, expected,
        "order-independent getdents64 pass 2 (after rewind) multiset diverged from dirEntriesSpec"
    );
}

/// Validates that `openat(O_RDWR | O_CREAT | O_EXCL, 0o000)` succeeds and permits I/O on the
/// newly created descriptor while subsequent reopens fail with `-EACCES` under owner DAC (and
/// `O_PATH` still succeeds), matching `AsmCore.openatPure` / `checkOwnerPerm`.
#[test]
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
fn openat_mode_0000_create_and_reopen_eacces_matches_linux_kernel() {
    crate::host_assumptions::assert_host_linux_assumptions_once();
    #[cfg(target_arch = "x86_64")]
    const NR_CLOSE: i64 = 3;
    #[cfg(target_arch = "x86_64")]
    const NR_PREAD64: i64 = 17;
    #[cfg(target_arch = "x86_64")]
    const NR_PWRITE64: i64 = 18;
    #[cfg(target_arch = "x86_64")]
    const NR_OPENAT: i64 = 257;
    #[cfg(target_arch = "x86_64")]
    const NR_UNLINKAT: i64 = 263;
    #[cfg(target_arch = "x86_64")]
    const NR_STATX: i64 = 332;

    #[cfg(target_arch = "aarch64")]
    const NR_UNLINKAT: i64 = 35;
    #[cfg(target_arch = "aarch64")]
    const NR_OPENAT: i64 = 56;
    #[cfg(target_arch = "aarch64")]
    const NR_CLOSE: i64 = 57;
    #[cfg(target_arch = "aarch64")]
    const NR_PREAD64: i64 = 67;
    #[cfg(target_arch = "aarch64")]
    const NR_PWRITE64: i64 = 68;
    #[cfg(target_arch = "aarch64")]
    const NR_STATX: i64 = 291;

    const O_RDONLY: u64 = 0;
    const O_WRONLY: u64 = 1;
    const O_RDWR: u64 = 2;
    const O_CREAT: u64 = 0x40;
    const O_EXCL: u64 = 0x80;
    const O_CLOEXEC: i32 = 0x80000;
    const O_PATH: u64 = 0x200000;
    const AT_FDCWD: i64 = -100;
    const AT_EMPTY_PATH: u64 = 0x1000;
    const STATX_BASIC_STATS: u64 = 0x7ff;
    const EINTR: i32 = 4;

    const NUM_RESULTS: usize = 13;
    const RESULT_BYTES: usize = NUM_RESULTS * size_of::<i128>();

    // SAFETY: `geteuid()` has no preconditions.
    let euid = unsafe { geteuid() };

    let tmp = tempfile::tempdir_in("/dev/shm")
        .or_else(|_| tempfile::tempdir())
        .expect("create tempdir");
    let tmp_cstr = CString::new(tmp.path().as_os_str().as_bytes())
        .expect("tempdir path contains interior NUL");

    let vals: Vec<i128> = unsafe {
        let mut pipe_fds = [-1i32; 2];
        assert_eq!(pipe2(pipe_fds.as_mut_ptr(), O_CLOEXEC), 0, "pipe2 failed");
        let pid = fork();
        if pid < 0 {
            let err = *__errno_location();
            close(pipe_fds[0]);
            close(pipe_fds[1]);
            panic!("fork failed with errno {err}");
        }
        if pid == 0 {
            close(pipe_fds[0]);
            if chdir(tmp_cstr.as_ptr()) != 0 {
                _exit(10);
            }
            umask(0o022);

            let to_i128 = |r: i64| -> i128 {
                if r < 0 {
                    -(*__errno_location() as i128)
                } else {
                    r as i128
                }
            };
            let ok_fd = |v: i128| -> i128 { if v < 0 { v } else { 1 } };

            let path = c"zero_mode".as_ptr();
            let fd_raw = to_i128(syscall(
                NR_OPENAT,
                AT_FDCWD,
                path,
                O_RDWR | O_CREAT | O_EXCL,
                0o000u64,
            ));
            let fd = fd_raw as i64;

            let mut stx = LinuxStatx::zeroed();
            let r_statx = to_i128(syscall(
                NR_STATX,
                fd,
                c"".as_ptr(),
                AT_EMPTY_PATH,
                STATX_BASIC_STATS,
                &mut stx as *mut LinuxStatx,
            ));
            let stx_mode = stx.stx_mode as i128;

            let mut rbuf = [0u8; 4];
            let r_pw = to_i128(syscall(NR_PWRITE64, fd, b"ok".as_ptr(), 2usize, 0i64));
            let r_pr = to_i128(syscall(NR_PREAD64, fd, rbuf.as_mut_ptr(), 2usize, 0i64));
            let b0 = rbuf[0] as i128;
            let b1 = rbuf[1] as i128;
            let r_close = to_i128(syscall(NR_CLOSE, fd));

            let opath_raw = to_i128(syscall(NR_OPENAT, AT_FDCWD, path, O_PATH, 0u64));
            if opath_raw >= 0 {
                let _ = syscall(NR_CLOSE, opath_raw as i64);
            }

            let reopen_ro = to_i128(syscall(NR_OPENAT, AT_FDCWD, path, O_RDONLY, 0u64));
            if reopen_ro >= 0 {
                let _ = syscall(NR_CLOSE, reopen_ro as i64);
            }
            let reopen_wo = to_i128(syscall(NR_OPENAT, AT_FDCWD, path, O_WRONLY, 0u64));
            if reopen_wo >= 0 {
                let _ = syscall(NR_CLOSE, reopen_wo as i64);
            }
            let reopen_rw = to_i128(syscall(NR_OPENAT, AT_FDCWD, path, O_RDWR, 0u64));
            if reopen_rw >= 0 {
                let _ = syscall(NR_CLOSE, reopen_rw as i64);
            }
            let r_unlink = to_i128(syscall(NR_UNLINKAT, AT_FDCWD, path, 0u64));

            let results: [i128; NUM_RESULTS] = [
                ok_fd(fd_raw),
                r_statx,
                stx_mode,
                r_pw,
                r_pr,
                b0,
                b1,
                r_close,
                ok_fd(opath_raw),
                reopen_ro,
                reopen_wo,
                reopen_rw,
                r_unlink,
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
                    _exit(11);
                }
                if n == 0 {
                    _exit(12);
                }
                written += n as usize;
            }
            close(pipe_fds[1]);
            _exit(0);
        }

        close(pipe_fds[1]);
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
            assert_eq!(w, pid, "waitpid for openat mode 0000 child failed");
            break;
        }
        assert_eq!(status, 0, "openat mode 0000 child exited abnormally ({status:#x})");
        assert_eq!(got, buf.len(), "short read from openat mode 0000 child pipe");
        buf.chunks_exact(size_of::<i128>())
            .map(|c| i128::from_ne_bytes(c.try_into().expect("i128 chunk")))
            .collect()
    };

    assert_eq!(vals[0], 1, "openat(O_CREAT, 0o000) should succeed");
    assert_eq!(vals[1], 0, "statx on mode-0000 fd should succeed");
    assert_eq!(
        vals[2], 0o100000,
        "created file should have S_IFREG | 0o000 mode"
    );
    assert_eq!(vals[3], 2, "pwrite64 on creation fd should succeed");
    assert_eq!(vals[4], 2, "pread64 on creation fd should succeed");
    assert_eq!(vals[5], b'o' as i128);
    assert_eq!(vals[6], b'k' as i128);
    assert_eq!(vals[7], 0, "close on creation fd should succeed");
    assert_eq!(vals[8], 1, "openat(O_PATH) on mode-0000 file should succeed");
    if euid != 0 {
        assert_eq!(vals[9], -13, "reopen O_RDONLY on mode-0000 should return -EACCES");
        assert_eq!(vals[10], -13, "reopen O_WRONLY on mode-0000 should return -EACCES");
        assert_eq!(vals[11], -13, "reopen O_RDWR on mode-0000 should return -EACCES");
    } else {
        eprintln!(
            "note: running as root (euid=0); skipping unprivileged -EACCES reopen assertions"
        );
    }
    assert_eq!(vals[12], 0, "unlinkat cleanup should succeed");
}

/// Validates that `fchdir(dir_fd)` succeeds on an open directory descriptor even after the
/// directory has been unlinked (`unlinkat(..., AT_REMOVEDIR)`), leaving `stx_nlink == 0` and
/// causing relative file creation inside the dead cwd to fail with `-ENOENT` (matching
/// `AsmCore.execFchdir` and `AsmCore.openatPure`).
#[test]
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
fn fchdir_unlinked_directory_matches_linux_kernel() {
    crate::host_assumptions::assert_host_linux_assumptions_once();
    #[cfg(target_arch = "x86_64")]
    const NR_CLOSE: i64 = 3;
    #[cfg(target_arch = "x86_64")]
    const NR_FCHDIR: i64 = 81;
    #[cfg(target_arch = "x86_64")]
    const NR_OPENAT: i64 = 257;
    #[cfg(target_arch = "x86_64")]
    const NR_MKDIRAT: i64 = 258;
    #[cfg(target_arch = "x86_64")]
    const NR_UNLINKAT: i64 = 263;
    #[cfg(target_arch = "x86_64")]
    const NR_STATX: i64 = 332;

    #[cfg(target_arch = "aarch64")]
    const NR_MKDIRAT: i64 = 34;
    #[cfg(target_arch = "aarch64")]
    const NR_UNLINKAT: i64 = 35;
    #[cfg(target_arch = "aarch64")]
    const NR_FCHDIR: i64 = 50;
    #[cfg(target_arch = "aarch64")]
    const NR_OPENAT: i64 = 56;
    #[cfg(target_arch = "aarch64")]
    const NR_CLOSE: i64 = 57;
    #[cfg(target_arch = "aarch64")]
    const NR_STATX: i64 = 291;

    #[cfg(target_arch = "x86_64")]
    const HOST_O_DIRECTORY: u64 = 0x10000;
    #[cfg(target_arch = "aarch64")]
    const HOST_O_DIRECTORY: u64 = 0x4000;

    const O_RDONLY: u64 = 0;
    const O_RDWR: u64 = 2;
    const O_CREAT: u64 = 0x40;
    const O_EXCL: u64 = 0x80;
    const O_CLOEXEC: i32 = 0x80000;
    const AT_FDCWD: i64 = -100;
    const AT_REMOVEDIR: u64 = 0x200;
    const AT_EMPTY_PATH: u64 = 0x1000;
    const STATX_BASIC_STATS: u64 = 0x7ff;
    const EINTR: i32 = 4;

    const NUM_RESULTS: usize = 8;
    const RESULT_BYTES: usize = NUM_RESULTS * size_of::<i128>();

    let tmp = tempfile::tempdir_in("/dev/shm")
        .or_else(|_| tempfile::tempdir())
        .expect("create tempdir");
    let tmp_cstr = CString::new(tmp.path().as_os_str().as_bytes())
        .expect("tempdir path contains interior NUL");

    let vals: Vec<i128> = unsafe {
        let mut pipe_fds = [-1i32; 2];
        assert_eq!(pipe2(pipe_fds.as_mut_ptr(), O_CLOEXEC), 0, "pipe2 failed");
        let pid = fork();
        if pid < 0 {
            let err = *__errno_location();
            close(pipe_fds[0]);
            close(pipe_fds[1]);
            panic!("fork failed with errno {err}");
        }
        if pid == 0 {
            close(pipe_fds[0]);
            if chdir(tmp_cstr.as_ptr()) != 0 {
                _exit(10);
            }

            let to_i128 = |r: i64| -> i128 {
                if r < 0 {
                    -(*__errno_location() as i128)
                } else {
                    r as i128
                }
            };
            let ok_fd = |v: i128| -> i128 { if v < 0 { v } else { 1 } };

            let p_dir = c"unlinked_dir".as_ptr();
            let r_mkdir = to_i128(syscall(NR_MKDIRAT, AT_FDCWD, p_dir, 0o755u64));
            let dir_fd_raw = to_i128(syscall(
                NR_OPENAT,
                AT_FDCWD,
                p_dir,
                O_RDONLY | HOST_O_DIRECTORY,
                0u64,
            ));
            let dir_fd = dir_fd_raw as i64;
            let r_rmdir = to_i128(syscall(NR_UNLINKAT, AT_FDCWD, p_dir, AT_REMOVEDIR));
            let r_fchdir = to_i128(syscall(NR_FCHDIR, dir_fd));

            let mut stx = LinuxStatx::zeroed();
            let r_statx = to_i128(syscall(
                NR_STATX,
                dir_fd,
                c"".as_ptr(),
                AT_EMPTY_PATH,
                STATX_BASIC_STATS,
                &mut stx as *mut LinuxStatx,
            ));
            let stx_nlink = stx.stx_nlink as i128;

            let r_create_dead = to_i128(syscall(
                NR_OPENAT,
                AT_FDCWD,
                c"ghost".as_ptr(),
                O_RDWR | O_CREAT | O_EXCL,
                0o644u64,
            ));
            let r_close = to_i128(syscall(NR_CLOSE, dir_fd));

            let results: [i128; NUM_RESULTS] = [
                r_mkdir,
                ok_fd(dir_fd_raw),
                r_rmdir,
                r_fchdir,
                r_statx,
                stx_nlink,
                r_create_dead,
                r_close,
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
                    _exit(11);
                }
                if n == 0 {
                    _exit(12);
                }
                written += n as usize;
            }
            close(pipe_fds[1]);
            _exit(0);
        }

        close(pipe_fds[1]);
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
            assert_eq!(w, pid, "waitpid for fchdir unlinked dir child failed");
            break;
        }
        assert_eq!(
            status, 0,
            "fchdir unlinked dir child exited abnormally ({status:#x})"
        );
        assert_eq!(got, buf.len(), "short read from fchdir unlinked dir child pipe");
        buf.chunks_exact(size_of::<i128>())
            .map(|c| i128::from_ne_bytes(c.try_into().expect("i128 chunk")))
            .collect()
    };

    assert_eq!(
        vals,
        vec![0, 1, 0, 0, 0, 0, -2, 0],
        "host Linux kernel fchdir-on-unlinked-dir outcomes diverged from model"
    );
}

/// Validates `umask` return values (`mask & 0o777` masking of high bits) and file/directory
/// creation mode masking (`openat(..., O_CREAT, mode)` and `mkdirat(..., mode)`) directly against
/// the live host Linux kernel in an isolated `fork`ed child process, matching `AsmCore.execUmask`,
/// `AsmCore.openatPure`, and `AsmCore.mkdiratPure`.
#[test]
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
fn umask_creation_mask_matches_linux_kernel() {
    crate::host_assumptions::assert_host_linux_assumptions_once();
    #[cfg(target_arch = "x86_64")]
    const NR_CLOSE: i64 = 3;
    #[cfg(target_arch = "x86_64")]
    const NR_UMASK: i64 = 95;
    #[cfg(target_arch = "x86_64")]
    const NR_OPENAT: i64 = 257;
    #[cfg(target_arch = "x86_64")]
    const NR_MKDIRAT: i64 = 258;
    #[cfg(target_arch = "x86_64")]
    const NR_STATX: i64 = 332;

    #[cfg(target_arch = "aarch64")]
    const NR_MKDIRAT: i64 = 34;
    #[cfg(target_arch = "aarch64")]
    const NR_OPENAT: i64 = 56;
    #[cfg(target_arch = "aarch64")]
    const NR_CLOSE: i64 = 57;
    #[cfg(target_arch = "aarch64")]
    const NR_UMASK: i64 = 166;
    #[cfg(target_arch = "aarch64")]
    const NR_STATX: i64 = 291;

    const O_RDWR: u64 = 2;
    const O_CREAT: u64 = 0x40;
    const O_EXCL: u64 = 0x80;
    const O_CLOEXEC: i32 = 0x80000;
    const AT_FDCWD: i64 = -100;
    const AT_EMPTY_PATH: u64 = 0x1000;
    const STATX_BASIC_STATS: u64 = 0x7ff;
    const EINTR: i32 = 4;

    const NUM_RESULTS: usize = 20;
    const RESULT_BYTES: usize = NUM_RESULTS * size_of::<i128>();

    let tmp = tempfile::tempdir_in("/dev/shm")
        .or_else(|_| tempfile::tempdir())
        .expect("create tempdir");
    // Clear any inherited `S_ISGID` bit so `mkdirat` modes reflect only `mode & ~umask`.
    fs::set_permissions(tmp.path(), Permissions::from_mode(0o700))
        .expect("set tempdir mode 0700");
    let tmp_cstr = CString::new(tmp.path().as_os_str().as_bytes())
        .expect("tempdir path contains interior NUL");

    // Isolate `chdir(tmp)` and `umask(...)` mutations in a single-threaded `fork`ed child so
    // sibling `cargo test` threads never observe process-global cwd or umask changes.
    let vals: Vec<i128> = unsafe {
        let mut pipe_fds = [-1i32; 2];
        assert_eq!(pipe2(pipe_fds.as_mut_ptr(), O_CLOEXEC), 0, "pipe2 failed");
        let pid = fork();
        if pid < 0 {
            let err = *__errno_location();
            close(pipe_fds[0]);
            close(pipe_fds[1]);
            panic!("fork failed with errno {err}");
        }
        if pid == 0 {
            close(pipe_fds[0]);
            if chdir(tmp_cstr.as_ptr()) != 0 {
                _exit(10);
            }
            umask(0o022);

            let to_i128 = |r: i64| -> i128 {
                if r < 0 {
                    -(*__errno_location() as i128)
                } else {
                    r as i128
                }
            };
            let ok_fd = |v: i128| -> i128 { if v < 0 { v } else { 1 } };

            // High bits beyond 0o777 are stripped: `umask(0o1777)` stores `0o777` and returns `0o022`.
            let u_1777_prev = to_i128(syscall(NR_UMASK, 0o1777u64));
            // Switch to `0o027`; previous mask must be `0o777`.
            let u_027_prev = to_i128(syscall(NR_UMASK, 0o027u64));

            let r_mk_027 = to_i128(syscall(NR_MKDIRAT, AT_FDCWD, c"d027".as_ptr(), 0o777u64));
            let mut stx = LinuxStatx::zeroed();
            let r_stx_d027 = to_i128(syscall(
                NR_STATX,
                AT_FDCWD,
                c"d027".as_ptr(),
                0u64,
                STATX_BASIC_STATS,
                &mut stx as *mut LinuxStatx,
            ));
            let mode_d027 = stx.stx_mode as i128;

            let fd_027 = to_i128(syscall(
                NR_OPENAT,
                AT_FDCWD,
                c"d027/f027".as_ptr(),
                O_RDWR | O_CREAT | O_EXCL,
                0o666u64,
            ));
            stx = LinuxStatx::zeroed();
            let r_stx_f027 = if fd_027 >= 0 {
                to_i128(syscall(
                    NR_STATX,
                    fd_027 as i64,
                    c"".as_ptr(),
                    AT_EMPTY_PATH,
                    STATX_BASIC_STATS,
                    &mut stx as *mut LinuxStatx,
                ))
            } else {
                fd_027
            };
            let mode_f027 = stx.stx_mode as i128;
            if fd_027 >= 0 {
                let _ = syscall(NR_CLOSE, fd_027 as i64);
            }

            // Switch to `0o022`; previous mask must be `0o027`.
            let u_022_prev = to_i128(syscall(NR_UMASK, 0o022u64));

            let r_mk_022 = to_i128(syscall(NR_MKDIRAT, AT_FDCWD, c"d022".as_ptr(), 0o777u64));
            stx = LinuxStatx::zeroed();
            let r_stx_d022 = to_i128(syscall(
                NR_STATX,
                AT_FDCWD,
                c"d022".as_ptr(),
                0u64,
                STATX_BASIC_STATS,
                &mut stx as *mut LinuxStatx,
            ));
            let mode_d022 = stx.stx_mode as i128;

            let fd_022 = to_i128(syscall(
                NR_OPENAT,
                AT_FDCWD,
                c"d022/f022".as_ptr(),
                O_RDWR | O_CREAT | O_EXCL,
                0o666u64,
            ));
            stx = LinuxStatx::zeroed();
            let r_stx_f022 = if fd_022 >= 0 {
                to_i128(syscall(
                    NR_STATX,
                    fd_022 as i64,
                    c"".as_ptr(),
                    AT_EMPTY_PATH,
                    STATX_BASIC_STATS,
                    &mut stx as *mut LinuxStatx,
                ))
            } else {
                fd_022
            };
            let mode_f022 = stx.stx_mode as i128;
            if fd_022 >= 0 {
                let _ = syscall(NR_CLOSE, fd_022 as i64);
            }

            // Switch to `0o077` then back to `0o022`; check `0o666 & ~0o077 = 0o600`.
            let u_077_prev = to_i128(syscall(NR_UMASK, 0o077u64));
            let fd_077 = to_i128(syscall(
                NR_OPENAT,
                AT_FDCWD,
                c"d022/f077".as_ptr(),
                O_RDWR | O_CREAT | O_EXCL,
                0o666u64,
            ));
            stx = LinuxStatx::zeroed();
            let r_stx_f077 = if fd_077 >= 0 {
                to_i128(syscall(
                    NR_STATX,
                    fd_077 as i64,
                    c"".as_ptr(),
                    AT_EMPTY_PATH,
                    STATX_BASIC_STATS,
                    &mut stx as *mut LinuxStatx,
                ))
            } else {
                fd_077
            };
            let mode_f077 = stx.stx_mode as i128;
            if fd_077 >= 0 {
                let _ = syscall(NR_CLOSE, fd_077 as i64);
            }
            let u_final_prev = to_i128(syscall(NR_UMASK, 0o022u64));

            let results: [i128; NUM_RESULTS] = [
                u_1777_prev,
                u_027_prev,
                r_mk_027,
                r_stx_d027,
                mode_d027,
                ok_fd(fd_027),
                r_stx_f027,
                mode_f027,
                u_022_prev,
                r_mk_022,
                r_stx_d022,
                mode_d022,
                ok_fd(fd_022),
                r_stx_f022,
                mode_f022,
                u_077_prev,
                ok_fd(fd_077),
                r_stx_f077,
                mode_f077,
                u_final_prev,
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
                    _exit(11);
                }
                if n == 0 {
                    _exit(12);
                }
                written += n as usize;
            }
            close(pipe_fds[1]);
            _exit(0);
        }

        close(pipe_fds[1]);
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
            assert_eq!(w, pid, "waitpid for umask child failed");
            break;
        }
        assert_eq!(status, 0, "umask child exited abnormally ({status:#x})");
        assert_eq!(got, buf.len(), "short read from umask child pipe");
        buf.chunks_exact(size_of::<i128>())
            .map(|c| i128::from_ne_bytes(c.try_into().expect("i128 chunk")))
            .collect()
    };

    assert_eq!(
        vals,
        vec![
            0o022,    // umask(0o1777) returned initial 0o022
            0o777,    // umask(0o027) returned masked 0o777
            0,        // mkdirat("d027", 0o777)
            0,        // statx("d027")
            0o040750, // S_IFDIR | (0o777 & ~0o027)
            1,        // openat("d027/f027", O_CREAT, 0o666)
            0,        // statx(fd_027)
            0o100640, // S_IFREG | (0o666 & ~0o027)
            0o027,    // umask(0o022) returned 0o027
            0,        // mkdirat("d022", 0o777)
            0,        // statx("d022")
            0o040755, // S_IFDIR | (0o777 & ~0o022)
            1,        // openat("d022/f022", O_CREAT, 0o666)
            0,        // statx(fd_022)
            0o100644, // S_IFREG | (0o666 & ~0o022)
            0o022,    // umask(0o077) returned 0o022
            1,        // openat("d022/f077", O_CREAT, 0o666)
            0,        // statx(fd_077)
            0o100600, // S_IFREG | (0o666 & ~0o077)
            0o077,    // umask(0o022) returned 0o077
        ],
        "host Linux kernel umask creation-mask outcomes diverged from model"
    );
}

/// Validates `ppoll(ufds, nfds=0, timeout=1ms, NULL, 0)` returning `0` (or `-EINTR` if interrupted
/// by a signal) on the live host Linux kernel, matching `AsmCore.execPpollRel`'s relational
/// `nfds = 0` finite-timeout sleep path.
#[test]
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
fn ppoll_nfds_zero_timeout_1ms_matches_linux_kernel() {
    crate::host_assumptions::assert_host_linux_assumptions_once();
    #[cfg(target_arch = "x86_64")]
    const NR_PPOLL: i64 = 271;
    #[cfg(target_arch = "aarch64")]
    const NR_PPOLL: i64 = 73;
    const EINTR: i32 = 4;

    let ts_1ms = LinuxTimespec {
        tv_sec: 0,
        tv_nsec: 1_000_000,
    };
    let ts_zero = LinuxTimespec {
        tv_sec: 0,
        tv_nsec: 0,
    };

    let call_ppoll = |ufds: *mut c_void, ts: &LinuxTimespec| -> i64 {
        // SAFETY: `nfds == 0`, so `ufds` is never dereferenced; `ts` is a valid `LinuxTimespec`.
        let r = unsafe {
            syscall(
                NR_PPOLL,
                ufds,
                0u64,
                ts as *const LinuxTimespec,
                null::<c_void>(),
                0u64,
            )
        };
        if r < 0 {
            // SAFETY: Reads thread-local errno.
            -(unsafe { *__errno_location() } as i64)
        } else {
            r
        }
    };

    let mut rc_null = call_ppoll(null_mut(), &ts_1ms);
    if rc_null == -(EINTR as i64) {
        rc_null = call_ppoll(null_mut(), &ts_1ms);
    }
    assert_eq!(
        rc_null, 0,
        "ppoll(NULL, nfds=0, 1ms) expected 0, got {rc_null}"
    );

    let mut dummy_slot = 0u64;
    let mut rc_nonnull = call_ppoll((&mut dummy_slot as *mut u64).cast::<c_void>(), &ts_1ms);
    if rc_nonnull == -(EINTR as i64) {
        rc_nonnull = call_ppoll((&mut dummy_slot as *mut u64).cast::<c_void>(), &ts_1ms);
    }
    assert_eq!(
        rc_nonnull, 0,
        "ppoll(non-null, nfds=0, 1ms) expected 0, got {rc_nonnull}"
    );

    let rc_zero = call_ppoll(null_mut(), &ts_zero);
    assert_eq!(
        rc_zero, 0,
        "ppoll(NULL, nfds=0, 0ms) expected 0, got {rc_zero}"
    );
}

/// Validates two Linux `7.3` UAPI edge cases directly against the host kernel:
/// 1. `openat2` (`copy_struct_from_user`, `include/linux/uaccess.h:406-413`) checks trailing bytes
///    `[24..size)` before copying the base 24-byte `open_how`, returning `-E2BIG` when the base
///    page is `PROT_NONE` and the trailing page holds non-zero bytes, and `-EFAULT` once zeroed.
/// 2. `statx(AT_FDCWD, "" / NULL, AT_EMPTY_PATH, ...)` (`fs/stat.c:811`, `fs/namei.c:764,2727`):
///    empty string `""` resolves `cwd` (`0`) on all Linux `>= 4.11` kernels (and `-EBADF` on
///    `dfd = -1`). `NULL` pathname with `AT_EMPTY_PATH` + `dfd < 0` switched to
///    `CLASS(filename_maybe_null)` in modern kernels (returning `(0, -EBADF)` on Linux `>= 7.0`,
///    matching `third_party/linux-7.3`), whereas older `< 7.0` host kernels return
///    `(-EFAULT, -EFAULT)` when `dfd < 0`.
#[test]
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
fn openat2_tail_precedence_and_statx_null_at_fdcwd_matches_linux_kernel() {
    crate::host_assumptions::assert_host_linux_assumptions_once();
    #[cfg(target_arch = "x86_64")]
    const NR_STATX: i64 = 332;
    #[cfg(target_arch = "aarch64")]
    const NR_STATX: i64 = 291;
    const NR_OPENAT2: i64 = 437;

    const AT_FDCWD: i64 = -100;
    const AT_EMPTY_PATH: u64 = 0x1000;
    const STATX_BASIC_STATS: u64 = 0x07ff;
    const PROT_NONE: i32 = 0;
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_PRIVATE: i32 = 0x02;
    const MAP_ANONYMOUS: i32 = 0x20;
    const E2BIG: i64 = 7;
    const EBADF: i64 = 9;
    const EFAULT: i64 = 14;

    let call_errno = |r: i64| -> i64 {
        if r < 0 {
            // SAFETY: Reads thread-local errno immediately after a failing syscall.
            -(unsafe { *__errno_location() } as i64)
        } else {
            r
        }
    };
    let kver = host_kernel_version();

    // 1a. `statx(AT_FDCWD, "", AT_EMPTY_PATH)` returns cwd metadata (`0`) on all Linux >= 4.11,
    //     matching `statx(".", 0)`, whereas `statx(-1, "", AT_EMPTY_PATH)` returns `-EBADF`.
    let mut stx_empty = LinuxStatx::zeroed();
    let mut stx_dot = LinuxStatx::zeroed();
    let r_empty_cwd = call_errno(unsafe {
        syscall(
            NR_STATX,
            AT_FDCWD,
            c"".as_ptr(),
            AT_EMPTY_PATH,
            STATX_BASIC_STATS,
            &mut stx_empty as *mut LinuxStatx,
        )
    });
    let r_dot_cwd = call_errno(unsafe {
        syscall(
            NR_STATX,
            AT_FDCWD,
            c".".as_ptr(),
            0u64,
            STATX_BASIC_STATS,
            &mut stx_dot as *mut LinuxStatx,
        )
    });
    assert_eq!(r_empty_cwd, 0, "statx(AT_FDCWD, \"\", AT_EMPTY_PATH) expected 0");
    assert_eq!(r_dot_cwd, 0, "statx(AT_FDCWD, \".\", 0) expected 0");
    assert_eq!(stx_empty.stx_ino, stx_dot.stx_ino);
    assert_eq!(stx_empty.stx_mode, stx_dot.stx_mode);

    let mut stx_empty_neg = LinuxStatx::zeroed();
    let r_empty_neg = call_errno(unsafe {
        syscall(
            NR_STATX,
            -1i64,
            c"".as_ptr(),
            AT_EMPTY_PATH,
            STATX_BASIC_STATS,
            &mut stx_empty_neg as *mut LinuxStatx,
        )
    });
    assert_eq!(
        r_empty_neg, -EBADF,
        "statx(-1, \"\", AT_EMPTY_PATH) expected -EBADF, got {r_empty_neg}"
    );

    // 1b. `statx(AT_FDCWD, NULL, AT_EMPTY_PATH)` returns cwd metadata (`0`) and
    //     `statx(-1, NULL, AT_EMPTY_PATH)` returns `-EBADF` on Linux 7.0+ (`filename_maybe_null`,
    //     matching `third_party/linux-7.3`). Older `< 7.0` host kernels (e.g. CI runners without
    //     `CLASS(filename_maybe_null)`) return `-EFAULT` for `NULL` with `dfd < 0`.
    let mut stx_null = LinuxStatx::zeroed();
    let r_null_cwd = call_errno(unsafe {
        syscall(
            NR_STATX,
            AT_FDCWD,
            null::<c_char>(),
            AT_EMPTY_PATH,
            STATX_BASIC_STATS,
            &mut stx_null as *mut LinuxStatx,
        )
    });
    let mut stx_neg = LinuxStatx::zeroed();
    let r_null_neg = call_errno(unsafe {
        syscall(
            NR_STATX,
            -1i64,
            null::<c_char>(),
            AT_EMPTY_PATH,
            STATX_BASIC_STATS,
            &mut stx_neg as *mut LinuxStatx,
        )
    });
    if kver < (7, 0) && (r_null_cwd, r_null_neg) == (-EFAULT, -EFAULT) {
        // Older pre-7.0 kernel without `CLASS(filename_maybe_null)` for `dfd < 0`.
    } else {
        assert_eq!(
            r_null_cwd, 0,
            "statx(AT_FDCWD, NULL, AT_EMPTY_PATH) expected 0 on kernel {kver:?}, got {r_null_cwd}"
        );
        assert_eq!(stx_null.stx_ino, stx_dot.stx_ino);
        assert_eq!(stx_null.stx_mode, stx_dot.stx_mode);
        assert_eq!(
            r_null_neg, -EBADF,
            "statx(-1, NULL, AT_EMPTY_PATH) expected -EBADF on kernel {kver:?}, got {r_null_neg}"
        );
    }

    // 2. `openat2` tail-zeroing precedence (`copy_struct_from_user`, Linux >= 5.6):
    //    2-page mapping: page 0 = PROT_NONE, page 1 = RW; place `open_how` 24 bytes before page 1.
    if kver >= (5, 6) {
        // SAFETY: Standard POSIX page-size query.
        let ps = unsafe { getpagesize() } as usize;
        assert!(ps >= 4096, "unexpected page size {ps}");
        // SAFETY: Standard anonymous 2-page mmap, guarded with munmap below.
        let base = unsafe {
            mmap(
                null_mut(),
                2 * ps,
                PROT_READ | PROT_WRITE,
                MAP_PRIVATE | MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        assert_ne!(base, usize::MAX as *mut c_void, "mmap 2 pages failed");
        // SAFETY: `base` is a `2 * ps`-byte RW mapping; page 1 starts at `base + ps`.
        unsafe {
            std::ptr::write_bytes(base.cast::<u8>().add(ps), 1u8, 8);
            assert_eq!(mprotect(base, ps, PROT_NONE), 0, "mprotect page 0 PROT_NONE");
        }
        let how_ptr = unsafe { base.cast::<u8>().add(ps - 24) };
        let r_nz_tail = call_errno(unsafe {
            syscall(NR_OPENAT2, AT_FDCWD, c".".as_ptr(), how_ptr, 32u64)
        });
        // SAFETY: Page 1 is still RW.
        unsafe {
            std::ptr::write_bytes(base.cast::<u8>().add(ps), 0u8, 8);
        }
        let r_zero_tail = call_errno(unsafe {
            syscall(NR_OPENAT2, AT_FDCWD, c".".as_ptr(), how_ptr, 32u64)
        });
        // SAFETY: Release the `2 * ps`-byte mapping allocated above.
        unsafe {
            assert_eq!(munmap(base, 2 * ps), 0, "munmap failed");
        }
        assert_eq!(
            r_nz_tail, -E2BIG,
            "openat2(PROT_NONE base + nonzero RW tail, 32) expected -E2BIG, got {r_nz_tail}"
        );
        assert_eq!(
            r_zero_tail, -EFAULT,
            "openat2(PROT_NONE base + zero RW tail, 32) expected -EFAULT, got {r_zero_tail}"
        );
    }
}
