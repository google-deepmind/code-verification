/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Include.Abi

/-!
# Linux `7.3` x86-64 UAPI Constants & `struct stat` Layout (`X86.Trusted.Syscalls.Include.Uapi`)

Defines x86-64 Linux `7.3` syscall numbers (`arch/x86/entry/syscalls/syscall_64.tbl`), user
virtual-address ceiling (`X86_USER_VA_LIMIT = 2^47 - 4096`), architecture-specific `open`/`openat` flags
(`X86_O_DIRECTORY`, `X86_O_NOFOLLOW`, `X86_O_LARGEFILE`), signal constants (`X86_MINSIGSTKSZ`,
`X86_UAPI_SA_FLAGS`), `arch_prctl` operation codes (`ARCH_SET_FS`/`ARCH_GET_FS`/`ARCH_SET_GS`/
`ARCH_GET_GS`), and the 144-byte x86-64 `struct stat` serializer (`encodeX86Stat`,
`arch/x86/include/uapi/asm/stat.h`).
-/

@[expose] public section

namespace X86

/-! ## Linux `7.3` x86-64 Syscall Numbers (`arch/x86/entry/syscalls/syscall_64.tbl`) -/

def __NR_read              : BitVec 64 := 0#64
def __NR_write             : BitVec 64 := 1#64
def __NR_open              : BitVec 64 := 2#64
def __NR_close             : BitVec 64 := 3#64
def __NR_stat              : BitVec 64 := 4#64
def __NR_fstat             : BitVec 64 := 5#64
def __NR_lstat             : BitVec 64 := 6#64
def __NR_poll              : BitVec 64 := 7#64
def __NR_lseek             : BitVec 64 := 8#64
def __NR_mmap              : BitVec 64 := 9#64
def __NR_mprotect          : BitVec 64 := 10#64
def __NR_munmap            : BitVec 64 := 11#64
def __NR_brk               : BitVec 64 := 12#64
def __NR_rt_sigaction      : BitVec 64 := 13#64
def __NR_rt_sigprocmask    : BitVec 64 := 14#64
def __NR_ioctl             : BitVec 64 := 16#64
def __NR_pread64           : BitVec 64 := 17#64
def __NR_readv             : BitVec 64 := 19#64
def __NR_writev            : BitVec 64 := 20#64
def __NR_mremap            : BitVec 64 := 25#64
def __NR_madvise           : BitVec 64 := 28#64
def __NR_dup               : BitVec 64 := 32#64
def __NR_dup2              : BitVec 64 := 33#64
def __NR_getpid            : BitVec 64 := 39#64
def __NR_exit              : BitVec 64 := 60#64
def __NR_uname             : BitVec 64 := 63#64
def __NR_fcntl             : BitVec 64 := 72#64
def __NR_getcwd            : BitVec 64 := 79#64
def __NR_sigaltstack       : BitVec 64 := 131#64
def __NR_arch_prctl        : BitVec 64 := 158#64
def __NR_gettid            : BitVec 64 := 186#64
def __NR_tkill             : BitVec 64 := 200#64
def __NR_futex             : BitVec 64 := 202#64
def __NR_sched_getaffinity : BitVec 64 := 204#64
def __NR_getdents64        : BitVec 64 := 217#64
def __NR_set_tid_address   : BitVec 64 := 218#64
def __NR_clock_gettime     : BitVec 64 := 228#64
def __NR_exit_group        : BitVec 64 := 231#64
def __NR_tgkill            : BitVec 64 := 234#64
def __NR_openat            : BitVec 64 := 257#64
def __NR_newfstatat        : BitVec 64 := 262#64
def __NR_ppoll             : BitVec 64 := 271#64
def __NR_dup3              : BitVec 64 := 292#64
def __NR_prlimit64         : BitVec 64 := 302#64
def __NR_getrandom         : BitVec 64 := 318#64
def __NR_rseq              : BitVec 64 := 334#64

/-! ## Architecture-Specific UAPI Limits & Flags -/

/-- Canonical 47-bit Linux x86-64 user virtual-address ceiling (`TASK_SIZE_MAX = 2^47 - 4096`
    guard page under 4-level paging, `arch/x86/include/asm/page_64_types.h`). -/
def X86_USER_VA_LIMIT : BitVec 64 := BitVec.ofNat 64 0x7ffffffff000

/-- x86-64 `O_DIRECTORY` flag (`00200000` octal = `0x10000`, `include/uapi/asm-generic/fcntl.h`). -/
def X86_O_DIRECTORY : BitVec 64 := 0x10000#64

/-- x86-64 `O_NOFOLLOW` flag (`00400000` octal = `0x20000`, `include/uapi/asm-generic/fcntl.h`). -/
def X86_O_NOFOLLOW : BitVec 64 := 0x20000#64

/-- x86-64 kernel `O_LARGEFILE` flag (`00100000` octal = `0x8000`,
    `include/uapi/asm-generic/fcntl.h`). 64-bit userland headers define it as `0`, but the kernel
    forces it into every 64-bit open's `f_flags` (`force_o_largefile`), so `fcntl(F_GETFL)` reports
    it. -/
def X86_O_LARGEFILE : BitVec 64 := 0x8000#64

/-- x86-64 `MINSIGSTKSZ` (`2048` bytes, `arch/x86/include/uapi/asm/signal.h`). -/
def X86_MINSIGSTKSZ : BitVec 64 := 2048#64

/-- x86-64 `UAPI_SA_FLAGS` mask kept by `do_sigaction` (includes `SA_RESTORER = 0x04000000`). -/
def X86_UAPI_SA_FLAGS : BitVec 64 := 0xDC000807#64

/-- `arch_prctl` operation codes (`arch/x86/include/uapi/asm/prctl.h`). -/
def ARCH_SET_GS : BitVec 64 := 0x1001#64
def ARCH_SET_FS : BitVec 64 := 0x1002#64
def ARCH_GET_FS : BitVec 64 := 0x1003#64
def ARCH_GET_GS : BitVec 64 := 0x1004#64

/-- `newfstatat` flag bits (`include/uapi/linux/fcntl.h`). -/
def AT_SYMLINK_NOFOLLOW_W32 : BitVec 32 := 0x0100#32
def AT_EMPTY_PATH_W32       : BitVec 32 := 0x1000#32

/-! ## x86-64 144-Byte `struct stat` Serializer (`arch/x86/include/uapi/asm/stat.h`) -/

/-- Serialize a 144-byte little-endian x86-64 Linux `struct stat`
    (`arch/x86/include/uapi/asm/stat.h`) from inode number `ino`, `inode`, and link count `nlink`:
    - `[0..7]`   `st_dev` (`0`)
    - `[8..15]`  `st_ino` (`ino`)
    - `[16..23]` `st_nlink` (`nlink`)
    - `[24..27]` `st_mode` (`inode.stMode`)
    - `[28..31]` `st_uid` (`0`)
    - `[32..35]` `st_gid` (`0`)
    - `[36..39]` `__pad0` (`0`)
    - `[40..47]` `st_rdev` (`0`)
    - `[48..55]` `st_size` (`inode.content.size`)
    - `[56..63]` `st_blksize` (`4096`)
    - `[64..71]` `st_blocks` (`(sz + 511) / 512` for regular files, `0` otherwise)
    - `[72..143]` timestamps (`atime`/`mtime`/`ctime` sec+nsec) and `__unused[3]` (`0`). -/
def encodeX86Stat (ino : AsmCore.InodeId) (inode : AsmCore.FsInode) (nlink : Nat) : List (BitVec 8) :=
  let mode : BitVec 32 := inode.stMode.zeroExtend 32
  let sz : Nat := inode.content.size
  let blks : BitVec 64 := match inode.content.kind with
    | .regFile => BitVec.ofNat 64 ((sz + 511) / 512)
    | _        => 0#64
  AsmCore.leBytes64 0#64 ++
  AsmCore.leBytes64 (BitVec.ofNat 64 ino) ++
  AsmCore.leBytes64 (BitVec.ofNat 64 nlink) ++
  AsmCore.leBytes32 mode ++
  AsmCore.leBytes32 0#32 ++
  AsmCore.leBytes32 0#32 ++
  AsmCore.leBytes32 0#32 ++
  AsmCore.leBytes64 0#64 ++
  AsmCore.leBytes64 (BitVec.ofNat 64 sz) ++
  AsmCore.leBytes64 4096#64 ++
  AsmCore.leBytes64 blks ++
  List.replicate 72 0#8

/-- Serialize a 144-byte little-endian Linux x86-64 `struct stat` for a character device
    (`arch/x86/include/uapi/asm/stat.h:83`) with `st_mode = mode` and `st_rdev = rdev`
    (`st_nlink = 1`, `st_size = 0`, `st_blksize = 4096`; synthetic `st_dev = 0`, `st_ino = 1`,
    and zero timestamps matching `encodeX86Stat`). -/
def encodeX86DevStat (mode : BitVec 32) (rdev : BitVec 64) : List (BitVec 8) :=
  AsmCore.leBytes64 0#64 ++
  AsmCore.leBytes64 1#64 ++
  AsmCore.leBytes64 1#64 ++
  AsmCore.leBytes32 mode ++
  AsmCore.leBytes32 0#32 ++
  AsmCore.leBytes32 0#32 ++
  AsmCore.leBytes32 0#32 ++
  AsmCore.leBytes64 rdev ++
  AsmCore.leBytes64 0#64 ++
  AsmCore.leBytes64 4096#64 ++
  AsmCore.leBytes64 0#64 ++
  List.replicate 72 0#8

end X86
