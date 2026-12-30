/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.FileIo
public import Arm64.Trusted.Syscalls.Include.Uapi
public import Arm64.Trusted.Syscalls.Stdio
public import Arm64.Trusted.Syscalls.Fs.ReadWrite
public import Arm64.Trusted.Syscalls.Fs.Open
public import Arm64.Trusted.Syscalls.Fs.Sync
public import Arm64.Trusted.Syscalls.Fs.Namei
public import Arm64.Trusted.Syscalls.Fs.Stat
public import Arm64.Trusted.Syscalls.Fs.Fcntl
public import Arm64.Trusted.Syscalls.Fs.Ioctl
public import Arm64.Trusted.Syscalls.Fs.Readdir
public import Arm64.Trusted.Syscalls.Fs.Utimes
public import Arm64.Trusted.Syscalls.Kernel.Sys

/-!
# File-System and File-Descriptor Syscalls

Re-exports `Arm64.Trusted.Syscalls.Fs.{ReadWrite,Open,Stat,Fcntl,Ioctl,Namei,Readdir,Utimes,Sync}`
and `Arm64.Trusted.Syscalls.Kernel.Sys` (for `execUmask`) and bundles their handlers with `Stdio`
into `Syscall.fileIoOnlyTable`, `Syscall.fileIoTable`, and `Syscall.fileIo`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 syscall numbers for the `FileIo` family (excluding `Stdio`). -/
def arm64FileIoNrs : AsmCore.FileIoNrs where
  fcntl      := SYS_FCNTL
  ioctl      := SYS_IOCTL
  unlinkat   := SYS_UNLINKAT
  renameat   := SYS_RENAMEAT
  ftruncate  := SYS_FTRUNCATE
  fchdir     := SYS_FCHDIR
  openat     := SYS_OPENAT
  close      := SYS_CLOSE
  lseek      := SYS_LSEEK
  pread64    := SYS_PREAD64
  pwrite64   := SYS_PWRITE64
  newfstatat := SYS_NEWFSTATAT
  fstat      := SYS_FSTAT
  fsync      := SYS_FSYNC
  renameat2  := SYS_RENAMEAT2
  mkdirat    := SYS_MKDIRAT
  symlinkat  := SYS_SYMLINKAT
  fallocate  := SYS_FALLOCATE
  fchmod     := SYS_FCHMOD
  fchmodat   := SYS_FCHMODAT
  getdents64 := SYS_GETDENTS64
  readlinkat := SYS_READLINKAT
  utimensat  := SYS_UTIMENSAT
  umask      := SYS_UMASK
  statx      := SYS_STATX
  openat2    := SYS_OPENAT2

namespace Syscall

/-- Dispatch entries specific to file-descriptor and path operations (excluding `Stdio`). -/
def fileIoOnlyTable : List (BitVec 64 × SyscallRel) :=
  liftTable (AsmCore.Syscall.fileIoOnlyTable arm64FileIoNrs)

/-- Dispatch table for stream + file I/O (`Stdio` plus `26` file-descriptor and path syscalls). -/
def fileIoTable : List (BitVec 64 × SyscallRel) :=
  stdioTable ++ fileIoOnlyTable

/-- Bundle permitting standard I/O, process exit, and file-system syscalls (`32` syscalls). -/
def fileIo : SyscallRel := dispatch fileIoTable

end Syscall

end Arm64
