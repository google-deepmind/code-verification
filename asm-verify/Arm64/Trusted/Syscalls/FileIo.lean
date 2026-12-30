/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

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

namespace Syscall

/-- Dispatch entries specific to file-descriptor and path operations (excluding `Stdio`). -/
def fileIoOnlyTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_FCNTL, SvcRel.ofFn execFcntl),
   (SYS_IOCTL, SvcRel.ofFn execIoctl),
   (SYS_UNLINKAT, SvcRel.ofFn execUnlinkat),
   (SYS_RENAMEAT, SvcRel.ofFn execRenameat),
   (SYS_FTRUNCATE, SvcRel.ofFn execFtruncate),
   (SYS_FCHDIR, SvcRel.ofFn execFchdir),
   (SYS_OPENAT, SvcRel.ofFn execOpenat),
   (SYS_CLOSE, SvcRel.ofFn execClose),
   (SYS_LSEEK, SvcRel.ofFn execLseek),
   (SYS_PREAD64, execPread64Rel),
   (SYS_PWRITE64, SvcRel.ofFn execPwrite64),
   (SYS_FSTAT, SvcRel.ofFn execFstat),
   (SYS_FSYNC, SvcRel.ofFn execFsync),
   (SYS_RENAMEAT2, SvcRel.ofFn execRenameat2),
   (SYS_MKDIRAT, SvcRel.ofFn execMkdirat),
   (SYS_SYMLINKAT, SvcRel.ofFn execSymlinkat),
   (SYS_FALLOCATE, SvcRel.ofFn execFallocate),
   (SYS_FCHMOD, SvcRel.ofFn execFchmod),
   (SYS_FCHMODAT, SvcRel.ofFn execFchmodat),
   (SYS_GETDENTS64, execGetdents64Rel),
   (SYS_READLINKAT, execReadlinkatRel),
   (SYS_UTIMENSAT, SvcRel.ofFn execUtimensat),
   (SYS_UMASK, SvcRel.ofFn execUmask),
   (SYS_STATX, SvcRel.ofFn execStatx),
   (SYS_OPENAT2, SvcRel.ofFn execOpenat2)]

/-- Dispatch table for stream + file I/O (`Stdio` plus `25` file-descriptor and path syscalls). -/
def fileIoTable : List (BitVec 64 × SyscallRel) :=
  stdioTable ++ fileIoOnlyTable

/-- Bundle permitting standard I/O, process exit, and file-system syscalls (`31` syscalls). -/
def fileIo : SyscallRel := dispatch fileIoTable

end Syscall

end Arm64
