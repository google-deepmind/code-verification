/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Core.SyscallFsDefsCore

/-!
# AArch64-Specific VFS & `stat` Syscall Payload Helpers (`ProofLib.Core.SyscallFsDefs`)

- **Layer / Role**: Untrusted pure helper library (`ProofLib:Proof`, zero `Iris` imports).
- **Purpose**: Re-exports architecture-neutral VFS/vectored-I/O helpers from
  `ProofLib.Core.SyscallFsDefsCore` and adds AArch64 UAPI-specific helpers (`length_encodeLinuxStat`,
  `OPEN_AUX_MASK`).
-/

set_option autoImplicit false

public section

namespace AtomSep

open Arm64 Arm64.Process

@[simp] theorem length_encodeLinuxStat (ino : InodeId) (inode : FsInode) (nlink : Nat) :
    (encodeLinuxStat ino inode nlink).length = 128 := by
  cases h : inode.content.kind <;>
    simp [encodeLinuxStat, AsmCore.encodeGenericStat, h, leBytes64, leBytes32]

@[simp] theorem length_encodeGenericStatOfEntry (e : FsEntry) :
    (encodeGenericStatOfEntry e).length = 128 := by
  unfold encodeGenericStatOfEntry
  exact length_encodeLinuxStat _ _ _

/-- Auxiliary non-mode `openat` flag bits (`O_CLOEXEC`, `O_LARGEFILE`, `O_NOCTTY`, `O_NONBLOCK`, `O_NOFOLLOW`). -/
@[expose] def OPEN_AUX_MASK : BitVec 32 :=
  openAuxMaskAbi arm64Abi

/-- Pure lookup verdict for `AT_FDCWD` read-only `openat` (`!O_CREAT`) on `tree` and NUL-free
    `pathBytes`: `.ok (some bs)` for an existing readable regular file, `.ok none` for an existing
    readable directory, `.errno err` for `ENAMETOOLONG` / `ENOENT` / `ENOTDIR` / `ELOOP`, and
    `.trap msg` for symlinks, unreadable owner-DAC entries, or unmodeled opaque files. -/
@[expose] def openatRdonlyLookup (tree : FsTree) (pathBytes : List (BitVec 8)) :
    AsmCore.FsResolve (Option (List (BitVec 8))) :=
  if pathBytes.length ≥ PATH_MAX then .errno ENAMETOOLONG
  else
    let rawPath := cStringOfBytes pathBytes
    let fs : FsState := ({} : FsState).setTree tree
    match AsmCore.resolveAtPath fs AT_FDCWD_W32 rawPath (followLast := false) with
    | .trap msg => .trap msg
    | .errno err =>
      if err == EACCES then .trap "unmodeled unreadable dir in openatRdonlyLookup"
      else .errno err
    | .ok (_, _, none) => .errno ENOENT
    | .ok (_, _, some targetIno) =>
      match tree.inodes targetIno with
      | none => .errno ENOENT
      | some inode =>
        match inode.content with
        | .dir =>
          if inode.hasMode S_IRUSR then .ok none
          else .trap "unmodeled unreadable dir in openatRdonlyLookup"
        | .file bs =>
          if inode.hasMode S_IRUSR then .ok (some bs)
          else .trap "unmodeled unreadable file in openatRdonlyLookup"
        | .opaqueFile _ =>
          .trap "unmodeled opaque file in openatRdonlyLookup"
        | .symlink _ | .opaqueSymlink _ =>
          .trap "unmodeled symlink in openat"

end AtomSep
