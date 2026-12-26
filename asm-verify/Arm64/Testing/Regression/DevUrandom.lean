/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64
import Arm64.Trusted.Process
import Arm64.Testing.Harness.SyscallExec

/-!
# Linux AArch64 Read-Only `/dev/urandom` Regression & Semantics Tests

Kernel-checked conformance and soundness tests for `FdKind.devUrandom` in `AsmCore` / `Arm64`:
- `openat` and `openat2` (canonical/normalized paths, flag/path validation, `EMFILE`, `RESOLVE_*`,
  and relative `"dev/urandom"` isolation in `FsTree`);
- relational `read` and `pread64` (`execReadRel`, `execPread64Rel`, `Syscall.standard`, positive
  non-determinism, unlimited stream reads, negative soundness rejections, edge cases, and
  deterministic witnesses `execReadWith` / `execReadDefault`);
- `close`, `fstat` (128-byte `asm-generic` `struct stat` oracle), `lseek`, companion syscalls
  (`write`, `pwrite64`, `fsync`, `ftruncate`, `fallocate`, `fchdir`, `getdents64`, `openat`,
  `fcntl`, fail-closed `readv`/`fchmod`/`utimensat`), and `auxv.randomBytes` independence.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Arm64.Testing.Regression.DevUrandom

open Arm64 Arm64.Process

/-! ## Shared Helpers & Fixtures -/

private def atFdcwd : BitVec 64 := 0xffffffffffffff9c#64
private def oRdonly : BitVec 32 := 0#32
private def oWronly : BitVec 32 := 1#32
private def oRdwr   : BitVec 32 := 2#32
private def fGetfl  : BitVec 64 := 3#64

private def cstrBytes (s : String) : List (BitVec 8) :=
  s.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]

private def openHowBytes (flags mode resolve : BitVec 64) : List (BitVec 8) :=
  leBytes64 flags ++ leBytes64 mode ++ leBytes64 resolve

private def memOfRegions (rs : List Snapshot.Region) : Memory := ⟨Snapshot.cellAt rs⟩

private def isException : ExecStatus → Bool
  | .Exception _ => true
  | _            => false

private def mkArgs (s : State) (x0 x1 x2 x3 : BitVec 64 := 0#64) : State :=
  ((((s.writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64 .x2 x2).writeReg64 .x3 x3)

private def mkCall (s : State) (nr x0 x1 x2 x3 : BitVec 64 := 0#64) : State :=
  (mkArgs s x0 x1 x2 x3).writeReg64 .x8 nr

private def pUrandom     : BitVec 64 := 0x20000#64
private def pNorm        : BitVec 64 := 0x20020#64
private def pSlash       : BitVec 64 := 0x20040#64
private def pDot         : BitVec 64 := 0x20060#64
private def pDotSlash    : BitVec 64 := 0x20080#64
private def pRel         : BitVec 64 := 0x200a0#64
private def pChild       : BitVec 64 := 0x200c0#64
private def hBeneath     : BitVec 64 := 0x20100#64
private def hInRoot      : BitVec 64 := 0x20120#64
private def hNoSymMagic  : BitVec 64 := 0x20140#64
private def hNoXdev      : BitVec 64 := 0x20160#64
private def bufAddr      : BitVec 64 := 0x30000#64
private def partialAddr  : BitVec 64 := 0x30100#64
private def statAddr     : BitVec 64 := 0x30200#64
private def iovAddr      : BitVec 64 := 0x30300#64
private def unmappedAddr : BitVec 64 := 0x90000#64

private def stdioFs : FsState :=
  (({} : FsState).setFd 0#64 (some { accMode := .rdonly, kind := .stdio }))
    |>.setFd 1#64 (some { accMode := .wronly, kind := .stdio })
    |>.setFd 2#64 (some { accMode := .wronly, kind := .stdio })

private def baseMem : Memory :=
  memOfRegions
    [{ start := pUrandom,    perm := .rw, bytes := cstrBytes "/dev/urandom" },
     { start := pNorm,       perm := .rw, bytes := cstrBytes "//dev//./urandom" },
     { start := pSlash,      perm := .rw, bytes := cstrBytes "/dev/urandom/" },
     { start := pDot,        perm := .rw, bytes := cstrBytes "/dev/urandom/." },
     { start := pDotSlash,   perm := .rw, bytes := cstrBytes "/dev/urandom/./" },
     { start := pRel,        perm := .rw, bytes := cstrBytes "dev/urandom" },
     { start := pChild,      perm := .rw, bytes := cstrBytes "x" },
     { start := hBeneath,    perm := .rw, bytes := openHowBytes 0#64 0#64 RESOLVE_BENEATH },
     { start := hInRoot,     perm := .rw, bytes := openHowBytes 0#64 0#64 RESOLVE_IN_ROOT },
     { start := hNoSymMagic, perm := .rw,
       bytes := openHowBytes 0#64 0#64 (RESOLVE_NO_SYMLINKS ||| RESOLVE_NO_MAGICLINKS) },
     { start := hNoXdev,     perm := .rw, bytes := openHowBytes 0#64 0#64 RESOLVE_NO_XDEV },
     { start := bufAddr,     perm := .rw, bytes := List.replicate 16 0x55#8 },
     { start := partialAddr, perm := .rw, bytes := [0xaa#8, 0xbb#8] },
     { start := statAddr,    perm := .rw, bytes := List.replicate 128 0xff#8 },
     { start := iovAddr,     perm := .rw, bytes := leBytes64 bufAddr ++ leBytes64 4#64 }]

private def baseState : State := { pc := 0x1000#64, mem := baseMem, os := { fs := stdioFs } }

private def urandomEntry (cloexec nonblock append : Bool := false)
    (acc : FdAccessMode := .rdonly) : FdEntry :=
  { ino := 0, accMode := acc, append := append, cloexec := cloexec,
    nonblock := nonblock, offset := 0, kind := .devUrandom }

private def urandomState (cloexec nonblock append : Bool := false)
    (acc : FdAccessMode := .rdonly) : State :=
  { baseState with os := { fs := stdioFs.setFd 3#64 (some (urandomEntry cloexec nonblock append acc)) } }

private def mkReadOutcome (s : State) (buf : BitVec 64) (bs : List (BitVec 8)) : State :=
  applySyscallResult s
    (SyscallResult.retVal (s.mem.writeBytes buf bs) s.os (BitVec.ofNat 64 bs.length))

private def devUrandomDetResult (buf count : BitVec 64) (pos : Nat)
    (mem : Memory) (os : LinuxOsState) : Option AsmCore.SyscallResult :=
  let vaLim := arm64Abi.userVaLimit.toNat
  if decide (buf.toNat + count.toNat > vaLim) then some (SyscallResult.retVal mem os EFAULT_RET)
  else if decide (pos + count.toNat > MAX_LFS_FILESIZE) then some (SyscallResult.retVal mem os (-EINVAL))
  else
    let count' := min count.toNat MAX_RW_COUNT
    if count' == 0 then some (SyscallResult.retVal mem os 0#64)
    else if !mem.canWrite buf count' then
      if !mem.canWrite buf 1 then some (SyscallResult.retVal mem os EFAULT_RET)
      else some (SyscallResult.trap mem os "unmodeled partial-fault short read")
    else none

private theorem standard_read (s s' : State) (hnr : s.readReg64 .x8 = SYS_READ) :
    Syscall.standard s s' ↔ execReadRel s s' := by
  unfold Syscall.standard Syscall.standardTable Syscall.stdioTable Syscall.dispatch; simp [hnr]

private theorem standard_pread64 (s s' : State) (hnr : s.readReg64 .x8 = SYS_PREAD64) :
    Syscall.standard s s' ↔ execPread64Rel s s' := by
  unfold Syscall.standard Syscall.standardTable Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.dispatch
  simp [hnr, SYS_PREAD64, SYS_READ, SYS_WRITE, SYS_READV, SYS_WRITEV, SYS_EXIT, SYS_EXIT_GROUP,
    SYS_OPENAT, SYS_OPENAT2, SYS_CLOSE, SYS_FSTAT, SYS_STATX, SYS_LSEEK, SYS_PWRITE64,
    SYS_FTRUNCATE, SYS_FALLOCATE, SYS_FSYNC, SYS_FCNTL, SYS_IOCTL, SYS_GETDENTS64, SYS_MKDIRAT,
    SYS_UNLINKAT, SYS_SYMLINKAT, SYS_READLINKAT, SYS_RENAMEAT, SYS_RENAMEAT2, SYS_FCHMOD,
    SYS_FCHMODAT, SYS_UTIMENSAT, SYS_FCHDIR, SYS_UMASK]

private theorem execReadRel_urandom3 {s s' : State}
    (hfd : s.os.fs.lookupFd ((arm64Args s).a0.truncate 32) = .ok (3#64, urandomEntry)) :
    execReadRel s s' ↔
      AsmCore.execDevUrandomReadRel arm64Abi (s.readReg64 .x1) (s.readReg64 .x2) 0
        .rdonly s.mem s.os (fun r => s' = applySyscallResult s r) := by
  unfold execReadRel AsmCore.execReadRel
  have hk : (urandomEntry.kind == .devUrandom) = true := by decide
  have ha : urandomEntry.accMode = .rdonly := rfl
  simp only [hfd, hk, ha, ↓reduceIte]

private theorem execPread64Rel_urandom3 {s s' : State}
    (hpos : (s.readReg64 .x3).slt 0#64 = false)
    (hfd : s.os.fs.lookupFd ((arm64Args s).a0.truncate 32) = .ok (3#64, urandomEntry)) :
    execPread64Rel s s' ↔
      AsmCore.execDevUrandomReadRel arm64Abi (s.readReg64 .x1) (s.readReg64 .x2)
        (s.readReg64 .x3).toNat .rdonly s.mem s.os (fun r => s' = applySyscallResult s r) := by
  unfold execPread64Rel AsmCore.execPread64Rel
  have h1 : (urandomEntry.kind == .oPath) = false := by decide
  have h3 : (urandomEntry.kind == .stdio) = false := by decide
  have h4 : (urandomEntry.kind == .localDir) = false := by decide
  have h5 : (urandomEntry.kind == .devUrandom) = true := by decide
  have ha : urandomEntry.accMode = .rdonly := rfl
  simp only [hpos, hfd, h1, h3, h4, h5, ha, Bool.false_eq_true, ↓reduceIte]
  dsimp only [urandomEntry]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem execDevUrandomReadRel_ok4 {s s' : State} {buf : BitVec 64} {pos : Nat}
    (hva : decide (buf.toNat + (4#64 : BitVec 64).toNat > arm64Abi.userVaLimit.toNat) = false)
    (hlfs : decide (pos + (4#64 : BitVec 64).toNat > MAX_LFS_FILESIZE) = false)
    (hw : (!s.mem.canWrite buf 4) = false) :
    AsmCore.execDevUrandomReadRel arm64Abi buf 4#64 pos .rdonly s.mem s.os
      (fun r => s' = applySyscallResult s r) ↔
      ∃ bs : List (BitVec 8), bs.length = 4 ∧
        s' = applySyscallResult s (SyscallResult.retVal (s.mem.writeBytes buf bs) s.os 4#64) := by
  unfold AsmCore.execDevUrandomReadRel
  simp only [FdAccessMode.canRead, hva, hlfs,
    show min (4#64 : BitVec 64).toNat MAX_RW_COUNT = 4 by decide, hw,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem execDevUrandomReadRel_det {s s' : State} {buf count : BitVec 64} {pos : Nat}
    (hdet : (devUrandomDetResult buf count pos s.mem s.os).isSome = true) :
    AsmCore.execDevUrandomReadRel arm64Abi buf count pos .rdonly s.mem s.os
      (fun r => s' = applySyscallResult s r) ↔
      s' = applySyscallResult s
        ((devUrandomDetResult buf count pos s.mem s.os).getD (SyscallResult.retVal s.mem s.os 0#64)) := by
  unfold AsmCore.execDevUrandomReadRel devUrandomDetResult at *
  simp only [FdAccessMode.canRead, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at *
  revert hdet
  cases decide (buf.toNat + count.toNat > arm64Abi.userVaLimit.toNat)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases decide (pos + count.toNat > MAX_LFS_FILESIZE)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (min count.toNat MAX_RW_COUNT == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases (!s.mem.canWrite buf (min count.toNat MAX_RW_COUNT))
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, false_implies]
        · simp only [↓reduceIte]
          cases (!s.mem.canWrite buf 1)
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some, implies_true]
          · simp only [↓reduceIte, Option.getD_some, implies_true]
      · simp only [↓reduceIte, Option.getD_some, implies_true]
    · simp only [↓reduceIte, Option.getD_some, implies_true]
  · simp only [↓reduceIte, Option.getD_some, implies_true]

private theorem execReadRel_urandom3_det {s s' : State}
    (hfd : s.os.fs.lookupFd ((arm64Args s).a0.truncate 32) = .ok (3#64, urandomEntry))
    (hdet : (devUrandomDetResult (s.readReg64 .x1) (s.readReg64 .x2) 0 s.mem s.os).isSome = true)
    (hrel : execReadRel s s') :
    s' = applySyscallResult s
      ((devUrandomDetResult (s.readReg64 .x1) (s.readReg64 .x2) 0 s.mem s.os).getD
        (SyscallResult.retVal s.mem s.os 0#64)) :=
  (execDevUrandomReadRel_det hdet).mp ((execReadRel_urandom3 hfd).mp hrel)

/-! ## `openat` & `openat2` -/

private def openatBasicState : State :=
  execOpenat (mkArgs baseState atFdcwd pUrandom ((oRdonly ||| O_CLOEXEC_W32).zeroExtend 64) 0#64)

theorem openat_dev_urandom_ok :
    openatBasicState.status = .Running ∧ openatBasicState.readReg64 .x0 = 3#64 ∧
    openatBasicState.os.fs.fds 3#64 = some (urandomEntry (cloexec := true)) ∧
    openatBasicState.os.fs.tree = baseState.os.fs.tree ∧
    openatBasicState.os.trace = baseState.os.trace := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl⟩

private def checkOpenatNormalizedAndErrors : Bool :=
  let sBadDfd := execOpenat (mkArgs baseState 999#64 pUrandom 0#64 0#64)
  let normFlags := (oRdonly ||| O_CREAT_W32 ||| O_TRUNC_W32 ||| O_NOFOLLOW_W32 |||
                    O_NONBLOCK_W32 ||| O_APPEND_W32).zeroExtend 64
  let sNorm := execOpenat (mkArgs baseState atFdcwd pNorm normFlags 0o600#64)
  let sWr   := execOpenat (mkArgs baseState atFdcwd pUrandom (oWronly.zeroExtend 64) 0#64)
  let sRw   := execOpenat (mkArgs baseState atFdcwd pUrandom (oRdwr.zeroExtend 64) 0#64)
  let sPath := execOpenat (mkArgs baseState atFdcwd pUrandom (O_PATH_W32.zeroExtend 64) 0#64)
  let fDir       := (oRdonly ||| O_DIRECTORY_W32).zeroExtend 64
  let fCreat     := (oRdonly ||| O_CREAT_W32).zeroExtend 64
  let fCreatExcl := (oRdonly ||| O_CREAT_W32 ||| O_EXCL_W32).zeroExtend 64
  let fCreatDir  := (oRdonly ||| O_CREAT_W32 ||| O_DIRECTORY_W32).zeroExtend 64
  sBadDfd.status == .Running && sBadDfd.readReg64 .x0 == 3#64 &&
  sBadDfd.os.fs.fds 3#64 == some urandomEntry &&
  sNorm.status == .Running && sNorm.readReg64 .x0 == 3#64 &&
  sNorm.os.fs.fds 3#64 == some (urandomEntry (nonblock := true) (append := true)) &&
  isException sWr.status && isException sRw.status && isException sPath.status &&
  (execOpenat (mkArgs baseState atFdcwd pUrandom  fDir       0#64)).readReg64 .x0 == -ENOTDIR &&
  (execOpenat (mkArgs baseState atFdcwd pSlash    0#64       0#64)).readReg64 .x0 == -ENOTDIR &&
  (execOpenat (mkArgs baseState atFdcwd pSlash    fCreat     0#64)).readReg64 .x0 == -EISDIR &&
  (execOpenat (mkArgs baseState atFdcwd pDot      0#64       0#64)).readReg64 .x0 == -ENOTDIR &&
  (execOpenat (mkArgs baseState atFdcwd pDot      fCreat     0#64)).readReg64 .x0 == -ENOTDIR &&
  (execOpenat (mkArgs baseState atFdcwd pDotSlash 0#64       0#64)).readReg64 .x0 == -ENOTDIR &&
  (execOpenat (mkArgs baseState atFdcwd pDotSlash fCreat     0#64)).readReg64 .x0 == -ENOTDIR &&
  (execOpenat (mkArgs baseState atFdcwd pUrandom  fCreatExcl 0#64)).readReg64 .x0 == -EEXIST &&
  (execOpenat (mkArgs baseState atFdcwd pUrandom  fCreatDir  0#64)).readReg64 .x0 == -EINVAL

theorem openat_dev_urandom_normalized_and_errors : checkOpenatNormalizedAndErrors = true := by
  decide +kernel

theorem openat_dev_urandom_emfile :
    let fullFs : FsState := { fds := fun _ => some { accMode := .rdonly, kind := .stdio } }
    openatPure fullFs AT_FDCWD_W32 "/dev/urandom" oRdonly 0#32 = .errno EMFILE := by
  intro fullFs
  have hchk : AsmCore.checkOpenFlags arm64Abi oRdonly = none := by decide
  have halloc : fullFs.allocFdFrom 0 = none := by
    unfold FsState.allocFdFrom; simp [FsState.maxOpenFds, fullFs]
  unfold openatPure AsmCore.openatPure; simp [hchk, halloc]

private def checkOpenat2AndRelative : Bool :=
  let fsWithLocal := (stdioFs.setEntry ["dev"] (some .dir))
    |>.setEntry ["dev", "urandom"] (some (.file [0x42#8]))
  let rootIno := (fsWithLocal.tree.lookupName []).getD 0
  let fsRootFd := fsWithLocal.setFd 5#64 (some { ino := rootIno, accMode := .rdonly, kind := .localDir })
  let sRoot : State := { baseState with os := { fs := fsRootFd } }
  let sBen  := execOpenat2 (mkArgs baseState atFdcwd pUrandom hBeneath    24#64)
  let sInR  := execOpenat2 (mkArgs sRoot     5#64    pUrandom hInRoot     24#64)
  let sNsm  := execOpenat2 (mkArgs baseState atFdcwd pUrandom hNoSymMagic 24#64)
  let sNxd  := execOpenat2 (mkArgs baseState atFdcwd pUrandom hNoXdev     24#64)
  let sMiss := execOpenat  (mkArgs baseState atFdcwd pRel     0#64        0#64)
  let sHit  := execOpenat  (mkArgs { baseState with os := { fs := fsWithLocal } } atFdcwd pRel 0#64 0#64)
  sBen.readReg64 .x0 == -EXDEV &&
  sInR.status == .Running && sInR.readReg64 .x0 == 3#64 &&
  (sInR.os.fs.fds 3#64).map (·.kind) == some .localFile &&
  sNsm.status == .Running && sNsm.readReg64 .x0 == 3#64 &&
  sNsm.os.fs.fds 3#64 == some urandomEntry &&
  isException sNxd.status &&
  sMiss.readReg64 .x0 == -ENOENT &&
  sHit.status == .Running && sHit.readReg64 .x0 == 3#64 &&
  (sHit.os.fs.fds 3#64).map (·.kind) == some .localFile

theorem openat2_and_relative_dev_urandom : checkOpenat2AndRelative = true := by decide +kernel

/-! ## Relational `read` & `pread64` (`execReadRel`, `execPread64Rel`, `Syscall.standard`) -/

theorem read_dev_urandom_nondet_and_unlimited :
    let s1 := mkCall urandomState SYS_READ 3#64 bufAddr 4#64
    let bs0 : List (BitVec 8) := [0#8, 0#8, 0#8, 0#8]
    let bs1 : List (BitVec 8) := [0x11#8, 0x22#8, 0x33#8, 0x44#8]
    let bs2 : List (BitVec 8) := [0xde#8, 0xad#8, 0xbe#8, 0xef#8]
    let out0 := mkReadOutcome s1 bufAddr bs0
    let out1 := mkReadOutcome s1 bufAddr bs1
    let s2   := mkCall out1 SYS_READ 3#64 bufAddr 4#64
    let out2 := mkReadOutcome s2 bufAddr bs2
    execReadRel s1 out0 ∧ Syscall.standard s1 out0 ∧
    execReadRel s1 out1 ∧ Syscall.standard s1 out1 ∧
    execReadRel s2 out2 ∧ Syscall.standard s2 out2 ∧
    out0.mem.readBytes bufAddr 4 = bs0 ∧ out1.mem.readBytes bufAddr 4 = bs1 ∧
    out2.mem.readBytes bufAddr 4 = bs2 ∧
    out0.readReg64 .x0 = 4#64 ∧ out1.readReg64 .x0 = 4#64 ∧ out2.readReg64 .x0 = 4#64 ∧
    out0.os = s1.os ∧ out1.os = s1.os ∧ out2.os = s1.os := by
  intro s1 bs0 bs1 bs2 out0 out1 s2 out2
  have h1iff : ∀ s', execReadRel s1 s' ↔
      ∃ bs : List (BitVec 8), bs.length = 4 ∧
        s' = applySyscallResult s1 (SyscallResult.retVal (s1.mem.writeBytes bufAddr bs) s1.os 4#64) := by
    intro s'; rw [execReadRel_urandom3 (by decide), show s1.readReg64 .x1 = bufAddr by decide,
      show s1.readReg64 .x2 = 4#64 by decide, execDevUrandomReadRel_ok4 (by decide) (by decide) (by decide)]
  have h2iff : ∀ s', execReadRel s2 s' ↔
      ∃ bs : List (BitVec 8), bs.length = 4 ∧
        s' = applySyscallResult s2 (SyscallResult.retVal (s2.mem.writeBytes bufAddr bs) s2.os 4#64) := by
    intro s'; rw [execReadRel_urandom3 (by decide), show s2.readReg64 .x1 = bufAddr by decide,
      show s2.readReg64 .x2 = 4#64 by decide, execDevUrandomReadRel_ok4 (by decide) (by decide) (by decide)]
  have h0 := (h1iff out0).mpr ⟨bs0, rfl, rfl⟩
  have h1 := (h1iff out1).mpr ⟨bs1, rfl, rfl⟩
  have h2 := (h2iff out2).mpr ⟨bs2, rfl, rfl⟩
  exact ⟨h0, (standard_read s1 out0 (by decide)).mpr h0, h1, (standard_read s1 out1 (by decide)).mpr h1,
         h2, (standard_read s2 out2 (by decide)).mpr h2,
         by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

theorem read_dev_urandom_negative_soundness :
    let s := mkCall urandomState SYS_READ 3#64 bufAddr 4#64
    let badRet   := (s.writeReg64 .x0 0#64).advancePC
    let badOob   := ((s.setMem (s.mem.writeBytes bufAddr [1#8, 2#8, 3#8, 4#8, 0xee#8])).writeReg64 .x0 4#64).advancePC
    let badOs    := applySyscallResult s
      (SyscallResult.retVal (s.mem.writeBytes bufAddr [1#8, 2#8, 3#8, 4#8])
        (s.os.setFs (s.os.fs.setFd 3#64 (some { urandomEntry with offset := 4 }))) 4#64)
    let sUnmap   := mkCall urandomState SYS_READ 3#64 unmappedAddr 4#64
    let badUnmap := (sUnmap.writeReg64 .x0 4#64).advancePC
    ¬ execReadRel s badRet ∧ ¬ execReadRel s badOob ∧
    ¬ execReadRel s badOs ∧ ¬ execReadRel sUnmap badUnmap := by
  intro s badRet badOob badOs sUnmap badUnmap
  have hchar : ∀ s', execReadRel s s' →
      ∃ bs : List (BitVec 8), bs.length = 4 ∧
        s' = applySyscallResult s (SyscallResult.retVal (s.mem.writeBytes bufAddr bs) s.os 4#64) := by
    intro s' h; rw [execReadRel_urandom3 (by decide), show s.readReg64 .x1 = bufAddr by decide,
      show s.readReg64 .x2 = 4#64 by decide, execDevUrandomReadRel_ok4 (by decide) (by decide) (by decide)] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rcases hchar badRet h with ⟨bs, _, heq⟩
    have h0 : badRet.readReg64 .x0 = 0#64 := by decide
    rw [heq] at h0
    have h4 : (applySyscallResult s
        (SyscallResult.retVal (s.mem.writeBytes bufAddr bs) s.os 4#64)).readReg64 .x0 = 4#64 := by
      simp [AsmCore.SyscallResult.retVal, CpuState.readReg64, RegFile.read, RegFile.write]
    rw [h4] at h0; cases h0
  · intro h; rcases hchar badOob h with ⟨bs, hlen, heq⟩
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hlen
    have hbyte : badOob.mem.read8 (bufAddr + 4#64) = 0xee#8 := by decide
    rw [heq] at hbyte
    have h55 : (s.mem.writeBytes bufAddr [b0, b1, b2, b3]).read8 (bufAddr + 4#64) = 0x55#8 := by
      simp only [Mem.writeBytes, Mem.write8, Mem.read8, bufAddr]
      have h0 : 0x30000#64 + 4#64 ≠ 0x30000#64 := by decide
      have h1 : 0x30000#64 + 4#64 ≠ 0x30000#64 + 1#64 := by decide
      have h2 : 0x30000#64 + 4#64 ≠ 0x30000#64 + 1#64 + 1#64 := by decide
      have h3 : 0x30000#64 + 4#64 ≠ 0x30000#64 + 1#64 + 1#64 + 1#64 := by decide
      simp only [h0, h1, h2, h3, ↓reduceIte]
      decide
    change (s.mem.writeBytes bufAddr [b0, b1, b2, b3]).read8 (bufAddr + 4#64) = 0xee#8 at hbyte
    rw [h55] at hbyte; cases hbyte
  · intro h; rcases hchar badOs h with ⟨_, _, heq⟩
    have hoff : (badOs.os.fs.fds 3#64).map (·.offset) = some 4 := by decide
    rw [heq] at hoff
    have h0 : (s.os.fs.fds 3#64).map (·.offset) = some 0 := by decide
    change (s.os.fs.fds 3#64).map (·.offset) = some 4 at hoff
    rw [h0] at hoff; cases hoff
  · intro h
    rw [execReadRel_urandom3 (by decide +kernel), execDevUrandomReadRel_det (by decide +kernel)] at h
    have hret : badUnmap.readReg64 .x0 = 4#64 := by decide +kernel
    rw [h] at hret
    have hef : (applySyscallResult sUnmap
        ((devUrandomDetResult (sUnmap.readReg64 .x1) (sUnmap.readReg64 .x2) 0
          sUnmap.mem sUnmap.os).getD (SyscallResult.retVal sUnmap.mem sUnmap.os 0#64))).readReg64 .x0 =
        EFAULT_RET := by decide +kernel
    rw [hef] at hret; cases hret

theorem read_dev_urandom_zero_and_efault :
    let sZeroOk   := mkCall urandomState SYS_READ 3#64 unmappedAddr 0#64
    let sZeroHigh := mkCall urandomState SYS_READ 3#64 (BitVec.ofNat 64 (USER_VA_LIMIT + 16)) 0#64
    let sEfault   := mkCall urandomState SYS_READ 3#64 unmappedAddr 4#64
    (∀ s', execReadRel sZeroOk   s' → s'.readReg64 .x0 = 0#64 ∧ s'.status = .Running) ∧
    (∀ s', execReadRel sZeroHigh s' → s'.readReg64 .x0 = EFAULT_RET ∧ s'.status = .Running) ∧
    (∀ s', execReadRel sEfault   s' → s'.readReg64 .x0 = EFAULT_RET ∧ s'.status = .Running) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s' h; rw [execReadRel_urandom3_det (by decide +kernel) (by decide +kernel) h]; decide +kernel
  · intro s' h; rw [execReadRel_urandom3_det (by decide +kernel) (by decide +kernel) h]; decide +kernel
  · intro s' h; rw [execReadRel_urandom3_det (by decide +kernel) (by decide +kernel) h]; decide +kernel

theorem read_dev_urandom_partial_and_neg_count :
    let sPartial  := mkCall urandomState SYS_READ 3#64 partialAddr 4#64
    -- On AArch64 (`USER_VA_LIMIT = 2^48`), `count > MAX_LFS_FILESIZE` fails `access_ok` (`-EFAULT`)
    -- before `rw_verify_area` (matching Linux `vfs_read`); `rw_verify_area` `-EINVAL` is exercised
    -- via `pread64` with `pos + count > MAX_LFS_FILESIZE` below.
    let sNegCount := mkCall urandomState SYS_READ 3#64 bufAddr 0x8000000000000000#64
    (∀ s', execReadRel sPartial  s' → isException s'.status = true) ∧
    (∀ s', execReadRel sNegCount s' → s'.readReg64 .x0 = EFAULT_RET ∧ s'.status = .Running) := by
  refine ⟨?_, ?_⟩
  · intro s' h; rw [execReadRel_urandom3_det (by decide +kernel) (by decide +kernel) h]; decide +kernel
  · intro s' h; rw [execReadRel_urandom3_det (by decide +kernel) (by decide +kernel) h]; decide +kernel

theorem read_dev_urandom_witness_sound :
    let s := mkCall urandomState SYS_READ 3#64 bufAddr 4#64
    let byteFn := fun i : Nat => BitVec.ofNat 8 (0xa0 + i)
    let sw := execReadWith byteFn s
    let sd := execReadDefault s
    execReadRel s sw ∧ Syscall.standard s sw ∧
    execReadRel s sd ∧ Syscall.standard s sd ∧
    sw.mem.readBytes bufAddr 4 = [0xa0#8, 0xa1#8, 0xa2#8, 0xa3#8] ∧
    sd.mem.readBytes bufAddr 4 = [0#8, 0#8, 0#8, 0#8] ∧
    sw.readReg64 .x0 = 4#64 ∧ sd.readReg64 .x0 = 4#64 := by
  intro s byteFn sw sd
  have hnr : s.readReg64 .x8 = SYS_READ := by decide
  have hw := execReadWith_rel byteFn s
  have hd := execReadDefault_rel s
  exact ⟨hw, (standard_read s sw hnr).mpr hw, hd, (standard_read s sd hnr).mpr hd,
         by decide, by decide, by decide, by decide⟩

theorem pread64_dev_urandom_nondet_and_errors :
    let s := mkCall urandomState SYS_PREAD64 3#64 bufAddr 4#64 100#64
    let bs0 : List (BitVec 8) := [0x01#8, 0x02#8, 0x03#8, 0x04#8]
    let bs1 : List (BitVec 8) := [0xfe#8, 0xdc#8, 0xba#8, 0x98#8]
    let out0 := mkReadOutcome s bufAddr bs0
    let out1 := mkReadOutcome s bufAddr bs1
    let bad  := (s.writeReg64 .x0 0#64).advancePC
    let sNegPos   := mkCall urandomState SYS_PREAD64 3#64 bufAddr 4#64 (-1#64)
    let sOverflow := mkCall urandomState SYS_PREAD64 3#64 bufAddr 4#64 0x7ffffffffffffffe#64
    execPread64Rel s out0 ∧ Syscall.standard s out0 ∧
    execPread64Rel s out1 ∧ Syscall.standard s out1 ∧
    out0.os = s.os ∧ out1.os = s.os ∧ ¬ execPread64Rel s bad ∧
    (∀ s', execPread64Rel sNegPos   s' → s'.readReg64 .x0 = -EINVAL ∧ s'.status = .Running) ∧
    (∀ s', execPread64Rel sOverflow s' → s'.readReg64 .x0 = -EINVAL ∧ s'.status = .Running) := by
  intro s bs0 bs1 out0 out1 bad sNegPos sOverflow
  have hiff : ∀ s', execPread64Rel s s' ↔
      ∃ bs : List (BitVec 8), bs.length = 4 ∧
        s' = applySyscallResult s (SyscallResult.retVal (s.mem.writeBytes bufAddr bs) s.os 4#64) := by
    intro s'; rw [execPread64Rel_urandom3 (by decide) (by decide),
      show s.readReg64 .x1 = bufAddr by decide, show s.readReg64 .x2 = 4#64 by decide,
      show (s.readReg64 .x3).toNat = 100 by decide,
      execDevUrandomReadRel_ok4 (by decide) (by decide) (by decide)]
  have h0 := (hiff out0).mpr ⟨bs0, rfl, rfl⟩
  have h1 := (hiff out1).mpr ⟨bs1, rfl, rfl⟩
  have hnr : s.readReg64 .x8 = SYS_PREAD64 := by decide
  refine ⟨h0, (standard_pread64 s out0 hnr).mpr h0, h1, (standard_pread64 s out1 hnr).mpr h1,
          rfl, rfl, ?_, ?_, ?_⟩
  · intro h; rcases (hiff bad).mp h with ⟨bs, _, heq⟩
    have hret : bad.readReg64 .x0 = 0#64 := by decide
    rw [heq] at hret
    have h4 : (applySyscallResult s
        (SyscallResult.retVal (s.mem.writeBytes bufAddr bs) s.os 4#64)).readReg64 .x0 = 4#64 := by
      simp [AsmCore.SyscallResult.retVal, CpuState.readReg64, RegFile.read, RegFile.write]
    rw [h4] at hret; cases hret
  · intro s' h; unfold execPread64Rel AsmCore.execPread64Rel at h
    simp only [show (arm64Args sNegPos).a3.slt 0#64 = true by decide, ↓reduceIte] at h
    rw [h]; decide
  · intro s' h
    rw [execPread64Rel_urandom3 (by decide +kernel) (by decide +kernel),
        execDevUrandomReadRel_det (by decide +kernel)] at h
    rw [h]; decide +kernel

/-! ## `close`, `fstat`, `lseek`, Companion Syscalls, & `auxv.randomBytes` -/

private def checkCloseFstatLseek : Bool :=
  let s := urandomState
  let sClose   := execClose (mkArgs s 3#64)
  let sFstat   := execFstat (mkArgs s 3#64 statAddr)
  let sFstatEf := execFstat (mkArgs s 3#64 unmappedAddr)
  let expectedStat : List (BitVec 8) :=
    leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes32 0x21b6#32 ++ leBytes32 1#32 ++
    leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0x109#64 ++ leBytes64 0#64 ++
    leBytes64 0#64 ++ leBytes32 4096#32 ++ leBytes32 0#32 ++ leBytes64 0#64 ++
    List.replicate 56 0#8
  let lseekOk := ([0#64, 1#64, 2#64, 3#64, 4#64] : List (BitVec 64)).all fun w =>
    ([100#64, -5#64] : List (BitVec 64)).all fun off =>
      let r := execLseek (mkArgs s 3#64 off w)
      r.status == .Running && r.readReg64 .x0 == 0#64 && r.os.fs.fds 3#64 == s.os.fs.fds 3#64
  sClose.status == .Running && sClose.readReg64 .x0 == 0#64 && sClose.os.fs.fds 3#64 == none &&
  sFstat.status == .Running && sFstat.readReg64 .x0 == 0#64 &&
  expectedStat.length == 128 && sFstat.mem.readBytes statAddr 128 == expectedStat &&
  sFstatEf.status == .Running && sFstatEf.readReg64 .x0 == EFAULT_RET &&
  lseekOk && (execLseek (mkArgs s 3#64 0#64 5#64)).readReg64 .x0 == -EINVAL

theorem close_fstat_lseek_dev_urandom : checkCloseFstatLseek = true := by decide +kernel

private def checkCompanionSyscalls : Bool :=
  let s   := urandomState (cloexec := true) (nonblock := true) (append := true)
  let sRw := urandomState (acc := .rdwr)
  let sSetFd := execFcntl (mkArgs s 3#64 (F_SETFD_W32.zeroExtend 64) 0#64)
  let expectedFlags : BitVec 64 :=
    O_APPEND_W32.zeroExtend 64 ||| O_NONBLOCK_W32.zeroExtend 64 ||| O_LARGEFILE_W32.zeroExtend 64
  (execWrite    (mkArgs s 3#64 bufAddr 4#64)).readReg64 .x0 == -EBADF &&
  (execPwrite64 (mkArgs s 3#64 bufAddr 4#64 0#64)).readReg64 .x0 == -EBADF &&
  (execFsync     (mkArgs s 3#64)).readReg64 .x0 == -EINVAL &&
  (execFtruncate (mkArgs s 3#64 0#64)).readReg64 .x0 == -EINVAL &&
  (execFallocate (mkArgs s   3#64 0#64 0#64 16#64)).readReg64 .x0 == -EBADF &&
  (execFallocate (mkArgs sRw 3#64 0#64 0#64 16#64)).readReg64 .x0 == -ENODEV &&
  (execFchdir            (mkArgs s 3#64)).readReg64 .x0 == -ENOTDIR &&
  (execGetdents64Default (mkArgs s 3#64 bufAddr 16#64)).readReg64 .x0 == -ENOTDIR &&
  (execOpenat            (mkArgs s 3#64 pChild 0#64 0#64)).readReg64 .x0 == -ENOTDIR &&
  (execFcntl (mkArgs s 3#64 (F_GETFD_W32.zeroExtend 64) 0#64)).readReg64 .x0 == 1#64 &&
  sSetFd.readReg64 .x0 == 0#64 &&
  (execFcntl (mkArgs sSetFd 3#64 (F_GETFD_W32.zeroExtend 64) 0#64)).readReg64 .x0 == 0#64 &&
  (execFcntl (mkArgs s 3#64 fGetfl 0#64)).readReg64 .x0 == expectedFlags &&
  isException (execReadv     (mkArgs s 3#64 iovAddr 1#64)).status &&
  isException (execFchmod    (mkArgs s 3#64 0o600#64)).status &&
  isException (execUtimensat (mkArgs s 3#64 0#64 0#64 0#64)).status

theorem companion_syscalls_on_dev_urandom : checkCompanionSyscalls = true := by decide +kernel

private def findAuxvVal (m : Memory) (addr : BitVec 64) (tag : BitVec 64) : Nat → Option (BitVec 64)
  | 0 => none
  | fuel + 1 =>
    let k := m.read64 addr
    let v := m.read64 (addr + 8#64)
    if k == tag then some v
    else if k == AuxvTag.null then none
    else findAuxvVal m (addr + 16#64) tag fuel

private def checkAuxvRandomBytes : Bool :=
  let seed : List (BitVec 8) :=
    [0x01#8, 0x23#8, 0x45#8, 0x67#8, 0x89#8, 0xab#8, 0xcd#8, 0xef#8,
     0xfe#8, 0xdc#8, 0xba#8, 0x98#8, 0x76#8, 0x54#8, 0x32#8, 0x10#8]
  let img : ElfImage := {
    entry := 0x400000#64, phdrVaddr := 0x400040#64, phnum := 1,
    segments := [], brkStart := 0x401000#64
  }
  let inputs : ProcessInputs := {
    argv := [bytesOfString "prog"],
    init := { auxv := { randomBytes := seed } }
  }
  match buildInitialStack img inputs with
  | .ok (sp, stackReg) =>
    let m := memOfRegions [stackReg]
    match findAuxvVal m (sp + 32#64) AuxvTag.random 32 with
    | some randAddr => m.readBytes randAddr 16 == seed
    | none => false
  | .error _ => false

theorem auxv_random_bytes_intact : checkAuxvRandomBytes = true := by decide +kernel

end Arm64.Testing.Regression.DevUrandom
