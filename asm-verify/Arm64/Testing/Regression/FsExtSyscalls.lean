/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Testing.Regression.StdSyscalls

/-!
# Extended Linux AArch64 File-System Syscall Regression Tests

Kernel-checked conformance, independent byte-layout oracles, relational tests, and universal
symbolic proofs covering all 17 extended Linux AArch64 file-system syscalls:
- `openat2` (`SYS_OPENAT2 = 437`)
- `pwrite64` (`SYS_PWRITE64 = 68`), `ftruncate` (`SYS_FTRUNCATE = 46`),
  `fallocate` (`SYS_FALLOCATE = 47`), `fsync` (`SYS_FSYNC = 82`)
- `statx` (`SYS_STATX = 291`), `getdents64` (`SYS_GETDENTS64 = 61`)
- `mkdirat` (`SYS_MKDIRAT = 34`), `unlinkat` (`SYS_UNLINKAT = 35`),
  `symlinkat` (`SYS_SYMLINKAT = 36`), `readlinkat` (`SYS_READLINKAT = 78`),
  `renameat2` (`SYS_RENAMEAT2 = 276`)
- `fchmod` (`SYS_FCHMOD = 52`), `fchmodat` (`SYS_FCHMODAT = 53`),
  `utimensat` (`SYS_UTIMENSAT = 88`), `fchdir` (`SYS_FCHDIR = 50`),
  `umask` (`SYS_UMASK = 166`)
-/

public section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Arm64.Testing.Regression.FsExtSyscalls

open Arm64
open Arm64.Testing.Regression.StdSyscalls

/-! ## Independent Linux UAPI Byte-List Oracles -/

private def u16LE (v : BitVec 16) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8]

private def u32LE (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

private def u64LE (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

/-- Encode an ASCII `String` as a NUL-terminated byte list. -/
def cstrBytes (s : String) : List (BitVec 8) :=
  s.toList.map (fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]

/-- 64-bit sign-extended `AT_FDCWD` (`-100`) argument value. -/
def atFdcwd64 : BitVec 64 := 0xffffffffffffff9c#64

/-- Independent little-endian serializer for Linux `struct open_how`
    (`include/uapi/linux/openat2.h`, 24-byte header `{ __u64 flags; __u64 mode; __u64 resolve; }`
    plus optional caller-supplied trailing extension bytes). -/
def openHowBytes (flags mode resolve : BitVec 64) (tail : List (BitVec 8) := []) : List (BitVec 8) :=
  u64LE flags ++ u64LE mode ++ u64LE resolve ++ tail

/-- Independent little-endian byte oracle for the 256-byte Linux `struct statx` layout
    (`include/uapi/linux/stat.h:99-193`):
    - `+0x00` (4B): `stx_mask` = `STATX_BASIC_STATS` (`0x000007ff`)
    - `+0x04` (4B): `stx_blksize` = `4096` (`0x00001000`)
    - `+0x08` (8B): `stx_attributes` = `0`
    - `+0x10` (4B): `stx_nlink`
    - `+0x14` (4B): `stx_uid` = `0`
    - `+0x18` (4B): `stx_gid` = `0`
    - `+0x1c` (2B): `stx_mode`
    - `+0x1e` (2B): `__spare0` = `0`
    - `+0x20` (8B): `stx_ino`
    - `+0x28` (8B): `stx_size`
    - `+0x30` (8B): `stx_blocks`
    - `+0x38` (8B): `stx_attributes_mask` = `0`
    - `+0x40..+0xff` (192B): zeroed timestamps, device IDs, and spare fields. -/
def expectedStatxBytes (ino : BitVec 64) (mode : BitVec 16) (nlink : BitVec 32)
    (size blocks : BitVec 64) : List (BitVec 8) :=
  [0xff#8, 0x07#8, 0x00#8, 0x00#8] ++
  [0x00#8, 0x10#8, 0x00#8, 0x00#8] ++
  List.replicate 8 0#8 ++
  u32LE nlink ++
  List.replicate 8 0#8 ++
  u16LE mode ++
  [0x00#8, 0x00#8] ++
  u64LE ino ++
  u64LE size ++
  u64LE blocks ++
  List.replicate 8 0#8 ++
  List.replicate 192 0#8

/-- Independent little-endian byte oracle for one 8-byte-aligned `struct linux_dirent64` record
    (`include/linux/dirent.h`: 8B `d_ino`, 8B `d_off`, 2B `d_reclen`, 1B `d_type`, `d_name`, NUL,
    and zero padding up to `((19 + nameBytes.length + 1 + 7) / 8) * 8`). -/
def expectedDirent64Bytes (ino off : BitVec 64) (dtype : BitVec 8)
    (nameBytes : List (BitVec 8)) : List (BitVec 8) :=
  let rawLen := 19 + nameBytes.length + 1
  let reclen := ((rawLen + 7) / 8) * 8
  let padLen := reclen - rawLen
  u64LE ino ++ u64LE off ++ u16LE (BitVec.ofNat 16 reclen) ++
    [dtype] ++ nameBytes ++ [0#8] ++ List.replicate padLen 0#8

/-- Independent little-endian 32-byte serializer for `struct __kernel_timespec times[2]`
    passed to `utimensat(2)`. -/
def utimensPairBytes (atimeSec atimeNsec mtimeSec mtimeNsec : BitVec 64) : List (BitVec 8) :=
  u64LE atimeSec ++ u64LE atimeNsec ++ u64LE mtimeSec ++ u64LE mtimeNsec

/-- Populate standard stream descriptors `0, 1, 2` on `fs`. -/
def withStdio (fs : FsState) : FsState :=
  (fs.setFd 0#64 (some (stdioDesc .rdonly)))
    |>.setFd 1#64 (some (stdioDesc .wronly))
    |>.setFd 2#64 (some (stdioDesc .wronly))

/-! ## `openat2` (`SYS_OPENAT2 = 437`) -/

/-- Conformance checks for `execOpenat2`: `RESOLVE_BENEATH`, `RESOLVE_NO_SYMLINKS`,
    `RESOLVE_IN_ROOT`, `O_PATH | O_NOFOLLOW` on symlinks, `pathname = "."` on unlinked `dfd`,
    `O_CREAT` + `umask` masking (including non-`0o600` modes without trapping), `usize` bounds
    (`< 24` `-EINVAL`, `> 4096` and non-zero trailing bytes `-E2BIG`, zero-padded `size = 32`),
    and invalid/unmodeled flag/mode/resolve combinations. -/
def checkOpenat2 : Bool :=
  let pFile       : BitVec 64 := 0x20000#64
  let pAbsFile    : BitVec 64 := 0x20020#64
  let pEscape     : BitVec 64 := 0x20040#64
  let pInLink     : BitVec 64 := 0x20060#64
  let pAbsLink    : BitVec 64 := 0x20080#64
  let pEscLink    : BitVec 64 := 0x200a0#64
  let pViaLinkDir : BitVec 64 := 0x200c0#64
  let pClampIn    : BitVec 64 := 0x200e0#64
  let pAbsInner   : BitVec 64 := 0x20100#64
  let pDot        : BitVec 64 := 0x20120#64
  let pChild      : BitVec 64 := 0x20140#64
  let pNew666     : BitVec 64 := 0x20160#64
  let pNew444     : BitVec 64 := 0x20180#64
  let pNewSlash   : BitVec 64 := 0x201a0#64
  let pEph        : BitVec 64 := 0x201c0#64
  let howBase     : BitVec 64 := 0x21000#64
  let hRd         := howBase + 0x00#64
  let hBeneath    := howBase + 0x20#64
  let hNoSym      := howBase + 0x40#64
  let hInRoot     := howBase + 0x60#64
  let hBenInRoot  := howBase + 0x80#64
  let hPathNoFol  := howBase + 0xa0#64
  let hNoFol      := howBase + 0xc0#64
  let hPathDirNf  := howBase + 0xe0#64
  let hPathRdwr   := howBase + 0x100#64
  let hCreat666   := howBase + 0x120#64
  let hCreat444   := howBase + 0x140#64
  let hCreatExcl  := howBase + 0x160#64
  let hCreatDir   := howBase + 0x180#64
  let hBadModeNoC := howBase + 0x1a0#64
  let hBadModeHi  := howBase + 0x1c0#64
  let hBadFlags   := howBase + 0x1e0#64
  let hBadResolve := howBase + 0x200#64
  let hCachedCr   := howBase + 0x220#64
  let hCachedRd   := howBase + 0x240#64
  let hNoatime    := howBase + 0x260#64
  let hZeroTail32 := howBase + 0x280#64
  let hNzTail32   := howBase + 0x2c0#64
  let hDirRd      := howBase + 0x300#64
  let oCreat      : BitVec 64 := O_CREAT_W32.zeroExtend 64
  let oExcl       : BitVec 64 := O_EXCL_W32.zeroExtend 64
  let oDir        : BitVec 64 := O_DIRECTORY_W32.zeroExtend 64
  let oNoFol      : BitVec 64 := O_NOFOLLOW_W32.zeroExtend 64
  let oPath       : BitVec 64 := O_PATH_W32.zeroExtend 64
  let oCloexec    : BitVec 64 := O_CLOEXEC_W32.zeroExtend 64
  let mem0 := memOfRegions
    [{ start := pFile,       perm := .rw, bytes := cstrBytes "file.txt" },
     { start := pAbsFile,    perm := .rw, bytes := cstrBytes "/file.txt" },
     { start := pEscape,     perm := .rw, bytes := cstrBytes "../outside.txt" },
     { start := pInLink,     perm := .rw, bytes := cstrBytes "inlink" },
     { start := pAbsLink,    perm := .rw, bytes := cstrBytes "abslink" },
     { start := pEscLink,    perm := .rw, bytes := cstrBytes "esclink" },
     { start := pViaLinkDir, perm := .rw, bytes := cstrBytes "linkdir/file.txt" },
     { start := pClampIn,    perm := .rw, bytes := cstrBytes "../../file.txt" },
     { start := pAbsInner,   perm := .rw, bytes := cstrBytes "absinner" },
     { start := pDot,        perm := .rw, bytes := cstrBytes "." },
     { start := pChild,      perm := .rw, bytes := cstrBytes "child" },
     { start := pNew666,     perm := .rw, bytes := cstrBytes "new666.txt" },
     { start := pNew444,     perm := .rw, bytes := cstrBytes "new444.txt" },
     { start := pNewSlash,   perm := .rw, bytes := cstrBytes "newdir/" },
     { start := pEph,        perm := .rw, bytes := cstrBytes "ephemeral" },
     { start := hRd,         perm := .rw, bytes := openHowBytes 0#64 0#64 0#64 },
     { start := hBeneath,    perm := .rw, bytes := openHowBytes 0#64 0#64 RESOLVE_BENEATH },
     { start := hNoSym,      perm := .rw, bytes := openHowBytes 0#64 0#64 RESOLVE_NO_SYMLINKS },
     { start := hInRoot,     perm := .rw, bytes := openHowBytes 0#64 0#64 RESOLVE_IN_ROOT },
     { start := hBenInRoot,  perm := .rw, bytes := openHowBytes 0#64 0#64 (RESOLVE_BENEATH ||| RESOLVE_IN_ROOT) },
     { start := hPathNoFol,  perm := .rw, bytes := openHowBytes (oPath ||| oNoFol ||| oCloexec) 0#64 0#64 },
     { start := hNoFol,      perm := .rw, bytes := openHowBytes oNoFol 0#64 0#64 },
     { start := hPathDirNf,  perm := .rw, bytes := openHowBytes (oPath ||| oDir ||| oNoFol) 0#64 0#64 },
     { start := hPathRdwr,   perm := .rw, bytes := openHowBytes (oPath ||| 2#64) 0#64 0#64 },
     { start := hCreat666,   perm := .rw, bytes := openHowBytes (2#64 ||| oCreat) 0o666#64 0#64 },
     { start := hCreat444,   perm := .rw, bytes := openHowBytes (0#64 ||| oCreat) 0o444#64 0#64 },
     { start := hCreatExcl,  perm := .rw, bytes := openHowBytes (2#64 ||| oCreat ||| oExcl) 0o644#64 0#64 },
     { start := hCreatDir,   perm := .rw, bytes := openHowBytes (oCreat ||| oDir) 0o644#64 0#64 },
     { start := hBadModeNoC, perm := .rw, bytes := openHowBytes 0#64 0o644#64 0#64 },
     { start := hBadModeHi,  perm := .rw, bytes := openHowBytes oCreat 0o10644#64 0#64 },
     { start := hBadFlags,   perm := .rw, bytes := openHowBytes (1#64 <<< 60) 0#64 0#64 },
     { start := hBadResolve, perm := .rw, bytes := openHowBytes 0#64 0#64 0x40#64 },
     { start := hCachedCr,   perm := .rw, bytes := openHowBytes oCreat 0o644#64 0x20#64 },
     { start := hCachedRd,   perm := .rw, bytes := openHowBytes 0#64 0#64 0x20#64 },
     { start := hNoatime,    perm := .rw, bytes := openHowBytes 0x40000#64 0#64 0#64 },
     { start := hZeroTail32, perm := .rw, bytes := openHowBytes 0#64 0#64 0#64 (List.replicate 8 0#8) },
     { start := hNzTail32,   perm := .rw, bytes := openHowBytes 0#64 0#64 0#64 (List.replicate 7 0#8 ++ [0x01#8]) },
     { start := hDirRd,      perm := .rw, bytes := openHowBytes oDir 0#64 0#64 },
     { start := BitVec.ofNat 64 USER_VA_LIMIT, perm := .rw, bytes := openHowBytes 0#64 0#64 0#64 },
     { start := 0x91000#64 + 24#64, perm := .rw, bytes := List.replicate 7 0#8 ++ [0x01#8] }]
  let fsBase := withStdio
    ((({} : FsState).setUmask 0o027#16)
      |>.setEntry ["outside.txt"] (some (.file [0x99#8]))
      |>.setEntry ["sub"] (some .dir)
      |>.setEntry ["sub", "file.txt"] (some (.file [0x61#8, 0x62#8]))
      |>.setEntry ["sub", "inlink"] (some (.symlink [0x66#8, 0x69#8, 0x6c#8, 0x65#8, 0x2e#8, 0x74#8, 0x78#8, 0x74#8]))
      |>.setEntry ["sub", "abslink"] (some (.symlink [0x2f#8, 0x6f#8, 0x75#8, 0x74#8, 0x73#8, 0x69#8, 0x64#8, 0x65#8, 0x2e#8, 0x74#8, 0x78#8, 0x74#8]))
      |>.setEntry ["sub", "esclink"] (some (.symlink [0x2e#8, 0x2e#8, 0x2f#8, 0x6f#8, 0x75#8, 0x74#8, 0x73#8, 0x69#8, 0x64#8, 0x65#8, 0x2e#8, 0x74#8, 0x78#8, 0x74#8]))
      |>.setEntry ["sub", "absinner"] (some (.symlink [0x2f#8, 0x66#8, 0x69#8, 0x6c#8, 0x65#8, 0x2e#8, 0x74#8, 0x78#8, 0x74#8]))
      |>.setEntry ["linkdir"] (some (.symlink [0x73#8, 0x75#8, 0x62#8]))
      |>.setEntry ["ephemeral"] (some .dir))
  let subIno    := (fsBase.tree.lookupName ["sub"]).getD 0
  let fileIno   := (fsBase.tree.lookupName ["sub", "file.txt"]).getD 0
  let inLinkIno := (fsBase.tree.lookupName ["sub", "inlink"]).getD 0
  let ephIno    := (fsBase.tree.lookupName ["ephemeral"]).getD 0
  let fs0 := (fsBase.setFd 3#64 (some { ino := subIno, accMode := .rdonly, kind := .localDir }))
    |>.setFd 4#64 (some { ino := ephIno, accMode := .rdonly, kind := .localDir })
  let s0 : State := { pc := 0x1000#64, mem := mem0, os := { fs := fs0 } }
  -- 1. `RESOLVE_BENEATH`
  let sBenOk      := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hBeneath 24#64 0#64 0#64
  let sBenInSym   := callSyscall6 s0 SYS_OPENAT2 3#64 pInLink hBeneath 24#64 0#64 0#64
  let sBenAbs     := callSyscall6 s0 SYS_OPENAT2 3#64 pAbsFile hBeneath 24#64 0#64 0#64
  let sBenEsc     := callSyscall6 s0 SYS_OPENAT2 3#64 pEscape hBeneath 24#64 0#64 0#64
  let sBenAbsSym  := callSyscall6 s0 SYS_OPENAT2 3#64 pAbsLink hBeneath 24#64 0#64 0#64
  let sBenEscSym  := callSyscall6 s0 SYS_OPENAT2 3#64 pEscLink hBeneath 24#64 0#64 0#64
  -- 2. `RESOLVE_NO_SYMLINKS`
  let sNoSymOk    := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hNoSym 24#64 0#64 0#64
  let sNoSymLeaf  := callSyscall6 s0 SYS_OPENAT2 3#64 pInLink hNoSym 24#64 0#64 0#64
  let sNoSymInter := callSyscall6 s0 SYS_OPENAT2 atFdcwd64 pViaLinkDir hNoSym 24#64 0#64 0#64
  -- 3. `RESOLVE_IN_ROOT`
  let sInRootAbs  := callSyscall6 s0 SYS_OPENAT2 3#64 pAbsFile hInRoot 24#64 0#64 0#64
  let sInRootClmp := callSyscall6 s0 SYS_OPENAT2 3#64 pClampIn hInRoot 24#64 0#64 0#64
  let sInRootSym  := callSyscall6 s0 SYS_OPENAT2 3#64 pAbsInner hInRoot 24#64 0#64 0#64
  let sBenAndRoot := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hBenInRoot 24#64 0#64 0#64
  -- 4. `O_PATH | O_NOFOLLOW` on symlink (plus negative `O_NOFOLLOW`, `O_PATH | O_DIRECTORY`, `O_PATH | O_RDWR`)
  let sPathSym    := callSyscall6 s0 SYS_OPENAT2 3#64 pInLink hPathNoFol 24#64 0#64 0#64
  let sNoFolSym   := callSyscall6 s0 SYS_OPENAT2 3#64 pInLink hNoFol 24#64 0#64 0#64
  let sPathDirSym := callSyscall6 s0 SYS_OPENAT2 3#64 pInLink hPathDirNf 24#64 0#64 0#64
  let sPathBadFlg := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hPathRdwr 24#64 0#64 0#64
  -- 5. `pathname = "."` on unlinked `dfd` (vs child lookup `-ENOENT`)
  let sUnlinkEph  := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pEph (AT_REMOVEDIR_W32.zeroExtend 64) 0#64 0#64 0#64
  let sReopenDot  := callSyscall6 sUnlinkEph SYS_OPENAT2 4#64 pDot hDirRd 24#64 0#64 0#64
  let sUnlChild   := callSyscall6 sUnlinkEph SYS_OPENAT2 4#64 pChild hRd 24#64 0#64 0#64
  -- 6. `O_CREAT` + `umask` (`0o027`) without `0o600` trap, `O_CREAT|O_EXCL`, trailing `'/'`
  let sCreat666   := callSyscall6 s0 SYS_OPENAT2 3#64 pNew666 hCreat666 24#64 0#64 0#64
  let sCreat444   := callSyscall6 s0 SYS_OPENAT2 3#64 pNew444 hCreat444 24#64 0#64 0#64
  let sExclFile   := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hCreatExcl 24#64 0#64 0#64
  let sExclSym    := callSyscall6 s0 SYS_OPENAT2 3#64 pInLink hCreatExcl 24#64 0#64 0#64
  let sCreatSlash := callSyscall6 s0 SYS_OPENAT2 3#64 pNewSlash hCreat666 24#64 0#64 0#64
  -- 7. `usize` and `open_how` validation + bad flag/mode/resolve combos
  let sSmallSize  := callSyscall6 s0 SYS_OPENAT2 3#64 pFile 0x90000#64 23#64 0#64 0#64
  let sBigSize    := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hRd 4097#64 0#64 0#64
  let sZeroTail   := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hZeroTail32 32#64 0#64 0#64
  let sNzTail     := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hNzTail32 32#64 0#64 0#64
  let sBadHowPtr  := callSyscall6 s0 SYS_OPENAT2 3#64 pFile 0x90000#64 24#64 0#64 0#64
  let sHiVaHow    := callSyscall6 s0 SYS_OPENAT2 3#64 pFile (BitVec.ofNat 64 USER_VA_LIMIT) 24#64 0#64 0#64
  let sUnmapNzTl  := callSyscall6 s0 SYS_OPENAT2 3#64 pFile 0x91000#64 32#64 0#64 0#64
  let sCreatDir   := callSyscall6 s0 SYS_OPENAT2 3#64 pNew666 hCreatDir 24#64 0#64 0#64
  let sModeNoCr   := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hBadModeNoC 24#64 0#64 0#64
  let sModeHi     := callSyscall6 s0 SYS_OPENAT2 3#64 pNew666 hBadModeHi 24#64 0#64 0#64
  let sBadFlags   := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hBadFlags 24#64 0#64 0#64
  let sBadResolve := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hBadResolve 24#64 0#64 0#64
  let sCachedCr   := callSyscall6 s0 SYS_OPENAT2 3#64 pNew666 hCachedCr 24#64 0#64 0#64
  let sCachedRd   := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hCachedRd 24#64 0#64 0#64
  let sNoatime    := callSyscall6 s0 SYS_OPENAT2 3#64 pFile hNoatime 24#64 0#64 0#64
  let new666Ino := (sCreat666.fs.tree.lookupName ["sub", "new666.txt"]).getD 0
  let new444Ino := (sCreat444.fs.tree.lookupName ["sub", "new444.txt"]).getD 0
  -- Assertions
  sBenOk.status == .Running && sBenOk.readReg64 .x0 == 5#64 &&
  (sBenOk.fs.fds 5#64).map (·.ino) == some fileIno &&
  sBenInSym.status == .Running && sBenInSym.readReg64 .x0 == 5#64 &&
  (sBenInSym.fs.fds 5#64).map (·.ino) == some fileIno &&
  sBenAbs.status == .Running && sBenAbs.readReg64 .x0 == -EXDEV &&
  sBenEsc.status == .Running && sBenEsc.readReg64 .x0 == -EXDEV &&
  sBenAbsSym.status == .Running && sBenAbsSym.readReg64 .x0 == -EXDEV &&
  sBenEscSym.status == .Running && sBenEscSym.readReg64 .x0 == -EXDEV &&
  sNoSymOk.status == .Running && sNoSymOk.readReg64 .x0 == 5#64 &&
  sNoSymLeaf.status == .Running && sNoSymLeaf.readReg64 .x0 == -ELOOP &&
  sNoSymInter.status == .Running && sNoSymInter.readReg64 .x0 == -ELOOP &&
  sInRootAbs.status == .Running && sInRootAbs.readReg64 .x0 == 5#64 &&
  (sInRootAbs.fs.fds 5#64).map (·.ino) == some fileIno &&
  sInRootClmp.status == .Running && sInRootClmp.readReg64 .x0 == 5#64 &&
  (sInRootClmp.fs.fds 5#64).map (·.ino) == some fileIno &&
  sInRootSym.status == .Running && sInRootSym.readReg64 .x0 == 5#64 &&
  (sInRootSym.fs.fds 5#64).map (·.ino) == some fileIno &&
  sBenAndRoot.status == .Running && sBenAndRoot.readReg64 .x0 == -EINVAL &&
  sPathSym.status == .Running && sPathSym.readReg64 .x0 == 5#64 &&
  (sPathSym.fs.fds 5#64) == some
    { ino := inLinkIno, accMode := .rdonly, append := false, cloexec := true,
      nonblock := false, offset := 0, kind := .oPath } &&
  sNoFolSym.status == .Running && sNoFolSym.readReg64 .x0 == -ELOOP &&
  sPathDirSym.status == .Running && sPathDirSym.readReg64 .x0 == -ENOTDIR &&
  sPathBadFlg.status == .Running && sPathBadFlg.readReg64 .x0 == -EINVAL &&
  sUnlinkEph.status == .Running && sUnlinkEph.readReg64 .x0 == 0#64 &&
  sUnlinkEph.fs.tree.pathOf ephIno == none &&
  sReopenDot.status == .Running && sReopenDot.readReg64 .x0 == 5#64 &&
  (sReopenDot.fs.fds 5#64).map (·.ino) == some ephIno &&
  (sReopenDot.fs.fds 5#64).map (·.kind) == some .localDir &&
  sUnlChild.status == .Running && sUnlChild.readReg64 .x0 == -ENOENT &&
  sCreat666.status == .Running && sCreat666.readReg64 .x0 == 5#64 &&
  (sCreat666.fs.tree.inodes new666Ino).map (·.mode) == some 0o640#16 &&
  sCreat666.trace == [.fileChanged "sub/new666.txt"] &&
  sCreat444.status == .Running && sCreat444.readReg64 .x0 == 5#64 &&
  (sCreat444.fs.tree.inodes new444Ino).map (·.mode) == some 0o440#16 &&
  sExclFile.status == .Running && sExclFile.readReg64 .x0 == -EEXIST &&
  sExclSym.status == .Running && sExclSym.readReg64 .x0 == -EEXIST &&
  sCreatSlash.status == .Running && sCreatSlash.readReg64 .x0 == -EISDIR &&
  sSmallSize.status == .Running && sSmallSize.readReg64 .x0 == -EINVAL &&
  sBigSize.status == .Running && sBigSize.readReg64 .x0 == -E2BIG &&
  sZeroTail.status == .Running && sZeroTail.readReg64 .x0 == 5#64 &&
  sNzTail.status == .Running && sNzTail.readReg64 .x0 == -E2BIG &&
  sBadHowPtr.status == .Running && sBadHowPtr.readReg64 .x0 == -EFAULT &&
  sHiVaHow.status == .Running && sHiVaHow.readReg64 .x0 == -EFAULT &&
  sUnmapNzTl.status == .Running && sUnmapNzTl.readReg64 .x0 == -E2BIG &&
  sCreatDir.status == .Running && sCreatDir.readReg64 .x0 == -EINVAL &&
  sModeNoCr.status == .Running && sModeNoCr.readReg64 .x0 == -EINVAL &&
  sModeHi.status == .Running && sModeHi.readReg64 .x0 == -EINVAL &&
  sBadFlags.status == .Running && sBadFlags.readReg64 .x0 == -EINVAL &&
  sBadResolve.status == .Running && sBadResolve.readReg64 .x0 == -EINVAL &&
  sCachedCr.status == .Running && sCachedCr.readReg64 .x0 == -EAGAIN &&
  isExceptionStatus sCachedRd.status &&
  isExceptionStatus sNoatime.status

theorem openat2_ok : checkOpenat2 = true := by
  decide +kernel

/-! ## `pwrite64`, `ftruncate`, `fallocate`, & `fsync` -/

/-- Conformance checks for `execPwrite64` and `execFsync`: `O_APPEND` EOF redirection, `pos < 0`
    checked before `-EBADF`, `FS_SAFE_MAX_FILESIZE` trap, `rlimFsize` clamping and `SIGXFSZ`
    (`SIG_DFL` / `SIG_IGN` / blocked), `.opaqueFile` size updates, `.oPath` `-EBADF`, `.socket` /
    `.stdio` `-ESPIPE`, `.memfd` writes, and `fsync` across regular/dir/memfd/stdio/socket/oPath. -/
def checkPwriteAndFsync : Bool :=
  let bufAddr : BitVec 64 := 0x30000#64
  -- Use `patternedRwMem` to supply a 64-byte writable buffer (`0x30000..0x3003f`).
  let mem0 := patternedRwMem 0x30000 0x3003f
  let fsBase := withStdio
    (({} : FsState)
      |>.setFile "data.bin" (some (.file [0x01#8, 0x02#8]))
      |>.setFile "op.bin" (some (.opaqueFile 10))
      |>.setEntry ["sub"] (some .dir))
  let dataIno := (fsBase.tree.lookupName ["data.bin"]).getD 0
  let opIno   := (fsBase.tree.lookupName ["op.bin"]).getD 0
  let subIno  := (fsBase.tree.lookupName ["sub"]).getD 0
  let (t1, memIno) := fsBase.tree.allocInode { mode := 0o600#16, content := .file [0x11#8] }
  let fs0 := (fsBase.setTree t1)
    |>.setFd 3#64 (some { ino := dataIno, accMode := .rdwr, offset := 1, kind := .localFile })
    |>.setFd 4#64 (some { ino := dataIno, accMode := .wronly, append := true, offset := 0, kind := .localFile })
    |>.setFd 5#64 (some { ino := opIno, accMode := .rdwr, offset := 0, kind := .localFile })
    |>.setFd 6#64 (some { ino := dataIno, accMode := .rdonly, offset := 0, kind := .oPath })
    |>.setFd 7#64 (some { ino := subIno, accMode := .rdonly, offset := 0, kind := .localDir })
    |>.setFd 8#64 (some { ino := memIno, accMode := .rdwr, offset := 0, kind := .memfd })
    |>.setFd 9#64 (some { accMode := .rdwr, kind := .socket (.unix .stream) })
    |>.setFd 10#64 (some { ino := dataIno, accMode := .rdonly, offset := 0, kind := .localFile })
    |>.setFd 11#64 (some { accMode := .rdwr, kind := .custom 0 })
  let s0 : State := { pc := 0x1000#64, mem := mem0, os := { fs := fs0 } }
  let sLimDfl : State := { s0 with os := { s0.os with rlimits := { rlimFsize := some 5 } } }
  let sLimIgn : State :=
    { sLimDfl with os := sLimDfl.os.setSigAction 25#32 { handler := 1#64 } }
  let sLimBlk : State :=
    { sLimIgn with os := sLimIgn.os.setSigMask (1#64 <<< 24) }
  let sStdReg : State :=
    { s0 with os := s0.os.setFs (s0.fs.setStdoutKind .regFile) }
  let sStdTty : State :=
    { s0 with os := s0.os.setFs (s0.fs.setStdoutKind .tty) }
  let b0 := mem0.read8 bufAddr
  let b1 := mem0.read8 (bufAddr + 1#64)
  -- `pwrite64`
  let sPwGap     := callSyscall6 s0      SYS_PWRITE64 3#64 bufAddr 2#64 4#64 0#64 0#64
  let sPwAppend  := callSyscall6 s0      SYS_PWRITE64 4#64 bufAddr 2#64 0#64 0#64 0#64
  let sPwNegBad  := callSyscall6 s0      SYS_PWRITE64 99#64 bufAddr 2#64 (-1#64) 0#64 0#64
  let sPwSafeTrp := callSyscall6 s0      SYS_PWRITE64 3#64 bufAddr 2#64 (BitVec.ofNat 64 (FS_SAFE_MAX_FILESIZE - 1)) 0#64 0#64
  let sPwMaxLfs  := callSyscall6 s0      SYS_PWRITE64 3#64 bufAddr 1#64 0x7fffffffffffffff#64 0#64 0#64
  let sPwClamp   := callSyscall6 sLimDfl SYS_PWRITE64 3#64 bufAddr 4#64 3#64 0#64 0#64
  let sPwSigDfl  := callSyscall6 sLimDfl SYS_PWRITE64 3#64 bufAddr 2#64 5#64 0#64 0#64
  let sPwSigIgn  := callSyscall6 sLimIgn SYS_PWRITE64 3#64 bufAddr 2#64 5#64 0#64 0#64
  let sPwSigBlk  := callSyscall6 sLimBlk SYS_PWRITE64 3#64 bufAddr 2#64 5#64 0#64 0#64
  let sPwOpGrow  := callSyscall6 s0      SYS_PWRITE64 5#64 bufAddr 4#64 8#64 0#64 0#64
  let sPwOpIn    := callSyscall6 s0      SYS_PWRITE64 5#64 bufAddr 2#64 1#64 0#64 0#64
  let sWrOpIn    := callSyscall6 s0      SYS_WRITE    5#64 bufAddr 2#64 0#64 0#64 0#64
  let sWrOpSeek  := callSyscall6 s0      SYS_LSEEK    5#64 8#64    0#64 0#64 0#64 0#64
  let sWrOpGrow  := callSyscall6 sWrOpSeek SYS_WRITE  5#64 bufAddr 4#64 0#64 0#64 0#64
  let sPwOpath   := callSyscall6 s0      SYS_PWRITE64 6#64 bufAddr 2#64 0#64 0#64 0#64
  let sPwSock    := callSyscall6 s0      SYS_PWRITE64 9#64 bufAddr 2#64 0#64 0#64 0#64
  let sPwPipe    := callSyscall6 s0      SYS_PWRITE64 1#64 bufAddr 2#64 0#64 0#64 0#64
  let sPwRdonly  := callSyscall6 s0      SYS_PWRITE64 10#64 bufAddr 2#64 0#64 0#64 0#64
  let sPwDir     := callSyscall6 s0      SYS_PWRITE64 7#64 bufAddr 2#64 0#64 0#64 0#64
  let sPwMemfd   := callSyscall6 s0      SYS_PWRITE64 8#64 bufAddr 2#64 1#64 0#64 0#64
  -- `fsync`
  let sSyncReg   := callSyscall6 s0      SYS_FSYNC 3#64 0#64 0#64 0#64 0#64 0#64
  let sSyncRo    := callSyscall6 s0      SYS_FSYNC 10#64 0#64 0#64 0#64 0#64 0#64
  let sSyncDir   := callSyscall6 s0      SYS_FSYNC 7#64 0#64 0#64 0#64 0#64 0#64
  let sSyncMemfd := callSyscall6 s0      SYS_FSYNC 8#64 0#64 0#64 0#64 0#64 0#64
  let sSyncSock  := callSyscall6 s0      SYS_FSYNC 9#64 0#64 0#64 0#64 0#64 0#64
  let sSyncOpath := callSyscall6 s0      SYS_FSYNC 6#64 0#64 0#64 0#64 0#64 0#64
  let sSyncPipe  := callSyscall6 s0      SYS_FSYNC 1#64 0#64 0#64 0#64 0#64 0#64
  let sSyncTty   := callSyscall6 sStdTty SYS_FSYNC 1#64 0#64 0#64 0#64 0#64 0#64
  let sSyncSReg  := callSyscall6 sStdReg SYS_FSYNC 1#64 0#64 0#64 0#64 0#64 0#64
  let sSyncNeg   := callSyscall6 s0      SYS_FSYNC (-1#64) 0#64 0#64 0#64 0#64 0#64
  let sSyncClos  := callSyscall6 s0      SYS_FSYNC 50#64 0#64 0#64 0#64 0#64 0#64
  let sSyncCust  := callSyscall6 s0      SYS_FSYNC 11#64 0#64 0#64 0#64 0#64 0#64
  -- Assertions
  sPwGap.status == .Running && sPwGap.readReg64 .x0 == 2#64 &&
  sPwGap.fs.fileBytes "data.bin" == [0x01#8, 0x02#8, 0x00#8, 0x00#8, b0, b1] &&
  (sPwGap.fs.fds 3#64).map (·.offset) == some 1 &&
  sPwGap.trace == [.writeByte (.fd 3#64) b0, .writeByte (.fd 3#64) b1] &&
  sPwAppend.status == .Running && sPwAppend.readReg64 .x0 == 2#64 &&
  sPwAppend.fs.fileBytes "data.bin" == [0x01#8, 0x02#8, b0, b1] &&
  (sPwAppend.fs.fds 4#64).map (·.offset) == some 0 &&
  sPwNegBad.status == .Running && sPwNegBad.readReg64 .x0 == -EINVAL &&
  isExceptionStatus sPwSafeTrp.status &&
  sPwMaxLfs.status == .Running && sPwMaxLfs.readReg64 .x0 == -EINVAL &&
  sPwClamp.status == .Running && sPwClamp.readReg64 .x0 == 2#64 &&
  sPwClamp.fs.fileBytes "data.bin" == [0x01#8, 0x02#8, 0x00#8, b0, b1] &&
  sPwSigDfl.status == .Signaled 25#7 &&
  sPwSigIgn.status == .Running && sPwSigIgn.readReg64 .x0 == -EFBIG &&
  isExceptionStatus sPwSigBlk.status &&
  sPwOpGrow.status == .Running && sPwOpGrow.readReg64 .x0 == 4#64 &&
  (sPwOpGrow.fs.tree.inodes opIno).map (·.content) == some (.opaqueFile 12) &&
  (sPwOpGrow.fs.fds 5#64).map (·.offset) == some 0 &&
  sPwOpIn.status == .Running && sPwOpIn.readReg64 .x0 == 2#64 &&
  (sPwOpIn.fs.tree.inodes opIno).map (·.content) == some (.opaqueFile 10) &&
  sWrOpIn.status == .Running && sWrOpIn.readReg64 .x0 == 2#64 &&
  (sWrOpIn.fs.tree.inodes opIno).map (·.content) == some (.opaqueFile 10) &&
  (sWrOpIn.fs.fds 5#64).map (·.offset) == some 2 &&
  sWrOpGrow.status == .Running && sWrOpGrow.readReg64 .x0 == 4#64 &&
  (sWrOpGrow.fs.tree.inodes opIno).map (·.content) == some (.opaqueFile 12) &&
  (sWrOpGrow.fs.fds 5#64).map (·.offset) == some 12 &&
  sPwOpath.status == .Running && sPwOpath.readReg64 .x0 == -EBADF &&
  sPwSock.status == .Running && sPwSock.readReg64 .x0 == -ESPIPE &&
  sPwPipe.status == .Running && sPwPipe.readReg64 .x0 == -ESPIPE &&
  sPwRdonly.status == .Running && sPwRdonly.readReg64 .x0 == -EBADF &&
  sPwDir.status == .Running && sPwDir.readReg64 .x0 == -EBADF &&
  sPwMemfd.status == .Running && sPwMemfd.readReg64 .x0 == 2#64 &&
  (sPwMemfd.fs.tree.inodes memIno).map (·.content) == some (.file [0x11#8, b0, b1]) &&
  sSyncReg.status == .Running && sSyncReg.readReg64 .x0 == 0#64 &&
  sSyncRo.status == .Running && sSyncRo.readReg64 .x0 == 0#64 &&
  sSyncDir.status == .Running && sSyncDir.readReg64 .x0 == 0#64 &&
  sSyncMemfd.status == .Running && sSyncMemfd.readReg64 .x0 == 0#64 &&
  sSyncSock.status == .Running && sSyncSock.readReg64 .x0 == -EINVAL &&
  sSyncOpath.status == .Running && sSyncOpath.readReg64 .x0 == -EBADF &&
  sSyncPipe.status == .Running && sSyncPipe.readReg64 .x0 == -EINVAL &&
  sSyncTty.status == .Running && sSyncTty.readReg64 .x0 == -EINVAL &&
  sSyncSReg.status == .Running && sSyncSReg.readReg64 .x0 == 0#64 &&
  sSyncNeg.status == .Running && sSyncNeg.readReg64 .x0 == -EBADF &&
  sSyncClos.status == .Running && sSyncClos.readReg64 .x0 == -EBADF &&
  isExceptionStatus sSyncCust.status

theorem pwrite_and_fsync_ok : checkPwriteAndFsync = true := by
  decide +kernel

/-- Conformance checks for `execFtruncate` and `execFallocate`: negative `length` before `-EBADF`
    on `ftruncate`, `fd` before `offset`/`len` on `fallocate`, shrink/extend on `.file`/
    `.opaqueFile`/`.memfd`, `FS_SAFE_MAX_FILESIZE`, `MAX_LFS_FILESIZE` (`-EFBIG`), `rlimFsize`/
    `SIGXFSZ`, `FALLOC_FL_*` invalid vs valid non-zero modes, and `.oPath`/`.socket`/`.localDir`/
    `.stdio` error codes. -/
def checkFtruncateAndFallocate : Bool :=
  let fsBase := withStdio
    (({} : FsState)
      |>.setFile "f.bin" (some (.file [0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8]))
      |>.setFile "op.bin" (some (.opaqueFile 10))
      |>.setEntry ["sub"] (some .dir))
  let fIno   := (fsBase.tree.lookupName ["f.bin"]).getD 0
  let opIno  := (fsBase.tree.lookupName ["op.bin"]).getD 0
  let subIno := (fsBase.tree.lookupName ["sub"]).getD 0
  let (t1, memIno) := fsBase.tree.allocInode { mode := 0o600#16, content := .file [0xaa#8, 0xbb#8] }
  let fs0 := (fsBase.setTree t1)
    |>.setFd 3#64 (some { ino := fIno, accMode := .rdwr, offset := 3, kind := .localFile })
    |>.setFd 4#64 (some { ino := fIno, accMode := .rdonly, offset := 0, kind := .localFile })
    |>.setFd 5#64 (some { ino := opIno, accMode := .rdwr, offset := 0, kind := .localFile })
    |>.setFd 6#64 (some { ino := fIno, accMode := .rdonly, offset := 0, kind := .oPath })
    |>.setFd 7#64 (some { ino := subIno, accMode := .rdwr, offset := 0, kind := .localDir })
    |>.setFd 8#64 (some { ino := memIno, accMode := .rdwr, offset := 0, kind := .memfd })
    |>.setFd 9#64 (some { accMode := .rdwr, kind := .socket (.unix .stream) })
  let s0 : State := { pc := 0x1000#64, os := { fs := fs0 } }
  let sLimDfl : State := { s0 with os := { s0.os with rlimits := { rlimFsize := some 8 } } }
  let sLimIgn : State := { sLimDfl with os := sLimDfl.os.setSigAction 25#32 { handler := 1#64 } }
  let sLimSmall : State := { s0 with os := { s0.os with rlimits := { rlimFsize := some 3 } } }
  let sStdTty : State := { s0 with os := s0.os.setFs (s0.fs.setStdoutKind .tty) }
  -- `ftruncate`
  let sTrShrink  := callSyscall6 s0        SYS_FTRUNCATE 3#64 2#64 0#64 0#64 0#64 0#64
  let sTrExtend  := callSyscall6 sTrShrink SYS_FTRUNCATE 3#64 4#64 0#64 0#64 0#64 0#64
  let sTrOpShr   := callSyscall6 s0        SYS_FTRUNCATE 5#64 4#64 0#64 0#64 0#64 0#64
  let sTrOpGrow  := callSyscall6 s0        SYS_FTRUNCATE 5#64 15#64 0#64 0#64 0#64 0#64
  let sTrMemfd   := callSyscall6 s0        SYS_FTRUNCATE 8#64 4#64 0#64 0#64 0#64 0#64
  let sTrNegBad  := callSyscall6 s0        SYS_FTRUNCATE 99#64 (-1#64) 0#64 0#64 0#64 0#64
  let sTrOpath   := callSyscall6 s0        SYS_FTRUNCATE 6#64 0#64 0#64 0#64 0#64 0#64
  let sTrRdonly  := callSyscall6 s0        SYS_FTRUNCATE 4#64 0#64 0#64 0#64 0#64 0#64
  let sTrDir     := callSyscall6 s0        SYS_FTRUNCATE 7#64 0#64 0#64 0#64 0#64 0#64
  let sTrSock    := callSyscall6 s0        SYS_FTRUNCATE 9#64 0#64 0#64 0#64 0#64 0#64
  let sTrPipe    := callSyscall6 s0        SYS_FTRUNCATE 1#64 0#64 0#64 0#64 0#64 0#64
  let sTrSigDfl  := callSyscall6 sLimDfl   SYS_FTRUNCATE 3#64 9#64 0#64 0#64 0#64 0#64
  let sTrSigIgn  := callSyscall6 sLimIgn   SYS_FTRUNCATE 3#64 9#64 0#64 0#64 0#64 0#64
  let sTrShrLim  := callSyscall6 sLimSmall SYS_FTRUNCATE 3#64 4#64 0#64 0#64 0#64 0#64
  let sTrSafeTrp := callSyscall6 s0        SYS_FTRUNCATE 3#64 (BitVec.ofNat 64 (FS_SAFE_MAX_FILESIZE + 1)) 0#64 0#64 0#64 0#64
  -- `fallocate`
  let sFaExtend  := callSyscall6 s0      SYS_FALLOCATE 3#64 0#64 4#64 3#64 0#64 0#64
  let sFaNoop    := callSyscall6 s0      SYS_FALLOCATE 3#64 0#64 1#64 3#64 0#64 0#64
  let sFaOpGrow  := callSyscall6 s0      SYS_FALLOCATE 5#64 0#64 8#64 6#64 0#64 0#64
  let sFaMemfd   := callSyscall6 s0      SYS_FALLOCATE 8#64 0#64 2#64 2#64 0#64 0#64
  let sFaBadFd0  := callSyscall6 s0      SYS_FALLOCATE 99#64 0#64 (-1#64) 0#64 0#64 0#64
  let sFaOpath   := callSyscall6 s0      SYS_FALLOCATE 6#64 0#64 0#64 4#64 0#64 0#64
  let sFaNegOff  := callSyscall6 s0      SYS_FALLOCATE 3#64 0#64 (-1#64) 4#64 0#64 0#64
  let sFaZeroLen := callSyscall6 s0      SYS_FALLOCATE 3#64 0#64 0#64 0#64 0#64 0#64
  let sFaBadMode := callSyscall6 s0      SYS_FALLOCATE 3#64 0x02#64 0#64 4#64 0#64 0#64
  let sFaKeepSz  := callSyscall6 s0      SYS_FALLOCATE 3#64 0x01#64 0#64 4#64 0#64 0#64
  let sFaRdonly  := callSyscall6 s0      SYS_FALLOCATE 4#64 0#64 0#64 4#64 0#64 0#64
  let sFaDir     := callSyscall6 s0      SYS_FALLOCATE 7#64 0#64 0#64 4#64 0#64 0#64
  let sFaPipe    := callSyscall6 s0      SYS_FALLOCATE 1#64 0#64 0#64 4#64 0#64 0#64
  let sFaTty     := callSyscall6 sStdTty SYS_FALLOCATE 1#64 0#64 0#64 4#64 0#64 0#64
  let sFaSock    := callSyscall6 s0      SYS_FALLOCATE 9#64 0#64 0#64 4#64 0#64 0#64
  let sFaEfbig   := callSyscall6 s0      SYS_FALLOCATE 3#64 0#64 0x7fffffffffffffff#64 1#64 0#64 0#64
  let sFaSafeTrp := callSyscall6 s0      SYS_FALLOCATE 3#64 0#64 (BitVec.ofNat 64 FS_SAFE_MAX_FILESIZE) 1#64 0#64 0#64
  let sFaSigDfl  := callSyscall6 sLimDfl SYS_FALLOCATE 3#64 0#64 5#64 4#64 0#64 0#64
  let sFaSigIgn  := callSyscall6 sLimIgn SYS_FALLOCATE 3#64 0#64 5#64 4#64 0#64 0#64
  -- Assertions (`ftruncate`)
  sTrShrink.status == .Running && sTrShrink.readReg64 .x0 == 0#64 &&
  sTrShrink.fs.fileBytes "f.bin" == [0x01#8, 0x02#8] &&
  (sTrShrink.fs.fds 3#64).map (·.offset) == some 3 &&
  sTrShrink.trace == [.fileChanged "f.bin"] &&
  sTrExtend.status == .Running && sTrExtend.readReg64 .x0 == 0#64 &&
  sTrExtend.fs.fileBytes "f.bin" == [0x01#8, 0x02#8, 0x00#8, 0x00#8] &&
  sTrOpShr.status == .Running && sTrOpShr.readReg64 .x0 == 0#64 &&
  (sTrOpShr.fs.tree.inodes opIno).map (·.content) == some (.opaqueFile 4) &&
  sTrOpGrow.status == .Running && sTrOpGrow.readReg64 .x0 == 0#64 &&
  (sTrOpGrow.fs.tree.inodes opIno).map (·.content) == some (.opaqueFile 15) &&
  sTrMemfd.status == .Running && sTrMemfd.readReg64 .x0 == 0#64 &&
  (sTrMemfd.fs.tree.inodes memIno).map (·.content) == some (.file [0xaa#8, 0xbb#8, 0x00#8, 0x00#8]) &&
  sTrMemfd.trace == [] &&
  sTrNegBad.status == .Running && sTrNegBad.readReg64 .x0 == -EINVAL &&
  sTrOpath.status == .Running && sTrOpath.readReg64 .x0 == -EBADF &&
  sTrRdonly.status == .Running && sTrRdonly.readReg64 .x0 == -EINVAL &&
  sTrDir.status == .Running && sTrDir.readReg64 .x0 == -EINVAL &&
  sTrSock.status == .Running && sTrSock.readReg64 .x0 == -EINVAL &&
  sTrPipe.status == .Running && sTrPipe.readReg64 .x0 == -EINVAL &&
  sTrSigDfl.status == .Signaled 25#7 &&
  sTrSigIgn.status == .Running && sTrSigIgn.readReg64 .x0 == -EFBIG &&
  sTrShrLim.status == .Running && sTrShrLim.readReg64 .x0 == 0#64 &&
  sTrShrLim.fs.fileBytes "f.bin" == [0x01#8, 0x02#8, 0x03#8, 0x04#8] &&
  isExceptionStatus sTrSafeTrp.status &&
  -- Assertions (`fallocate`)
  sFaExtend.status == .Running && sFaExtend.readReg64 .x0 == 0#64 &&
  sFaExtend.fs.fileBytes "f.bin" == [0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8, 0x00#8, 0x00#8] &&
  sFaExtend.trace == [.fileChanged "f.bin"] &&
  sFaNoop.status == .Running && sFaNoop.readReg64 .x0 == 0#64 &&
  sFaNoop.fs.fileBytes "f.bin" == [0x01#8, 0x02#8, 0x03#8, 0x04#8, 0x05#8] &&
  sFaNoop.trace == [] &&
  sFaOpGrow.status == .Running && sFaOpGrow.readReg64 .x0 == 0#64 &&
  (sFaOpGrow.fs.tree.inodes opIno).map (·.content) == some (.opaqueFile 14) &&
  sFaMemfd.status == .Running && sFaMemfd.readReg64 .x0 == 0#64 &&
  (sFaMemfd.fs.tree.inodes memIno).map (·.content) == some (.file [0xaa#8, 0xbb#8, 0x00#8, 0x00#8]) &&
  sFaBadFd0.status == .Running && sFaBadFd0.readReg64 .x0 == -EBADF &&
  sFaOpath.status == .Running && sFaOpath.readReg64 .x0 == -EBADF &&
  sFaNegOff.status == .Running && sFaNegOff.readReg64 .x0 == -EINVAL &&
  sFaZeroLen.status == .Running && sFaZeroLen.readReg64 .x0 == -EINVAL &&
  sFaBadMode.status == .Running && sFaBadMode.readReg64 .x0 == -EOPNOTSUPP &&
  isExceptionStatus sFaKeepSz.status &&
  sFaRdonly.status == .Running && sFaRdonly.readReg64 .x0 == -EBADF &&
  sFaDir.status == .Running && sFaDir.readReg64 .x0 == -EISDIR &&
  sFaPipe.status == .Running && sFaPipe.readReg64 .x0 == -ESPIPE &&
  sFaTty.status == .Running && sFaTty.readReg64 .x0 == -ENODEV &&
  sFaSock.status == .Running && sFaSock.readReg64 .x0 == -ENODEV &&
  sFaEfbig.status == .Running && sFaEfbig.readReg64 .x0 == -EFBIG &&
  isExceptionStatus sFaSafeTrp.status &&
  sFaSigDfl.status == .Signaled 25#7 &&
  sFaSigIgn.status == .Running && sFaSigIgn.readReg64 .x0 == -EFBIG

theorem ftruncate_and_fallocate_ok : checkFtruncateAndFallocate = true := by
  decide +kernel

/-! ## `statx` (`SYS_STATX = 291`) & `getdents64` (`SYS_GETDENTS64 = 61`) -/

/-- Overlay a mapped `Perm.rw` byte range `[lo, hi]` (inclusive) initialized to `fill` onto `base`
    using primitive `Nat.ble` and `cond` for O(1)-per-byte kernel reduction. -/
private def withRwRange (base : Memory) (lo hi : Nat) (fill : BitVec 8) : Memory :=
  ⟨fun a =>
    let n := a.toNat
    cond (Nat.ble lo n && Nat.ble n hi) (some (some (Perm.rw, {}), fill)) (base.cells a)⟩

private def fsResolveEq {α : Type} [BEq α] : FsResolve α → α → Bool
  | .ok x, y => x == y
  | _, _     => false

private theorem fsResolve_ok_of_eq {α : Type} [BEq α] [LawfulBEq α] {r : FsResolve α} {y : α}
    (h : fsResolveEq r y = true) : r = .ok y := by
  cases r with
  | ok x => simp [fsResolveEq] at h; rw [h]
  | errno _ => cases h
  | trap _ => cases h

/-- Conformance checks for `execStatx`: 256-byte field offsets against independent
    `expectedStatxBytes`, linked vs unlinked `stx_nlink`, `AT_EMPTY_PATH` with empty and `NULL`
    path, `AT_SYMLINK_NOFOLLOW` vs symlink-following, `.oPath` and `.memfd`, partial-fault trap,
    and flag/mask `-EINVAL`. -/
def checkStatx : Bool :=
  let pFile   : BitVec 64 := 0x40000#64
  let pSub    : BitVec 64 := 0x40020#64
  let pLink   : BitVec 64 := 0x40040#64
  let pEmpty  : BitVec 64 := 0x40060#64
  let stxBuf  : BitVec 64 := 0x41000#64
  let partBuf : BitVec 64 := 0x43000#64 -- only 128 bytes mapped for partial-fault `statx` trap
  let memStrs := memOfRegions
    [{ start := pFile,  perm := .rw, bytes := cstrBytes "sub/a.txt" },
     { start := pSub,   perm := .rw, bytes := cstrBytes "sub" },
     { start := pLink,  perm := .rw, bytes := cstrBytes "sub/l.lnk" },
     { start := pEmpty, perm := .rw, bytes := [0#8] }]
  let mem0 :=
    withRwRange (withRwRange memStrs 0x41000 0x41100 0xcc#8) 0x43000 0x4307f 0xee#8
  let fsBase := withStdio
    (({} : FsState)
      |>.setEntry ["sub"] (some .dir)
      |>.setEntry ["sub", "l.lnk"] (some (.symlink [0x61#8, 0x2e#8, 0x74#8, 0x78#8, 0x74#8]))
      |>.setEntry ["sub", "a.txt"] (some (.file [0x01#8, 0x02#8, 0x03#8])))
  let subIno  := (fsBase.tree.lookupName ["sub"]).getD 0
  let aIno    := (fsBase.tree.lookupName ["sub", "a.txt"]).getD 0
  let lIno    := (fsBase.tree.lookupName ["sub", "l.lnk"]).getD 0
  let (t1, memIno) := fsBase.tree.allocInode { mode := 0o600#16, content := .file [0x55#8, 0x66#8] }
  let fs0 := (fsBase.setTree t1)
    |>.setFd 3#64 (some { ino := aIno, accMode := .rdonly, kind := .localFile })
    |>.setFd 4#64 (some { ino := subIno, accMode := .rdonly, kind := .localDir })
    |>.setFd 5#64 (some { ino := lIno, accMode := .rdonly, kind := .oPath })
    |>.setFd 6#64 (some { ino := memIno, accMode := .rdwr, kind := .memfd })
  let s0 : State := { pc := 0x1000#64, mem := mem0, os := { fs := fs0 } }
  let atEmpty  : BitVec 64 := AT_EMPTY_PATH_W32.zeroExtend 64
  let atNoFol  : BitVec 64 := AT_SYMLINK_NOFOLLOW_W32.zeroExtend 64
  let stxMask  : BitVec 64 := STATX_BASIC_STATS.zeroExtend 64
  let sStxFile   := callSyscall6 s0 SYS_STATX atFdcwd64 pFile 0#64 stxMask stxBuf 0#64
  let sStxDir    := callSyscall6 s0 SYS_STATX atFdcwd64 pSub  0#64 stxMask stxBuf 0#64
  let sStxSymNf  := callSyscall6 s0 SYS_STATX atFdcwd64 pLink atNoFol stxMask stxBuf 0#64
  let sStxSymFl  := callSyscall6 s0 SYS_STATX atFdcwd64 pLink 0#64 stxMask stxBuf 0#64
  let sStxEmpFd   := callSyscall6 s0 SYS_STATX 3#64 pEmpty atEmpty stxMask stxBuf 0#64
  let sStxNullFd  := callSyscall6 s0 SYS_STATX 3#64 0#64   atEmpty stxMask stxBuf 0#64
  let sStxNullCwd := callSyscall6 s0 SYS_STATX atFdcwd64 0#64 atEmpty stxMask stxBuf 0#64
  let sStxNullNeg := callSyscall6 s0 SYS_STATX (BitVec.ofInt 64 (-1)) 0#64 atEmpty stxMask stxBuf 0#64
  let sUnlinkA   := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pFile 0#64 0#64 0#64 0#64
  let sStxUnlA   := callSyscall6 sUnlinkA SYS_STATX 3#64 pEmpty atEmpty stxMask stxBuf 0#64
  let sStxOpath  := callSyscall6 s0 SYS_STATX 5#64 pEmpty atEmpty stxMask stxBuf 0#64
  let sStxMemfd  := callSyscall6 s0 SYS_STATX 6#64 pEmpty atEmpty stxMask stxBuf 0#64
  let sStxStdio  := callSyscall6 s0 SYS_STATX 0#64 pEmpty atEmpty stxMask stxBuf 0#64
  let sStxBadMsk := callSyscall6 s0 SYS_STATX atFdcwd64 pFile 0#64 0x80000000#64 stxBuf 0#64
  let sStxBadSyn := callSyscall6 s0 SYS_STATX atFdcwd64 pFile 0x6000#64 stxMask stxBuf 0#64
  let sStxBadFlg := callSyscall6 s0 SYS_STATX atFdcwd64 pFile 1#64 stxMask stxBuf 0#64
  let sStxNullEf := callSyscall6 s0 SYS_STATX atFdcwd64 0#64 0#64 stxMask stxBuf 0#64
  let sStxPart   := callSyscall6 s0 SYS_STATX atFdcwd64 pFile 0#64 stxMask partBuf 0#64
  let expStxFile   := expectedStatxBytes (BitVec.ofNat 64 aIno) 0o100644#16 1#32 3#64 1#64
  let expStxFile0  := expectedStatxBytes (BitVec.ofNat 64 aIno) 0o100644#16 0#32 3#64 1#64
  let expStxDir    := expectedStatxBytes (BitVec.ofNat 64 subIno) 0o040755#16 2#32 0#64 0#64
  let expStxSym    := expectedStatxBytes (BitVec.ofNat 64 lIno) 0o120777#16 1#32 5#64 0#64
  let expStxRoot   := expectedStatxBytes (BitVec.ofNat 64 rootInodeId) 0o040755#16 2#32 0#64 0#64
  let expStxMemfd  := expectedStatxBytes (BitVec.ofNat 64 memIno) 0o100600#16 0#32 2#64 1#64
  expStxFile.length == 256 &&
  sStxFile.status == .Running && sStxFile.readReg64 .x0 == 0#64 &&
  sStxFile.mem.readBytes stxBuf 256 == expStxFile &&
  sStxFile.mem.read8 (stxBuf + 256#64) == 0xcc#8 &&
  sStxFile.mem.read32 stxBuf == STATX_BASIC_STATS &&
  sStxFile.mem.read32 (stxBuf + 0x04#64) == 4096#32 &&
  sStxFile.mem.read32 (stxBuf + 0x10#64) == 1#32 &&
  sStxFile.mem.read16 (stxBuf + 0x1c#64) == 0o100644#16 &&
  sStxFile.mem.read64 (stxBuf + 0x20#64) == BitVec.ofNat 64 aIno &&
  sStxFile.mem.read64 (stxBuf + 0x28#64) == 3#64 &&
  sStxFile.mem.read64 (stxBuf + 0x30#64) == 1#64 &&
  sStxDir.status == .Running && sStxDir.readReg64 .x0 == 0#64 &&
  sStxDir.mem.readBytes stxBuf 256 == expStxDir &&
  sStxSymNf.status == .Running && sStxSymNf.readReg64 .x0 == 0#64 &&
  sStxSymNf.mem.readBytes stxBuf 256 == expStxSym &&
  sStxSymFl.status == .Running && sStxSymFl.readReg64 .x0 == 0#64 &&
  sStxSymFl.mem.readBytes stxBuf 256 == expStxFile &&
  sStxEmpFd.status == .Running && sStxEmpFd.mem.readBytes stxBuf 256 == expStxFile &&
  sStxNullFd.status == .Running && sStxNullFd.mem.readBytes stxBuf 256 == expStxFile &&
  sStxNullCwd.status == .Running && sStxNullCwd.readReg64 .x0 == 0#64 &&
  sStxNullCwd.mem.readBytes stxBuf 256 == expStxRoot &&
  sStxNullNeg.status == .Running && sStxNullNeg.readReg64 .x0 == -EBADF &&
  sStxUnlA.status == .Running && sStxUnlA.mem.readBytes stxBuf 256 == expStxFile0 &&
  sStxOpath.status == .Running && sStxOpath.mem.readBytes stxBuf 256 == expStxSym &&
  sStxMemfd.status == .Running && sStxMemfd.mem.readBytes stxBuf 256 == expStxMemfd &&
  isExceptionStatus sStxStdio.status &&
  sStxBadMsk.status == .Running && sStxBadMsk.readReg64 .x0 == -EINVAL &&
  sStxBadSyn.status == .Running && sStxBadSyn.readReg64 .x0 == -EINVAL &&
  sStxBadFlg.status == .Running && sStxBadFlg.readReg64 .x0 == -EINVAL &&
  sStxNullEf.status == .Running && sStxNullEf.readReg64 .x0 == -EFAULT &&
  isExceptionStatus sStxPart.status

theorem statx_ok : checkStatx = true := by
  decide +kernel

/-- Conformance checks for `execGetdents64`: sorted `.`, `..`, and child records against
    independent `expectedDirent64Bytes`, pagination + EOF, `lseek(0)` rewind, concurrent
    mutation `.trap` + rewind recovery, short/negative buffer `-EINVAL`, and `.oPath`/non-dir/
    `-EFAULT` errors. -/
def checkGetdents64 : Bool :=
  let pNewDir : BitVec 64 := 0x40080#64
  let dentBuf : BitVec 64 := 0x42000#64
  let memStrs := memOfRegions
    [{ start := pNewDir, perm := .rw, bytes := cstrBytes "sub/added" }]
  let mem0 := withRwRange memStrs 0x42000 0x420ff 0xdd#8
  -- Insert children in unsorted order (`z.txt`, `l.lnk`, `d`, `a.txt`) to verify deterministic sorting.
  let fsBase := withStdio
    (({} : FsState)
      |>.setEntry ["sub"] (some .dir)
      |>.setEntry ["sub", "z.txt"] (some (.file [0x7a#8]))
      |>.setEntry ["sub", "l.lnk"] (some (.symlink [0x61#8, 0x2e#8, 0x74#8, 0x78#8, 0x74#8]))
      |>.setEntry ["sub", "d"] (some .dir)
      |>.setEntry ["sub", "a.txt"] (some (.file [0x01#8, 0x02#8, 0x03#8])))
  let subIno := (fsBase.tree.lookupName ["sub"]).getD 0
  let aIno   := (fsBase.tree.lookupName ["sub", "a.txt"]).getD 0
  let dIno   := (fsBase.tree.lookupName ["sub", "d"]).getD 0
  let lIno   := (fsBase.tree.lookupName ["sub", "l.lnk"]).getD 0
  let zIno   := (fsBase.tree.lookupName ["sub", "z.txt"]).getD 0
  let fs0 := fsBase
    |>.setFd 3#64 (some { ino := aIno, accMode := .rdonly, kind := .localFile })
    |>.setFd 4#64 (some { ino := subIno, accMode := .rdonly, kind := .localDir })
    |>.setFd 5#64 (some { ino := lIno, accMode := .rdonly, kind := .oPath })
  let s0 : State := { pc := 0x1000#64, mem := mem0, os := { fs := fs0 } }
  let sGdAll   := callSyscall6 s0 SYS_GETDENTS64 4#64 dentBuf 256#64 0#64 0#64 0#64
  let sGdAll2  := callSyscall6 sGdAll SYS_GETDENTS64 4#64 dentBuf 256#64 0#64 0#64 0#64
  let sGdPg1   := callSyscall6 s0 SYS_GETDENTS64 4#64 dentBuf 48#64 0#64 0#64 0#64
  let sGdPg2   := callSyscall6 sGdPg1 SYS_GETDENTS64 4#64 dentBuf 256#64 0#64 0#64 0#64
  let sGdRew   := callSyscall6 sGdPg1 SYS_LSEEK 4#64 0#64 0#64 0#64 0#64 0#64
  let sGdAgain := callSyscall6 sGdRew SYS_GETDENTS64 4#64 dentBuf 256#64 0#64 0#64 0#64
  -- Mutate `"sub"` while `dirSnapshot` is cached (`sGdPg1`), verify `.trap`, then `lseek(0)` recovers.
  let sMutSub   := callSyscall6 sGdPg1 SYS_MKDIRAT atFdcwd64 pNewDir 0o755#64 0#64 0#64 0#64
  let sGdTrap   := callSyscall6 sMutSub SYS_GETDENTS64 4#64 dentBuf 256#64 0#64 0#64 0#64
  let sRewRecov := callSyscall6 sMutSub SYS_LSEEK 4#64 0#64 0#64 0#64 0#64 0#64
  let sGdRecov  := callSyscall6 sRewRecov SYS_GETDENTS64 4#64 dentBuf 256#64 0#64 0#64 0#64
  let sGdShort  := callSyscall6 s0 SYS_GETDENTS64 4#64 dentBuf 23#64 0#64 0#64 0#64
  let sGdNegCnt := callSyscall6 s0 SYS_GETDENTS64 4#64 dentBuf (-1#64) 0#64 0#64 0#64
  let sGdOpath  := callSyscall6 s0 SYS_GETDENTS64 5#64 dentBuf 64#64 0#64 0#64 0#64
  let sGdNotDir := callSyscall6 s0 SYS_GETDENTS64 3#64 dentBuf 64#64 0#64 0#64 0#64
  let sGdEf     := callSyscall6 s0 SYS_GETDENTS64 4#64 0x90000#64 64#64 0#64 0#64 0#64
  let expDot   := expectedDirent64Bytes (BitVec.ofNat 64 subIno) 1#64 DT_DIR [0x2e#8]
  let expDot2  := expectedDirent64Bytes (BitVec.ofNat 64 rootInodeId) 2#64 DT_DIR [0x2e#8, 0x2e#8]
  let expA     := expectedDirent64Bytes (BitVec.ofNat 64 aIno) 3#64 DT_REG [0x61#8, 0x2e#8, 0x74#8, 0x78#8, 0x74#8]
  let expD     := expectedDirent64Bytes (BitVec.ofNat 64 dIno) 4#64 DT_DIR [0x64#8]
  let expL     := expectedDirent64Bytes (BitVec.ofNat 64 lIno) 5#64 DT_LNK [0x6c#8, 0x2e#8, 0x6c#8, 0x6e#8, 0x6b#8]
  let expZ     := expectedDirent64Bytes (BitVec.ofNat 64 zIno) 6#64 DT_REG [0x7a#8, 0x2e#8, 0x74#8, 0x78#8, 0x74#8]
  let expPage1 := expDot ++ expDot2
  let expPage2 := expA ++ expD ++ expL ++ expZ
  let expAll   := expPage1 ++ expPage2
  expPage1.length == 48 &&
  sGdAll.status == .Running && sGdAll.readReg64 .x0 == BitVec.ofNat 64 expAll.length &&
  sGdAll.mem.readBytes dentBuf expAll.length == expAll &&
  sGdAll2.status == .Running && sGdAll2.readReg64 .x0 == 0#64 &&
  sGdPg1.status == .Running && sGdPg1.readReg64 .x0 == 48#64 &&
  sGdPg1.mem.readBytes dentBuf 48 == expPage1 &&
  sGdPg2.status == .Running && sGdPg2.readReg64 .x0 == BitVec.ofNat 64 expPage2.length &&
  sGdPg2.mem.readBytes dentBuf expPage2.length == expPage2 &&
  sGdRew.status == .Running && sGdRew.readReg64 .x0 == 0#64 &&
  (sGdRew.fs.fds 4#64).bind (·.dirSnapshot) == none &&
  sGdAgain.status == .Running && sGdAgain.readReg64 .x0 == BitVec.ofNat 64 expAll.length &&
  sGdAgain.mem.readBytes dentBuf expAll.length == expAll &&
  sMutSub.status == .Running && sMutSub.readReg64 .x0 == 0#64 &&
  (sMutSub.fs.fds 4#64).bind (·.dirSnapshot) == some .invalidated &&
  isExceptionStatus sGdTrap.status &&
  sRewRecov.status == .Running && (sRewRecov.fs.fds 4#64).bind (·.dirSnapshot) == none &&
  sGdRecov.status == .Running && sGdRecov.readReg64 .x0 == BitVec.ofNat 64 (expAll.length + 32) &&
  sGdShort.status == .Running && sGdShort.readReg64 .x0 == -EINVAL &&
  sGdNegCnt.status == .Running && sGdNegCnt.readReg64 .x0 == -EINVAL &&
  sGdOpath.status == .Running && sGdOpath.readReg64 .x0 == -EBADF &&
  sGdNotDir.status == .Running && sGdNotDir.readReg64 .x0 == -ENOTDIR &&
  sGdEf.status == .Running && sGdEf.readReg64 .x0 == EFAULT_RET

theorem getdents64_ok : checkGetdents64 = true := by
  decide +kernel

/-! ## `mkdirat`, `unlinkat`, `symlinkat`, `readlinkat`, & `renameat2` -/

/-- Conformance checks for `execMkdirat`, `execUnlinkat`, `execSymlinkat`, `execReadlinkatRel`,
    and `execRenameat2`: `umask` + sticky-bit mode on `mkdirat`, `AT_REMOVEDIR` / `-ENOTEMPTY` /
    `-EISDIR` / invalid-flag-before-path ordering on `unlinkat`, raw non-UTF-8 byte symlinks and
    empty-target `-ENOENT` on `symlinkat`, `readlinkat` full/truncated/no-NUL/`bufsiz <= 0` reads,
    and `renameat2` (`RENAME_NOREPLACE`, subtree rename + `cwd` update, self-subtree `-EINVAL`,
    open-fd survival & mode following rename, and dir/non-dir mismatch errors). -/
def checkNameiAndReadlinkat : Bool :=
  let pNewDir   : BitVec 64 := 0x50000#64
  let pNewDirSl : BitVec 64 := 0x50020#64
  let pNonEmpty : BitVec 64 := 0x50040#64
  let pEmptyDir : BitVec 64 := 0x50060#64
  let pRegFile  : BitVec 64 := 0x50080#64
  let pDot      : BitVec 64 := 0x500a0#64
  let pRawTgt   : BitVec 64 := 0x500c0#64
  let pEmptyStr : BitVec 64 := 0x500e0#64
  let pLinkName : BitVec 64 := 0x50100#64
  let pBadLnkSl : BitVec 64 := 0x50120#64
  let pDirA     : BitVec 64 := 0x50140#64
  let pDirB     : BitVec 64 := 0x50160#64
  let pDirASub  : BitVec 64 := 0x50180#64
  let pMovedF   : BitVec 64 := 0x501a0#64
  let pExistF   : BitVec 64 := 0x501c0#64
  let rlBuf     : BitVec 64 := 0x51000#64
  let stBuf     : BitVec 64 := 0x51100#64
  let rawTgtBytes : List (BitVec 8) := [0x66#8, 0x6f#8, 0xff#8, 0x80#8]
  let mem0 := memOfRegions
    [{ start := pNewDir,   perm := .rw, bytes := cstrBytes "mkd" },
     { start := pNewDirSl, perm := .rw, bytes := cstrBytes "mkdsl/" },
     { start := pNonEmpty, perm := .rw, bytes := cstrBytes "dirA" },
     { start := pEmptyDir, perm := .rw, bytes := cstrBytes "emptydir" },
     { start := pRegFile,  perm := .rw, bytes := cstrBytes "orig.bin" },
     { start := pDot,      perm := .rw, bytes := cstrBytes "." },
     { start := pRawTgt,   perm := .rw, bytes := rawTgtBytes ++ [0#8] },
     { start := pEmptyStr, perm := .rw, bytes := [0#8] },
     { start := pLinkName, perm := .rw, bytes := cstrBytes "raw.lnk" },
     { start := pBadLnkSl, perm := .rw, bytes := cstrBytes "bad.lnk/" },
     { start := pDirA,     perm := .rw, bytes := cstrBytes "dirA" },
     { start := pDirB,     perm := .rw, bytes := cstrBytes "dirB" },
     { start := pDirASub,  perm := .rw, bytes := cstrBytes "dirA/sub" },
     { start := pMovedF,   perm := .rw, bytes := cstrBytes "moved.bin" },
     { start := pExistF,   perm := .rw, bytes := cstrBytes "exist.bin" },
     { start := rlBuf,     perm := .rw, bytes := List.replicate 16 0xaa#8 },
     { start := stBuf,     perm := .rw, bytes := List.replicate 256 0xbb#8 }]
  let fsBase := withStdio
    ((({} : FsState).setUmask 0o022#16)
      |>.setEntry ["dirA"] (some .dir)
      |>.setEntry ["dirA", "child.txt"] (some (.file [0x77#8]))
      |>.setEntry ["emptydir"] (some .dir)
      |>.setEntry ["orig.bin"] (some (.file [0x31#8, 0x32#8, 0x33#8]))
      |>.setEntry ["exist.bin"] (some (.file [0x99#8])))
  let dirAIno := (fsBase.tree.lookupName ["dirA"]).getD 0
  let origIno := (fsBase.tree.lookupName ["orig.bin"]).getD 0
  let fs0 := (fsBase.setFd 3#64 (some { ino := origIno, accMode := .rdwr, kind := .localFile }))
    |>.setFd 4#64 (some { ino := rootInodeId, accMode := .rdonly, kind := .localDir })
  let s0 : State := { pc := 0x1000#64, mem := mem0, os := { fs := fs0 } }
  let sInDirA : State := { pc := 0x1000#64, mem := mem0, os := { fs := fs0.setCwd dirAIno } }
  let rmDirFlag : BitVec 64 := AT_REMOVEDIR_W32.zeroExtend 64
  let noRepFlag : BitVec 64 := RENAME_NOREPLACE_W32.zeroExtend 64
  -- 1. `mkdirat`
  let sMkdir    := callSyscall6 s0 SYS_MKDIRAT atFdcwd64 pNewDir 0o1777#64 0#64 0#64 0#64
  let sMkdirSl  := callSyscall6 s0 SYS_MKDIRAT atFdcwd64 pNewDirSl 0o750#64 0#64 0#64 0#64
  let sMkExist  := callSyscall6 s0 SYS_MKDIRAT atFdcwd64 pDirA 0o755#64 0#64 0#64 0#64
  let sMkEmpty  := callSyscall6 s0 SYS_MKDIRAT atFdcwd64 pEmptyStr 0o755#64 0#64 0#64 0#64
  -- 2. `unlinkat`
  let sUnlBadFl := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 0x90000#64 1#64 0#64 0#64 0#64
  let sUnlDir0  := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pEmptyDir 0#64 0#64 0#64 0#64
  let sUnlNonE  := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pNonEmpty rmDirFlag 0#64 0#64 0#64
  let sUnlEmpD  := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pEmptyDir rmDirFlag 0#64 0#64 0#64
  let sUnlRegD  := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pRegFile rmDirFlag 0#64 0#64 0#64
  let sUnlDotD  := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pDot rmDirFlag 0#64 0#64 0#64
  let sUnlReg   := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pRegFile 0#64 0#64 0#64 0#64
  -- 3. `symlinkat` & `readlinkat`
  let sSymOk    := callSyscall6 s0 SYS_SYMLINKAT pRawTgt atFdcwd64 pLinkName 0#64 0#64 0#64
  let sSymEmpty := callSyscall6 s0 SYS_SYMLINKAT pEmptyStr atFdcwd64 pLinkName 0#64 0#64 0#64
  let sSymExist := callSyscall6 s0 SYS_SYMLINKAT pRawTgt atFdcwd64 pRegFile 0#64 0#64 0#64
  let sSymSlash := callSyscall6 s0 SYS_SYMLINKAT pRawTgt atFdcwd64 pBadLnkSl 0#64 0#64 0#64
  let sRlFull   := callSyscall6 sSymOk SYS_READLINKAT atFdcwd64 pLinkName rlBuf 16#64 0#64 0#64
  let sRlTrunc  := callSyscall6 sSymOk SYS_READLINKAT atFdcwd64 pLinkName rlBuf 2#64 0#64 0#64
  let sRlZero   := callSyscall6 sSymOk SYS_READLINKAT atFdcwd64 0x90000#64 rlBuf 0#64 0#64 0#64
  let sRlNonSym := callSyscall6 s0 SYS_READLINKAT atFdcwd64 pRegFile rlBuf 16#64 0#64 0#64
  let sRlEmpReg := callSyscall6 s0 SYS_READLINKAT 3#64 pEmptyStr rlBuf 16#64 0#64 0#64
  -- 4. `renameat2`: `RENAME_NOREPLACE`, subtree rename + `cwd`, self-subtree `-EINVAL`, open-fd survival & mode following rename, dir↔non-dir mismatch
  let sRnNoRepE := callSyscall6 s0 SYS_RENAMEAT2 atFdcwd64 pRegFile atFdcwd64 pExistF noRepFlag 0#64
  let sRnNoRep  := callSyscall6 s0 SYS_RENAMEAT2 atFdcwd64 pRegFile atFdcwd64 pMovedF noRepFlag 0#64
  -- After renaming `orig.bin` -> `moved.bin`, open fd 3 still reads it, `fchmod(3, 0o600)` updates `moved.bin`!
  let sRnRead   := callSyscall6 sRnNoRep SYS_PREAD64 3#64 rlBuf 3#64 0#64 0#64 0#64
  let sRnFchm   := callSyscall6 sRnNoRep SYS_FCHMOD 3#64 0o600#64 0#64 0#64 0#64 0#64
  let sRnStxNew := callSyscall6 sRnFchm SYS_STATX atFdcwd64 pMovedF 0#64 (STATX_BASIC_STATS.zeroExtend 64) stBuf 0#64
  -- Subtree rename `dirA` -> `dirB` via root `dfd = 4` (also moving `cwd = ["dirA"]` -> `["dirB"]`)
  let sRnSub    := callSyscall6 sInDirA SYS_RENAMEAT2 4#64 pDirA 4#64 pDirB 0#64 0#64
  let sRnSelf   := callSyscall6 s0 SYS_RENAMEAT2 atFdcwd64 pDirA atFdcwd64 pDirASub 0#64 0#64
  let sRnDirReg := callSyscall6 s0 SYS_RENAMEAT2 atFdcwd64 pDirA atFdcwd64 pExistF 0#64 0#64
  let sRnRegDir := callSyscall6 s0 SYS_RENAMEAT2 atFdcwd64 pExistF atFdcwd64 pEmptyDir 0#64 0#64
  let sRnDirNe  := callSyscall6 s0 SYS_RENAMEAT2 atFdcwd64 pEmptyDir atFdcwd64 pDirA 0#64 0#64
  let sRnBadFl  := callSyscall6 s0 SYS_RENAMEAT2 atFdcwd64 pRegFile atFdcwd64 pMovedF 8#64 0#64
  let sRnExch   := callSyscall6 s0 SYS_RENAMEAT2 atFdcwd64 pRegFile atFdcwd64 pExistF 2#64 0#64
  let mkdIno := (sMkdir.fs.tree.lookupName ["mkd"]).getD 0
  let symIno := (sSymOk.fs.tree.lookupName ["raw.lnk"]).getD 0
  -- Assertions (`mkdirat`)
  sMkdir.status == .Running && sMkdir.readReg64 .x0 == 0#64 &&
  (sMkdir.fs.tree.inodes mkdIno) == some { mode := 0o1755#16, content := .dir } &&
  sMkdirSl.status == .Running && sMkdirSl.readReg64 .x0 == 0#64 &&
  sMkdirSl.fs.entries ["mkdsl"] == some .dir &&
  sMkExist.status == .Running && sMkExist.readReg64 .x0 == -EEXIST &&
  sMkEmpty.status == .Running && sMkEmpty.readReg64 .x0 == -ENOENT &&
  -- Assertions (`unlinkat`)
  sUnlBadFl.status == .Running && sUnlBadFl.readReg64 .x0 == -EINVAL &&
  sUnlDir0.status == .Running && sUnlDir0.readReg64 .x0 == -EISDIR &&
  sUnlNonE.status == .Running && sUnlNonE.readReg64 .x0 == -ENOTEMPTY &&
  sUnlEmpD.status == .Running && sUnlEmpD.readReg64 .x0 == 0#64 &&
  sUnlEmpD.fs.entries ["emptydir"] == none &&
  sUnlRegD.status == .Running && sUnlRegD.readReg64 .x0 == -ENOTDIR &&
  sUnlDotD.status == .Running && sUnlDotD.readReg64 .x0 == -EINVAL &&
  sUnlReg.status == .Running && sUnlReg.readReg64 .x0 == 0#64 &&
  sUnlReg.fs.entries ["orig.bin"] == none &&
  sUnlReg.fs.tree.inodes origIno == some { mode := 0o644#16, content := .file [0x31#8, 0x32#8, 0x33#8] } &&
  -- Assertions (`symlinkat` & `readlinkat`)
  sSymOk.status == .Running && sSymOk.readReg64 .x0 == 0#64 &&
  (sSymOk.fs.tree.inodes symIno) == some { mode := 0o777#16, content := .symlink rawTgtBytes } &&
  sSymEmpty.status == .Running && sSymEmpty.readReg64 .x0 == -ENOENT &&
  sSymExist.status == .Running && sSymExist.readReg64 .x0 == -EEXIST &&
  sSymSlash.status == .Running && sSymSlash.readReg64 .x0 == -ENOENT &&
  sRlFull.status == .Running && sRlFull.readReg64 .x0 == 4#64 &&
  sRlFull.mem.readBytes rlBuf 5 == rawTgtBytes ++ [0xaa#8] &&
  sRlTrunc.status == .Running && sRlTrunc.readReg64 .x0 == 2#64 &&
  sRlTrunc.mem.readBytes rlBuf 3 == [0x66#8, 0x6f#8, 0xaa#8] &&
  sRlZero.status == .Running && sRlZero.readReg64 .x0 == -EINVAL &&
  sRlNonSym.status == .Running && sRlNonSym.readReg64 .x0 == -EINVAL &&
  sRlEmpReg.status == .Running && sRlEmpReg.readReg64 .x0 == -ENOENT &&
  -- Assertions (`renameat2`)
  sRnNoRepE.status == .Running && sRnNoRepE.readReg64 .x0 == -EEXIST &&
  sRnNoRep.status == .Running && sRnNoRep.readReg64 .x0 == 0#64 &&
  sRnNoRep.fs.entries ["orig.bin"] == none &&
  sRnNoRep.fs.tree.lookupName ["moved.bin"] == some origIno &&
  sRnRead.status == .Running && sRnRead.readReg64 .x0 == 3#64 &&
  sRnRead.mem.readBytes rlBuf 3 == [0x31#8, 0x32#8, 0x33#8] &&
  sRnFchm.status == .Running && sRnFchm.readReg64 .x0 == 0#64 &&
  sRnStxNew.status == .Running && sRnStxNew.mem.read16 (stBuf + 0x1c#64) == 0o100600#16 &&
  sRnSub.status == .Running && sRnSub.readReg64 .x0 == 0#64 &&
  sRnSub.fs.entries ["dirA"] == none &&
  sRnSub.fs.entries ["dirA", "child.txt"] == none &&
  sRnSub.fs.entries ["dirB", "child.txt"] == some (.file [0x77#8]) &&
  sRnSub.fs.cwd == dirAIno &&
  sRnSub.fs.tree.pathOf sRnSub.fs.cwd == some ["dirB"] &&
  sRnSelf.status == .Running && sRnSelf.readReg64 .x0 == -EINVAL &&
  sRnDirReg.status == .Running && sRnDirReg.readReg64 .x0 == -ENOTDIR &&
  sRnRegDir.status == .Running && sRnRegDir.readReg64 .x0 == -EISDIR &&
  sRnDirNe.status == .Running && sRnDirNe.readReg64 .x0 == -ENOTEMPTY &&
  sRnBadFl.status == .Running && sRnBadFl.readReg64 .x0 == -EINVAL &&
  isExceptionStatus sRnExch.status

theorem namei_and_readlinkat_ok : checkNameiAndReadlinkat = true := by
  decide +kernel

private theorem execReadlinkatRel_opaque_iff (s s' : State)
    (pathStr : String) (parentPath? targetPath? : Option FsPath) (targetIno : InodeId)
    (mode : BitVec 16) (len : Nat)
    (hbs : ((s.readReg64 .x3).truncate 32).sle 0#32 = false)
    (hrc : readCString s.mem (s.readReg64 .x1) = .ok pathStr)
    (hres : resolveAtPath s.os.fs ((s.readReg64 .x0).truncate 32)
      pathStr false false false false false true =
      .ok (parentPath?, targetPath?, some targetIno))
    (hino : s.os.fs.tree.inodes targetIno = some { mode := mode, content := .opaqueSymlink len })
    (hchk : (!decide ((s.readReg64 .x2).toNat + min ((s.readReg64 .x3).truncate 32).toNat len ≤
              arm64Abi.userVaLimit.toNat) ||
             !s.mem.canWrite (s.readReg64 .x2) (min ((s.readReg64 .x3).truncate 32).toNat len)) = false) :
    execReadlinkatRel s s' ↔
      ∃ outBytes : List (BitVec 8),
        outBytes.length = min ((s.readReg64 .x3).truncate 32).toNat len ∧
        0#8 ∉ outBytes ∧
        s' = applySyscallResult s (AsmCore.SyscallResult.retVal
          (s.mem.writeBytes (s.readReg64 .x2) outBytes) s.os
          (BitVec.ofNat 64 (min ((s.readReg64 .x3).truncate 32).toNat len))) := by
  unfold execReadlinkatRel AsmCore.execReadlinkatRel
  dsimp only [arm64Abi, arm64Args] at hchk ⊢
  simp only [hbs, hrc, hres, hino, hchk, Bool.false_eq_true, ↓reduceIte]

/-- Direct relational conformance of `execReadlinkatRel` on `.opaqueSymlink 5` (`bufsiz = 3`):
    accepts any 3-byte NUL-free payload and rejects both NUL-containing payloads and wrong lengths. -/
theorem readlinkat_opaque_symlink_rel_ok :
    let pLnk : BitVec 64 := 0x52000#64
    let buf  : BitVec 64 := 0x52020#64
    let mem0 := memOfRegions
      [{ start := pLnk, perm := .rw, bytes := cstrBytes "op.lnk" },
       { start := buf,  perm := .rw, bytes := List.replicate 8 0#8 }]
    let fs0 := withStdio (({} : FsState).setEntry ["op.lnk"] (some (.opaqueSymlink 5)))
    let s0 : State := { pc := 0x1000#64, mem := mem0, os := { fs := fs0 } }
    let sIn := prepSyscall6 s0 SYS_READLINKAT atFdcwd64 pLnk buf 3#64 0#64 0#64
    let sGood := ((sIn.setMem (sIn.mem.writeBytes buf [0x61#8, 0x62#8, 0x63#8])).writeReg64 .x0 3#64).advancePC
    let sBadNul := ((sIn.setMem (sIn.mem.writeBytes buf [0x61#8, 0x00#8, 0x63#8])).writeReg64 .x0 3#64).advancePC
    let sBadLen := ((sIn.setMem (sIn.mem.writeBytes buf [0x61#8, 0x62#8])).writeReg64 .x0 2#64).advancePC
    execReadlinkatRel sIn sGood ∧
    ¬ execReadlinkatRel sIn sBadNul ∧
    ¬ execReadlinkatRel sIn sBadLen := by
  intro pLnk buf mem0 fs0 s0 sIn sGood sBadNul sBadLen
  let lnkIno : InodeId := (fs0.tree.lookupName ["op.lnk"]).getD 0
  have hIff : ∀ s', execReadlinkatRel sIn s' ↔
      ∃ outBytes : List (BitVec 8),
        outBytes.length = min ((sIn.readReg64 .x3).truncate 32).toNat 5 ∧
        0#8 ∉ outBytes ∧
        s' = applySyscallResult sIn (AsmCore.SyscallResult.retVal
          (sIn.mem.writeBytes (sIn.readReg64 .x2) outBytes) sIn.os
          (BitVec.ofNat 64 (min ((sIn.readReg64 .x3).truncate 32).toNat 5))) :=
    fun s' => execReadlinkatRel_opaque_iff sIn s' "op.lnk" (some []) (some ["op.lnk"]) lnkIno 0o777#16 5
      (by dsimp only [sIn, s0, fs0, mem0, buf, pLnk]; decide +kernel)
      (fsResolve_ok_of_eq (by dsimp only [sIn, s0, fs0, mem0, buf, pLnk]; decide +kernel))
      (fsResolve_ok_of_eq (by dsimp only [lnkIno, sIn, s0, fs0, mem0, buf, pLnk]; decide +kernel))
      (by dsimp only [lnkIno, sIn, s0, fs0, mem0, buf, pLnk]; decide +kernel)
      (by dsimp only [sIn, s0, fs0, mem0, buf, pLnk]; decide +kernel)
  have hBuf : sIn.readReg64 .x2 = buf := by
    dsimp only [sIn, s0, fs0, mem0, buf, pLnk]; decide +kernel
  have hLen3 : min ((sIn.readReg64 .x3).truncate 32).toNat 5 = 3 := by
    dsimp only [sIn, s0, fs0, mem0, buf, pLnk]; decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · rw [hIff, hBuf, hLen3]
    refine ⟨[0x61#8, 0x62#8, 0x63#8], rfl, ?_, rfl⟩
    decide +kernel
  · rw [hIff, hBuf, hLen3]
    rintro ⟨bs, hlen, hnoNul, heq⟩
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩
    · cases hlen
    · cases hlen
    · cases hlen
    · have hbyte := congrArg (fun st => st.mem.read8 (buf + 1#64)) heq
      have hb1 : b1 = 0#8 := by
        simpa [sBadNul, buf, AsmCore.SyscallResult.retVal,
          Mem.writeBytes, Mem.write8, Mem.read8,
          CpuState.advancePC, CpuState.writeReg64, CpuState.setMem] using hbyte.symm
      exact hnoNul (by simp [hb1])
    · cases hlen
  · rw [hIff, hBuf, hLen3]
    rintro ⟨bs, _, _, heq⟩
    have hx0 := congrArg (fun st => st.readReg64 .x0) heq
    simp [sBadLen, AsmCore.SyscallResult.retVal,
      CpuState.advancePC, CpuState.writeReg64,
      CpuState.readReg64, CpuState.setMem, RegFile.read, RegFile.write] at hx0

/-! ## `fchmod`, `fchmodat`, & `utimensat` -/

/-- Conformance checks for `execFchmod`, `execFchmodat` (3-arg Linux syscall ignoring garbage in
    `X3`), and `execUtimensat` (`UTIME_OMIT`/`UTIME_OMIT` short-circuit ignoring bad `dfd`/`path`/
    `flags`, `UTIME_NOW`, valid timestamps, invalid `tv_nsec` `-EINVAL`, `do_utimes_fd`,
    `AT_SYMLINK_NOFOLLOW`, and `AT_EMPTY_PATH`). -/
def checkChmodAndUtimensat : Bool :=
  let pFile     : BitVec 64 := 0x60000#64
  let pLink     : BitVec 64 := 0x60020#64
  let pDangle   : BitVec 64 := 0x60040#64
  let pEmpty    : BitVec 64 := 0x60060#64
  let tsBothOm  : BitVec 64 := 0x61000#64
  let tsNowOm   : BitVec 64 := 0x61020#64
  let tsValid   : BitVec 64 := 0x61040#64
  let tsBadNeg  : BitVec 64 := 0x61060#64
  let tsBadBig  : BitVec 64 := 0x61080#64
  let tsBadSent : BitVec 64 := 0x610a0#64
  let mem0 := memOfRegions
    [{ start := pFile,     perm := .rw, bytes := cstrBytes "f.bin" },
     { start := pLink,     perm := .rw, bytes := cstrBytes "f.lnk" },
     { start := pDangle,   perm := .rw, bytes := cstrBytes "dangle.lnk" },
     { start := pEmpty,    perm := .rw, bytes := [0#8] },
     { start := tsBothOm,  perm := .rw, bytes := utimensPairBytes (-5#64) UTIME_OMIT 123#64 UTIME_OMIT },
     { start := tsNowOm,   perm := .rw, bytes := utimensPairBytes (-1#64) UTIME_NOW 0#64 UTIME_OMIT },
     { start := tsValid,   perm := .rw, bytes := utimensPairBytes 1700000000#64 999999999#64 1700000001#64 0#64 },
     { start := tsBadNeg,  perm := .rw, bytes := utimensPairBytes 0#64 (-1#64) 0#64 0#64 },
     { start := tsBadBig,  perm := .rw, bytes := utimensPairBytes 0#64 0#64 0#64 1000000000#64 },
     { start := tsBadSent, perm := .rw, bytes := utimensPairBytes 0#64 0x3ffffffd#64 0#64 0#64 }]
  let fsBase := withStdio
    (({} : FsState)
      |>.setEntry ["f.bin"] (some (.file [0x01#8]))
      |>.setEntry ["f.lnk"] (some (.symlink [0x66#8, 0x2e#8, 0x62#8, 0x69#8, 0x6e#8]))
      |>.setEntry ["dangle.lnk"] (some (.symlink [0x6e#8, 0x6f#8, 0x70#8, 0x65#8]))
      |>.setEntry ["sub"] (some .dir))
  let fIno   := (fsBase.tree.lookupName ["f.bin"]).getD 0
  let subIno := (fsBase.tree.lookupName ["sub"]).getD 0
  let (t1, memIno) := fsBase.tree.allocInode { mode := 0o600#16, content := .file [0x02#8] }
  let fs0 := (fsBase.setTree t1)
    |>.setFd 3#64 (some { ino := fIno, accMode := .rdwr, kind := .localFile })
    |>.setFd 4#64 (some { ino := subIno, accMode := .rdonly, kind := .localDir })
    |>.setFd 5#64 (some { ino := memIno, accMode := .rdwr, kind := .memfd })
    |>.setFd 6#64 (some { ino := fIno, accMode := .rdonly, kind := .oPath })
    |>.setFd 7#64 (some { accMode := .rdwr, kind := .socket (.unix .stream) })
    |>.setFd 8#64 (some { accMode := .rdwr, kind := .custom 0 })
  let s0 : State := { pc := 0x1000#64, mem := mem0, os := { fs := fs0 } }
  let atNoFol : BitVec 64 := AT_SYMLINK_NOFOLLOW_W32.zeroExtend 64
  let atEmpty : BitVec 64 := AT_EMPTY_PATH_W32.zeroExtend 64
  -- 1. `fchmod`
  let sFcFile  := callSyscall6 s0 SYS_FCHMOD 3#64 0x1f3ed#64 0#64 0#64 0#64 0#64
  let sFcDir   := callSyscall6 s0 SYS_FCHMOD 4#64 0o700#64 0#64 0#64 0#64 0#64
  let sFcMem   := callSyscall6 s0 SYS_FCHMOD 5#64 0o400#64 0#64 0#64 0#64 0#64
  let sFcOpath := callSyscall6 s0 SYS_FCHMOD 6#64 0o600#64 0#64 0#64 0#64 0#64
  let sFcSock  := callSyscall6 s0 SYS_FCHMOD 7#64 0o600#64 0#64 0#64 0#64 0#64
  let sFcStdio := callSyscall6 s0 SYS_FCHMOD 1#64 0o600#64 0#64 0#64 0#64 0#64
  let sFcCust  := callSyscall6 s0 SYS_FCHMOD 8#64 0o600#64 0#64 0#64 0#64 0#64
  -- 2. `fchmodat` (3-arg: garbage `X3` ignored, follows symlink!)
  let sFcaFile := callSyscall6 s0 SYS_FCHMODAT atFdcwd64 pFile 0o640#64 0xdeadbeef#64 0#64 0#64
  let sFcaSym  := callSyscall6 s0 SYS_FCHMODAT atFdcwd64 pLink 0o600#64 atNoFol 0#64 0#64
  let sFcaDng  := callSyscall6 s0 SYS_FCHMODAT atFdcwd64 pDangle 0o600#64 atNoFol 0#64 0#64
  -- 3. `utimensat`
  let sUtOmit  := callSyscall6 s0 SYS_UTIMENSAT (-999#64) 0x90000#64 tsBothOm 0xdeadbeef#64 0#64 0#64
  let sUtNow   := callSyscall6 s0 SYS_UTIMENSAT atFdcwd64 pFile tsNowOm 0#64 0#64 0#64
  let sUtValid := callSyscall6 s0 SYS_UTIMENSAT atFdcwd64 pFile tsValid 0#64 0#64 0#64
  let sUtNullT := callSyscall6 s0 SYS_UTIMENSAT atFdcwd64 pFile 0#64 0#64 0#64 0#64
  let sUtNegNs := callSyscall6 s0 SYS_UTIMENSAT atFdcwd64 pFile tsBadNeg 0#64 0#64 0#64
  let sUtBigNs := callSyscall6 s0 SYS_UTIMENSAT atFdcwd64 pFile tsBadBig 0#64 0#64 0#64
  let sUtSntNs := callSyscall6 s0 SYS_UTIMENSAT atFdcwd64 pFile tsBadSent 0#64 0#64 0#64
  let sUtFdOk  := callSyscall6 s0 SYS_UTIMENSAT 3#64 0#64 tsNowOm 0#64 0#64 0#64
  let sUtFdFlg := callSyscall6 s0 SYS_UTIMENSAT 3#64 0#64 tsNowOm atNoFol 0#64 0#64
  let sUtFdOp  := callSyscall6 s0 SYS_UTIMENSAT 6#64 0#64 tsNowOm 0#64 0#64 0#64
  let sUtFdSck := callSyscall6 s0 SYS_UTIMENSAT 7#64 0#64 tsNowOm 0#64 0#64 0#64
  let sUtFdBad := callSyscall6 s0 SYS_UTIMENSAT 3#64 0#64 tsBadBig 0#64 0#64 0#64
  let sUtDngNf := callSyscall6 s0 SYS_UTIMENSAT atFdcwd64 pDangle tsNowOm atNoFol 0#64 0#64
  let sUtDngFl := callSyscall6 s0 SYS_UTIMENSAT atFdcwd64 pDangle tsNowOm 0#64 0#64 0#64
  let sUtEmpOp := callSyscall6 s0 SYS_UTIMENSAT 6#64 pEmpty tsNowOm atEmpty 0#64 0#64
  let sUtBadFl := callSyscall6 s0 SYS_UTIMENSAT atFdcwd64 pFile tsNowOm 1#64 0#64 0#64
  let sUtNullP := callSyscall6 s0 SYS_UTIMENSAT atFdcwd64 0#64 tsNowOm 0#64 0#64 0#64
  -- Assertions (`fchmod` & `fchmodat`)
  sFcFile.status == .Running && sFcFile.readReg64 .x0 == 0#64 &&
  (sFcFile.fs.tree.inodes fIno).map (·.mode) == some 0o1755#16 &&
  sFcDir.status == .Running && sFcDir.readReg64 .x0 == 0#64 &&
  (sFcDir.fs.tree.inodes subIno).map (·.mode) == some 0o700#16 &&
  sFcMem.status == .Running && sFcMem.readReg64 .x0 == 0#64 &&
  (sFcMem.fs.tree.inodes memIno).map (·.mode) == some 0o400#16 &&
  sFcOpath.status == .Running && sFcOpath.readReg64 .x0 == -EBADF &&
  isExceptionStatus sFcSock.status &&
  isExceptionStatus sFcStdio.status &&
  isExceptionStatus sFcCust.status &&
  sFcaFile.status == .Running && sFcaFile.readReg64 .x0 == 0#64 &&
  (sFcaFile.fs.tree.inodes fIno).map (·.mode) == some 0o640#16 &&
  sFcaSym.status == .Running && sFcaSym.readReg64 .x0 == 0#64 &&
  (sFcaSym.fs.tree.inodes fIno).map (·.mode) == some 0o600#16 &&
  sFcaDng.status == .Running && sFcaDng.readReg64 .x0 == -ENOENT &&
  -- Assertions (`utimensat`)
  sUtOmit.status == .Running && sUtOmit.readReg64 .x0 == 0#64 &&
  sUtNow.status == .Running && sUtNow.readReg64 .x0 == 0#64 &&
  sUtValid.status == .Running && sUtValid.readReg64 .x0 == 0#64 &&
  sUtNullT.status == .Running && sUtNullT.readReg64 .x0 == 0#64 &&
  sUtNegNs.status == .Running && sUtNegNs.readReg64 .x0 == -EINVAL &&
  sUtBigNs.status == .Running && sUtBigNs.readReg64 .x0 == -EINVAL &&
  sUtSntNs.status == .Running && sUtSntNs.readReg64 .x0 == -EINVAL &&
  sUtFdOk.status == .Running && sUtFdOk.readReg64 .x0 == 0#64 &&
  sUtFdFlg.status == .Running && sUtFdFlg.readReg64 .x0 == -EINVAL &&
  sUtFdOp.status == .Running && sUtFdOp.readReg64 .x0 == -EBADF &&
  isExceptionStatus sUtFdSck.status &&
  sUtFdBad.status == .Running && sUtFdBad.readReg64 .x0 == -EINVAL &&
  sUtDngNf.status == .Running && sUtDngNf.readReg64 .x0 == 0#64 &&
  sUtDngFl.status == .Running && sUtDngFl.readReg64 .x0 == -ENOENT &&
  sUtEmpOp.status == .Running && sUtEmpOp.readReg64 .x0 == 0#64 &&
  sUtBadFl.status == .Running && sUtBadFl.readReg64 .x0 == -EINVAL &&
  sUtNullP.status == .Running && sUtNullP.readReg64 .x0 == -EFAULT

theorem chmod_and_utimensat_ok : checkChmodAndUtimensat = true := by
  decide +kernel

/-! ## `InodeId` `cwd`/`root`, Non-ASCII Byte Filenames, Trailing-Slash `filename_parentat`, & Namei DAC -/

/-- Targeted regression checks for:
    1. `InodeId` `cwd` surviving parent/directory renames (and absolute lookup from `rootInodeId`),
       and `fchdir` on an unlinked directory succeeding (`0`) rather than trapping;
    2. Non-ASCII byte-per-`Char` (`0x80..0xFF`) filename round-trip through `openat`, `getdents64`,
       `symlinkat`, and `readlinkat` without UTF-8 double-encoding;
    3. `filename_parentat` trailing-slash semantics (`rmdir("sym_dir/") -> -ENOTDIR`,
       `unlink("sym_file/") -> -ENOTDIR`, `rename("dir", "new/") -> 0`,
       `readlink("sym_dir/") -> -EINVAL`);
    4. Owner-bit DAC (`-EACCES` on `mkdirat`, `unlinkat`, `symlinkat`, and `renameat2` in a
       non-writable `0o555` parent directory). -/
def checkInodeCwdRawBytesTrailingSlashAndNameiDac : Bool :=
  let rawNameBytes : List (BitVec 8) := [0x66#8, 0x80#8, 0xff#8]
  let rawSymBytes  : List (BitVec 8) := [0x73#8, 0xfe#8]
  let pParent1    : BitVec 64 := 0x70000#64
  let pParent2    : BitVec 64 := 0x70020#64
  let pLeaf       : BitVec 64 := 0x70040#64
  let pAbsInside  : BitVec 64 := 0x70060#64
  let pGone       : BitVec 64 := 0x70080#64
  let pRawDir     : BitVec 64 := 0x700a0#64
  let pRawName    : BitVec 64 := 0x700c0#64
  let pRawSym     : BitVec 64 := 0x700e0#64
  let pSymDirSl   : BitVec 64 := 0x70100#64
  let pSymFileSl  : BitVec 64 := 0x70120#64
  let pDirSrc     : BitVec 64 := 0x70140#64
  let pDirDstSl   : BitVec 64 := 0x70160#64
  let pRoMkdir    : BitVec 64 := 0x70180#64
  let pRoExisting : BitVec 64 := 0x701a0#64
  let pRoSym      : BitVec 64 := 0x701c0#64
  let pRoMoved    : BitVec 64 := 0x701e0#64
  let ioBuf       : BitVec 64 := 0x71000#64
  let memStrs := memOfRegions
    [{ start := pParent1,    perm := .ro, bytes := cstrBytes "p1" },
     { start := pParent2,    perm := .ro, bytes := cstrBytes "p2" },
     { start := pLeaf,       perm := .ro, bytes := cstrBytes "leaf.txt" },
     { start := pAbsInside,  perm := .ro, bytes := cstrBytes "/p2/inner/leaf.txt" },
     { start := pGone,       perm := .ro, bytes := cstrBytes "gone" },
     { start := pRawDir,     perm := .ro, bytes := cstrBytes "rawdir" },
     { start := pRawName,    perm := .ro, bytes := rawNameBytes ++ [0#8] },
     { start := pRawSym,     perm := .ro, bytes := rawSymBytes ++ [0#8] },
     { start := pSymDirSl,   perm := .ro, bytes := cstrBytes "sym_dir/" },
     { start := pSymFileSl,  perm := .ro, bytes := cstrBytes "sym_file/" },
     { start := pDirSrc,     perm := .ro, bytes := cstrBytes "dir_src" },
     { start := pDirDstSl,   perm := .ro, bytes := cstrBytes "dir_dst/" },
     { start := pRoMkdir,    perm := .ro, bytes := cstrBytes "rodir/newd" },
     { start := pRoExisting, perm := .ro, bytes := cstrBytes "rodir/exist" },
     { start := pRoSym,      perm := .ro, bytes := cstrBytes "rodir/lnk" },
     { start := pRoMoved,    perm := .ro, bytes := cstrBytes "rodir/mv" }]
  let mem0 := withRwRange memStrs 0x71000 0x711ff 0xaa#8
  let fsBase := withStdio
    (({} : FsState)
      |>.setEntry ["p1"] (some .dir)
      |>.setEntry ["p1", "inner"] (some .dir)
      |>.setEntry ["p1", "inner", "leaf.txt"] (some (.file [0x42#8]))
      |>.setEntry ["gone"] (some .dir)
      |>.setEntry ["rawdir"] (some .dir)
      |>.setEntry ["dir_src"] (some .dir)
      |>.setEntry ["reg_tgt"] (some (.file [0x11#8]))
      |>.setEntry ["sym_dir"] (some (.symlink (Process.bytesOfString "dir_src")))
      |>.setEntry ["sym_file"] (some (.symlink (Process.bytesOfString "reg_tgt")))
      |>.setEntry ["rodir"] (some .dir)
      |>.setEntry ["rodir", "exist"] (some (.file [0x22#8])))
  let innerIno  := (fsBase.tree.lookupName ["p1", "inner"]).getD 0
  let leafIno   := (fsBase.tree.lookupName ["p1", "inner", "leaf.txt"]).getD 0
  let goneIno   := (fsBase.tree.lookupName ["gone"]).getD 0
  let rawDirIno := (fsBase.tree.lookupName ["rawdir"]).getD 0
  let roDirIno  := (fsBase.tree.lookupName ["rodir"]).getD 0
  let tRo := fsBase.tree.setInode roDirIno (some { mode := 0o555#16, content := .dir })
  let fs0 : FsState :=
    (fsBase.setTree tRo)
      |>.setFd 3#64 (some { ino := rootInodeId, accMode := .rdonly, kind := .localDir })
      |>.setFd 4#64 (some { ino := goneIno, accMode := .rdonly, kind := .localDir })
      |>.setFd 5#64 (some { ino := rawDirIno, accMode := .rdonly, kind := .localDir })
  let s0 : State := { pc := 0x1000#64, mem := mem0, os := { fs := fs0 } }
  -- 1. `InodeId` `cwd` survives renaming parent `"p1"` -> `"p2"`; `fchdir` on unlinked `"gone"` succeeds.
  let sInInner : State := { s0 with os := s0.os.setFs (fs0.setCwd innerIno) }
  let sRnParent := callSyscall6 sInInner SYS_RENAMEAT2 3#64 pParent1 3#64 pParent2 0#64 0#64
  let sOpenRel  := callSyscall6 sRnParent SYS_OPENAT atFdcwd64 pLeaf 0#64 0#64 0#64 0#64
  -- Plain absolute lookups fail closed: `FsTree` models only the initial working-directory subtree.
  let sOpenAbs  := callSyscall6 sRnParent SYS_OPENAT atFdcwd64 pAbsInside 0#64 0#64 0#64 0#64
  let sRmdirGone := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pGone (AT_REMOVEDIR_W32.zeroExtend 64) 0#64 0#64 0#64
  let sFchdirUnl := callSyscall6 sRmdirGone SYS_FCHDIR 4#64 0#64 0#64 0#64 0#64 0#64
  let sGdUnl     := callSyscall6 sFchdirUnl SYS_GETDENTS64 4#64 ioBuf 256#64 0#64 0#64 0#64
  -- 2. Non-ASCII byte-per-`Char` (`0x80..0xFF`) filename round-trip through `openat`/`symlinkat`/`readlinkat`/`getdents64`.
  let flCreatRdwr : BitVec 64 := (2#32 ||| O_CREAT_W32).zeroExtend 64
  let sRawOpen := callSyscall6 s0 SYS_OPENAT 5#64 pRawName flCreatRdwr 0o644#64 0#64 0#64
  let rawFileIno := (sRawOpen.fs.tree.lookupName ["rawdir", decodeCBytes rawNameBytes]).getD 0
  let sRawSym  := callSyscall6 sRawOpen SYS_SYMLINKAT pRawName 5#64 pRawSym 0#64 0#64 0#64
  let rawSymIno := (sRawSym.fs.tree.lookupName ["rawdir", decodeCBytes rawSymBytes]).getD 0
  let sRawReopen := callSyscall6 sRawSym SYS_OPENAT 5#64 pRawName 0#64 0#64 0#64 0#64
  let sRawRl     := callSyscall6 sRawSym SYS_READLINKAT 5#64 pRawSym ioBuf 16#64 0#64 0#64
  let sRawGd     := callSyscall6 sRawSym SYS_GETDENTS64 5#64 ioBuf 256#64 0#64 0#64 0#64
  let expRawGd :=
    expectedDirent64Bytes (BitVec.ofNat 64 rawDirIno) 1#64 DT_DIR [0x2e#8] ++
    expectedDirent64Bytes (BitVec.ofNat 64 rootInodeId) 2#64 DT_DIR [0x2e#8, 0x2e#8] ++
    expectedDirent64Bytes (BitVec.ofNat 64 rawSymIno) 3#64 DT_LNK rawSymBytes ++
    expectedDirent64Bytes (BitVec.ofNat 64 rawFileIno) 4#64 DT_REG rawNameBytes
  -- 3. `filename_parentat` trailing-slash semantics.
  let sRmdirSymSl  := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pSymDirSl (AT_REMOVEDIR_W32.zeroExtend 64) 0#64 0#64 0#64
  let sUnlinkSymSl := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pSymFileSl 0#64 0#64 0#64 0#64
  let sRenameDirSl := callSyscall6 s0 SYS_RENAMEAT2 atFdcwd64 pDirSrc atFdcwd64 pDirDstSl 0#64 0#64
  let sRlSymDirSl  := callSyscall6 s0 SYS_READLINKAT atFdcwd64 pSymDirSl ioBuf 16#64 0#64 0#64
  -- 4. Owner-bit DAC (`-EACCES` in non-writable `0o555` parent `rodir`).
  let sDacMkdir  := callSyscall6 s0 SYS_MKDIRAT atFdcwd64 pRoMkdir 0o755#64 0#64 0#64 0#64
  let sDacUnlink := callSyscall6 s0 SYS_UNLINKAT atFdcwd64 pRoExisting 0#64 0#64 0#64 0#64
  let sDacSym    := callSyscall6 s0 SYS_SYMLINKAT pLeaf atFdcwd64 pRoSym 0#64 0#64 0#64
  let sDacRename := callSyscall6 s0 SYS_RENAMEAT2 atFdcwd64 pRoExisting atFdcwd64 pRoMoved 0#64 0#64
  -- Assertions
  sRnParent.status == .Running && sRnParent.readReg64 .x0 == 0#64 &&
  sRnParent.fs.cwd == innerIno &&
  sRnParent.fs.tree.pathOf innerIno == some ["p2", "inner"] &&
  sOpenRel.status == .Running && sOpenRel.readReg64 .x0 == 6#64 &&
  (sOpenRel.fs.fds 6#64).map (·.ino) == some leafIno &&
  sOpenAbs.status == .Exception "unmodeled absolute path" &&
  sRmdirGone.status == .Running && sRmdirGone.readReg64 .x0 == 0#64 &&
  sFchdirUnl.status == .Running && sFchdirUnl.readReg64 .x0 == 0#64 &&
  sFchdirUnl.fs.cwd == goneIno &&
  sGdUnl.status == .Running && sGdUnl.readReg64 .x0 == -ENOENT &&
  sRawOpen.status == .Running && sRawOpen.readReg64 .x0 == 6#64 &&
  sRawSym.status == .Running && sRawSym.readReg64 .x0 == 0#64 &&
  sRawReopen.status == .Running && sRawReopen.readReg64 .x0 == 7#64 &&
  (sRawReopen.fs.fds 7#64).map (·.ino) == some rawFileIno &&
  sRawRl.status == .Running && sRawRl.readReg64 .x0 == 3#64 &&
  sRawRl.mem.readBytes ioBuf 4 == rawNameBytes ++ [0xaa#8] &&
  sRawGd.status == .Running && sRawGd.readReg64 .x0 == BitVec.ofNat 64 expRawGd.length &&
  sRawGd.mem.readBytes ioBuf expRawGd.length == expRawGd &&
  sRmdirSymSl.status == .Running && sRmdirSymSl.readReg64 .x0 == -ENOTDIR &&
  sUnlinkSymSl.status == .Running && sUnlinkSymSl.readReg64 .x0 == -ENOTDIR &&
  sRenameDirSl.status == .Running && sRenameDirSl.readReg64 .x0 == 0#64 &&
  sRenameDirSl.fs.entries ["dir_dst"] == some .dir &&
  sRenameDirSl.fs.entries ["dir_src"] == none &&
  sRlSymDirSl.status == .Running && sRlSymDirSl.readReg64 .x0 == -EINVAL &&
  sDacMkdir.status == .Running && sDacMkdir.readReg64 .x0 == -EACCES &&
  sDacUnlink.status == .Running && sDacUnlink.readReg64 .x0 == -EACCES &&
  sDacSym.status == .Running && sDacSym.readReg64 .x0 == -EACCES &&
  sDacRename.status == .Running && sDacRename.readReg64 .x0 == -EACCES

theorem inode_cwd_raw_bytes_trailing_slash_and_namei_dac_ok :
    checkInodeCwdRawBytesTrailingSlashAndNameiDac = true := by
  decide +kernel

/-! ## Universal Symbolic Proofs -/

/-- Linux `fchmodat(2)` (`SYS_FCHMODAT = 53`) is a 3-argument syscall: mutating `X3` never alters
    its behavior, return register, memory, OS state, or status. -/
theorem execFchmodat_ignores_x3 (s : State) (v : BitVec 64) :
    execFchmodat (s.writeReg64 .x3 v) = (execFchmodat s).writeReg64 .x3 v := by
  unfold execFchmodat
  have hargs :
      AsmCore.execFchmodat arm64Abi (arm64Args (s.writeReg64 .x3 v))
        (s.writeReg64 .x3 v).mem (s.writeReg64 .x3 v).os =
      AsmCore.execFchmodat arm64Abi (arm64Args s) s.mem s.os := by
    unfold AsmCore.execFchmodat
    simp only [CpuState.writeReg64, CpuState.readReg64, RegFile.read, RegFile.write]
    rfl
  rw [hargs]
  generalize AsmCore.execFchmodat arm64Abi (arm64Args s) s.mem s.os = res
  dsimp only [applySyscallResult, CpuState.writeReg64]
  cases hwr : res.writeRet with
  | false => rfl
  | true =>
    congr 1
    ext i
    simp only [RegFile.write]
    by_cases h0 : i = 0#5
    · subst h0; simp
    · simp [h0]

/-- Linux `utimensat(2)` (`fs/utimes.c:152-155`): when both `times[0].tv_nsec` and
    `times[1].tv_nsec` equal `UTIME_OMIT`, `execUtimensat` immediately returns `0` without
    validating `dfd` (`X0`), `pathname` (`X1`), or `flags` (`X3`). -/
theorem execUtimensat_both_omit_shortcircuit (s : State)
    (hnn : s.readReg64 .x2 ≠ 0#64)
    (hwrap : (s.readReg64 .x2).toNat + 32 ≤ USER_VA_LIMIT)
    (sec0 sec1 : BitVec 64)
    (ht0 : readTimespec s.mem (s.readReg64 .x2) = .ok (sec0, UTIME_OMIT))
    (ht1 : readTimespec s.mem (s.readReg64 .x2 + 16#64) = .ok (sec1, UTIME_OMIT)) :
    execUtimensat s = (s.writeReg64 .x0 0#64).advancePC := by
  unfold execUtimensat AsmCore.execUtimensat
  dsimp only [arm64Abi, arm64Args, applySyscallResult]
  have hlim : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by decide
  have hwrap16 : (s.readReg64 .x2).toNat + 16 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat := by omega
  have hwrap32 : (s.readReg64 .x2).toNat + 32 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat := by omega
  have hbeq : (s.readReg64 .x2 == 0#64) = false := beq_eq_false_iff_ne.mpr hnn
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_true hwrap16, decide_eq_true hwrap32,
    Bool.not_true, ht0, ht1, beq_self_eq_true, Bool.and_self]
  rfl

/-- `pwrite64(2)` checks `pos < 0` (`X3 < 0`, signed 64-bit) before looking up `fd` (`X0`),
    returning `-EINVAL` unconditionally for any negative offset. -/
theorem execPwrite64_neg_pos_einval (s : State)
    (hneg : (s.readReg64 .x3).slt 0#64 = true) :
    execPwrite64 s = (s.writeReg64 .x0 (-EINVAL)).advancePC := by
  unfold execPwrite64 AsmCore.execPwrite64 AsmCore.execWriteCommon
  dsimp only [arm64Abi, arm64Args, applySyscallResult]
  simp only [hneg, Bool.true_and, ↓reduceIte]
  rfl

/-- `pread64(2)` checks `pos < 0` (`X3 < 0`, signed 64-bit) before looking up `fd` (`X0`),
    uniquely returning `-EINVAL` for any negative offset. -/
theorem execPread64Rel_neg_pos_einval (s s' : State)
    (hneg : (s.readReg64 .x3).slt 0#64 = true) :
    execPread64Rel s s' ↔ s' = (s.writeReg64 .x0 (-EINVAL)).advancePC := by
  unfold execPread64Rel AsmCore.execPread64Rel
  dsimp only [arm64Abi, arm64Args, applySyscallResult]
  rw [hneg]
  rfl

/-- `ftruncate(2)` checks `length < 0` (`X1 < 0`, signed 64-bit) before looking up `fd` (`X0`),
    returning `-EINVAL` unconditionally for any negative length. -/
theorem execFtruncate_neg_len_einval (s : State)
    (hneg : (s.readReg64 .x1).slt 0#64 = true) :
    execFtruncate s = (s.writeReg64 .x0 (-EINVAL)).advancePC := by
  unfold execFtruncate AsmCore.execFtruncate
  dsimp only [arm64Abi, arm64Args, applySyscallResult]
  rw [hneg]
  rfl

/-- `unlinkat(2)` checks `(flags & ~AT_REMOVEDIR) != 0` (`W2`) before reading `pathname` (`X1`)
    or resolving `dfd` (`X0`), returning `-EINVAL` unconditionally for any invalid flags. -/
theorem execUnlinkat_bad_flags_einval (s : State)
    (hbad : ((s.readReg32 .x2) &&& ~~~AT_REMOVEDIR_W32) != 0#32) :
    execUnlinkat s = (s.writeReg64 .x0 (-EINVAL)).advancePC := by
  unfold execUnlinkat AsmCore.execUnlinkat
  dsimp only [arm64Abi, arm64Args, applySyscallResult]
  dsimp only [CpuState.readReg32] at hbad
  rw [hbad]
  rfl

/-- `openat2(2)` rejects `usize < 24` (`X3 < 24`) with `-EINVAL` before dereferencing `how`
    or `filename`. -/
theorem execOpenat2_small_usize_einval (s : State)
    (hsmall : (s.readReg64 .x3).toNat < 24) :
    execOpenat2 s = (s.writeReg64 .x0 (-EINVAL)).advancePC := by
  unfold execOpenat2 AsmCore.execOpenat2
  dsimp only [arm64Abi, arm64Args, applySyscallResult]
  simp only [hsmall, ↓reduceIte]
  rfl

/-- `openat2(2)` rejects `usize > 4096` (`X3 > 4096`) with `-E2BIG` before dereferencing `how`
    or `filename`. -/
theorem execOpenat2_huge_usize_e2big (s : State)
    (hhuge : 4096 < (s.readReg64 .x3).toNat) :
    execOpenat2 s = (s.writeReg64 .x0 (-E2BIG)).advancePC := by
  unfold execOpenat2 AsmCore.execOpenat2
  dsimp only [arm64Abi, arm64Args, applySyscallResult]
  have hnotSmall : ¬ (s.readReg64 .x3).toNat < 24 := by omega
  simp only [hnotSmall, hhuge, ↓reduceIte]
  rfl

/-! ## `umask` (`SYS_UMASK = 166`) and `fchdir` (`SYS_FCHDIR = 50`) -/

/-- `umask` masks to `0o777`, returns the previous mask, and governs mode creation in both
    `openat2` (`(mode & 0o7777) & ~umask`) and `mkdirat` (`(mode & 0o1777) & ~umask`). -/
def checkUmaskSuite : Bool :=
  let mkState (mem : Memory := Mem.empty) (os : LinuxOsState := {})
      (x0 x1 x2 x3 : BitVec 64 := 0#64) : State :=
    let s0 : State := { pc := 0x1000#64, mem := mem, os := os }
    ((((s0.writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64 .x2 x2).writeReg64 .x3 x3)
  let pathPtr  : BitVec 64 := 0x21000#64
  let pathPtr2 : BitVec 64 := 0x21100#64
  let howPtr   : BitVec 64 := 0x21200#64
  let howPtr2  : BitVec 64 := 0x21300#64
  let os0 : LinuxOsState := {}
  let s1 := execUmask (mkState Mem.empty os0 0o7777#64)
  let s2 := execUmask (mkState Mem.empty s1.os 0o077#64)
  let s3 := execUmask (mkState Mem.empty s2.os (0x123456780000f000#64 ||| 0o027#64))
  let memOpen := memOfRegions
    [{ start := pathPtr, perm := .ro, bytes := cstrBytes "f.txt" },
     { start := pathPtr2, perm := .ro, bytes := cstrBytes "g.txt" },
     { start := howPtr, perm := .ro,
       bytes := openHowBytes ((O_CREAT_W32 ||| 1#32).zeroExtend 64) 0o666#64 0#64 },
     { start := howPtr2, perm := .ro,
       bytes := openHowBytes ((O_CREAT_W32 ||| 1#32).zeroExtend 64) 0o7777#64 0#64 }]
  -- With umask = 0o027 from `s3`, create `f.txt` (mode 0o666 -> 0o640) and `g.txt` (0o7777 -> 0o7750).
  let sOpen1 := execOpenat2 (mkState memOpen s3.os (AT_FDCWD_W32.signExtend 64) pathPtr howPtr 24#64)
  let sOpen2 := execOpenat2 (mkState memOpen sOpen1.os (AT_FDCWD_W32.signExtend 64) pathPtr2 howPtr2 24#64)
  let inoF := sOpen2.os.fs.tree.lookupName ["f.txt"]
  let inoG := sOpen2.os.fs.tree.lookupName ["g.txt"]
  let modeF := inoF.bind (fun i => (sOpen2.os.fs.tree.inodes i).map (·.mode))
  let modeG := inoG.bind (fun i => (sOpen2.os.fs.tree.inodes i).map (·.mode))
  -- With umask = 0o077 from `s2`, create `d1` (0o777 -> 0o700) and `d2` (0o1777 -> 0o1700).
  let memMkdir := memOfRegions
    [{ start := pathPtr, perm := .ro, bytes := cstrBytes "d1" },
     { start := pathPtr2, perm := .ro, bytes := cstrBytes "d2" }]
  let sMk1 := execMkdirat (mkState memMkdir s2.os (AT_FDCWD_W32.signExtend 64) pathPtr 0o777#64)
  let sMk2 := execMkdirat (mkState memMkdir sMk1.os (AT_FDCWD_W32.signExtend 64) pathPtr2 0o1777#64)
  let modeD1 := (sMk2.os.fs.tree.lookupName ["d1"]).bind (fun i => (sMk2.os.fs.tree.inodes i).map (·.mode))
  let modeD2 := (sMk2.os.fs.tree.lookupName ["d2"]).bind (fun i => (sMk2.os.fs.tree.inodes i).map (·.mode))
  s1.status == .Running && s1.pc == 0x1004#64 &&
  s1.readReg64 .x0 == 0o022#64 && s1.os.fs.umask == 0o777#16 &&
  s2.readReg64 .x0 == 0o777#64 && s2.os.fs.umask == 0o077#16 &&
  s3.readReg64 .x0 == 0o077#64 && s3.os.fs.umask == 0o027#16 &&
  sOpen1.status == .Running && sOpen1.readReg64 .x0 == 3#64 &&
  sOpen2.status == .Running && sOpen2.readReg64 .x0 == 4#64 &&
  modeF == some 0o640#16 && modeG == some 0o7750#16 &&
  sMk1.status == .Running && sMk1.readReg64 .x0 == 0#64 &&
  sMk2.status == .Running && sMk2.readReg64 .x0 == 0#64 &&
  modeD1 == some 0o700#16 && modeD2 == some 0o1700#16

theorem umask_suite_ok : checkUmaskSuite = true := by
  decide +kernel

/-- `fchdir` conformance: `.localDir`, directory `.oPath` (including unlinked directory inodes
    since `cwd` is an `InodeId`), `-ENOTDIR` on non-directory fds (regular file, file `.oPath`,
    `.memfd`, `.stdio`, `.socket`), `-EBADF`, `-EACCES` on non-searchable (`!S_IXUSR`) directory,
    and fail-closed traps on `.custom` / unmapped open stdio slots. -/
def checkFchdirSuite : Bool :=
  let mkState (os : LinuxOsState) (x0 : BitVec 64) : State :=
    ({ pc := 0x1000#64, mem := Mem.empty, os := os } : State).writeReg64 .x0 x0
  let fsBase := (({} : FsState).setEntry ["sub"] (some .dir)).setEntry ["reg"] (some (.file [0x41#8]))
  let subIno := (fsBase.tree.lookupName ["sub"]).getD 0
  let regIno := (fsBase.tree.lookupName ["reg"]).getD 0
  -- Allocate an unlinked directory inode (present in `tree.inodes`, absent from `names`) and a
  -- non-searchable directory inode (`0o644`, missing `S_IXUSR`).
  let (tUnlinked, unlinkedDirIno) := fsBase.tree.allocInode { mode := 0o755#16, content := .dir }
  let (tNoExec, noExecDirIno) := tUnlinked.allocInode { mode := 0o644#16, content := .dir }
  let fs0 := (fsBase.setTree tNoExec)
    |>.setFd 0#64 (some { accMode := .rdonly, kind := .stdio })
    |>.setFd 3#64 (some { ino := subIno, accMode := .rdonly, kind := .localDir })
    |>.setFd 4#64 (some { ino := subIno, accMode := .rdonly, kind := .oPath })
    |>.setFd 5#64 (some { ino := regIno, accMode := .rdonly, kind := .localFile })
    |>.setFd 6#64 (some { ino := regIno, accMode := .rdonly, kind := .oPath })
    |>.setFd 7#64 (some { ino := regIno, accMode := .rdwr, kind := .memfd })
    |>.setFd 8#64 (some { ino := 0, accMode := .rdwr, kind := .socket (.unix .stream) })
    |>.setFd 9#64 (some { ino := unlinkedDirIno, accMode := .rdonly, kind := .localDir })
    |>.setFd 10#64 (some { ino := unlinkedDirIno, accMode := .rdonly, kind := .oPath })
    |>.setFd 11#64 (some { ino := 0, accMode := .rdonly, kind := .custom 0 })
    |>.setFd 12#64 (some { ino := noExecDirIno, accMode := .rdonly, kind := .localDir })
  let os0 : LinuxOsState := { fs := fs0 }
  let fsClosedStdio := (fs0.setStdioClosed 1#3).setFd 0#64 none
  let sLocalDir := execFchdir (mkState os0 3#64)
  let sOpathDir := execFchdir (mkState os0 4#64)
  let sRegFile := execFchdir (mkState os0 5#64)
  let sOpathFile := execFchdir (mkState os0 6#64)
  let sMemfd := execFchdir (mkState os0 7#64)
  let sSocket := execFchdir (mkState os0 8#64)
  let sStdio := execFchdir (mkState os0 0#64)
  let sNegFd := execFchdir (mkState os0 (-1#64))
  let sUnmappedFd := execFchdir (mkState os0 99#64)
  let sClosedStdio := execFchdir (mkState { fs := fsClosedStdio } 0#64)
  let sUnlinkedDir := execFchdir (mkState os0 9#64)
  let sUnlinkedOpath := execFchdir (mkState os0 10#64)
  let sCustom := execFchdir (mkState os0 11#64)
  let sNoExec := execFchdir (mkState os0 12#64)
  let sUnmodeledStdio := execFchdir (mkState { fs := fs0.setFd 0#64 none } 0#64)
  sLocalDir.status == .Running && sLocalDir.pc == 0x1004#64 &&
  sLocalDir.readReg64 .x0 == 0#64 && sLocalDir.os.fs.cwd == subIno &&
  sOpathDir.status == .Running && sOpathDir.readReg64 .x0 == 0#64 &&
  sOpathDir.os.fs.cwd == subIno &&
  sRegFile.status == .Running && sRegFile.readReg64 .x0 == -ENOTDIR &&
  sOpathFile.status == .Running && sOpathFile.readReg64 .x0 == -ENOTDIR &&
  sMemfd.status == .Running && sMemfd.readReg64 .x0 == -ENOTDIR &&
  sSocket.status == .Running && sSocket.readReg64 .x0 == -ENOTDIR &&
  sStdio.status == .Running && sStdio.readReg64 .x0 == -ENOTDIR &&
  sNegFd.status == .Running && sNegFd.readReg64 .x0 == -EBADF &&
  sUnmappedFd.status == .Running && sUnmappedFd.readReg64 .x0 == -EBADF &&
  sClosedStdio.status == .Running && sClosedStdio.readReg64 .x0 == -EBADF &&
  sUnlinkedDir.status == .Running && sUnlinkedDir.readReg64 .x0 == 0#64 &&
  sUnlinkedDir.os.fs.cwd == unlinkedDirIno &&
  sUnlinkedOpath.status == .Running && sUnlinkedOpath.readReg64 .x0 == 0#64 &&
  sUnlinkedOpath.os.fs.cwd == unlinkedDirIno &&
  sNoExec.status == .Running && sNoExec.readReg64 .x0 == -EACCES &&
  isExceptionStatus sCustom.status &&
  isExceptionStatus sUnmodeledStdio.status

theorem fchdir_suite_ok : checkFchdirSuite = true := by
  decide +kernel

private theorem bv16_and_irwxugo_not (x : BitVec 16) :
    ((x &&& S_IRWXUGO) &&& ~~~S_IRWXUGO) = 0#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hk, decide_true,
    Bool.true_and]
  cases S_IRWXUGO.getLsbD k <;> simp

/-- `execUmask` always masks the new umask to `S_IRWXUGO` (`0o777`), clears all bits outside
    `S_IRWXUGO`, and returns the previous umask zero-extended to 64 bits. -/
theorem execUmask_masks_to_irwxugo (s : State) :
    (execUmask s).os.fs.umask = ((s.readReg64 .x0).truncate 16 &&& S_IRWXUGO) ∧
    ((execUmask s).os.fs.umask &&& ~~~S_IRWXUGO) = 0#16 ∧
    (execUmask s).readReg64 .x0 = s.os.fs.umask.zeroExtend 64 := by
  refine ⟨rfl, bv16_and_irwxugo_not _, ?_⟩
  simp [execUmask, AsmCore.execUmask, AsmCore.SyscallResult.retVal,
    CpuState.readReg64, RegFile.read, RegFile.write]

/-- Regression check: renaming a directory across different parents invalidates cached
    `dirSnapshot` entries on any open `dirfd` for the moved directory inode so subsequent
    `getdents64` traps instead of returning a stale `..` parent inode, while rewinding via
    `lseek(0)` rebuilds the snapshot with the new parent inode; a same-parent rename preserves
    the moved directory's snapshot. -/
def checkCrossParentDirRenameInvalidatesSnapshot : Bool :=
  let pSrcSub : BitVec 64 := 0x60000#64
  let pDstSub : BitVec 64 := 0x60020#64
  let pSameSub : BitVec 64 := 0x60040#64
  let dentBuf : BitVec 64 := 0x62000#64
  let memStrs := memOfRegions
    [{ start := pSrcSub,  perm := .rw, bytes := cstrBytes "src/sub" },
     { start := pDstSub,  perm := .rw, bytes := cstrBytes "dst/sub" },
     { start := pSameSub, perm := .rw, bytes := cstrBytes "src/sub2" }]
  let mem0 := withRwRange memStrs 0x62000 0x620ff 0#8
  let fsBase := withStdio
    (({} : FsState)
      |>.setEntry ["src"] (some .dir)
      |>.setEntry ["src", "sub"] (some .dir)
      |>.setEntry ["src", "sub", "f.txt"] (some (.file [0x41#8]))
      |>.setEntry ["dst"] (some .dir))
  let subIno := (fsBase.tree.lookupName ["src", "sub"]).getD 0
  let dstIno := (fsBase.tree.lookupName ["dst"]).getD 0
  let fs0 := fsBase.setFd 4#64 (some { ino := subIno, accMode := .rdonly, kind := .localDir })
  let s0 : State := { pc := 0x1000#64, mem := mem0, os := { fs := fs0 } }
  -- Read first record (`.`) only so `dirSnapshot` is cached and `..` is still unread.
  let sPg1 := callSyscall6 s0 SYS_GETDENTS64 4#64 dentBuf 24#64 0#64 0#64 0#64
  -- Cross-parent rename `"src/sub"` -> `"dst/sub"`: must invalidate `subIno`'s snapshot.
  let sCrossRen := callSyscall6 sPg1 SYS_RENAMEAT2 atFdcwd64 pSrcSub atFdcwd64 pDstSub 0#64 0#64
  let sCrossTrap := callSyscall6 sCrossRen SYS_GETDENTS64 4#64 dentBuf 128#64 0#64 0#64 0#64
  -- Rewinding `lseek(0)` recovers and reports `..` with `dstIno`.
  let sRew := callSyscall6 sCrossRen SYS_LSEEK 4#64 0#64 0#64 0#64 0#64 0#64
  let sRecov := callSyscall6 sRew SYS_GETDENTS64 4#64 dentBuf 128#64 0#64 0#64 0#64
  let expDot := expectedDirent64Bytes (BitVec.ofNat 64 subIno) 1#64 DT_DIR [0x2e#8]
  let expNewDot2 := expectedDirent64Bytes (BitVec.ofNat 64 dstIno) 2#64 DT_DIR [0x2e#8, 0x2e#8]
  -- Same-parent rename `"src/sub"` -> `"src/sub2"` keeps `..` unchanged and preserves the snapshot.
  let sSameRen := callSyscall6 sPg1 SYS_RENAMEAT2 atFdcwd64 pSrcSub atFdcwd64 pSameSub 0#64 0#64
  let sSameCont := callSyscall6 sSameRen SYS_GETDENTS64 4#64 dentBuf 128#64 0#64 0#64 0#64
  sPg1.status == .Running && sPg1.readReg64 .x0 == 24#64 &&
  sCrossRen.status == .Running && sCrossRen.readReg64 .x0 == 0#64 &&
  isExceptionStatus sCrossTrap.status &&
  sRecov.status == .Running &&
  sRecov.mem.readBytes dentBuf (expDot.length + expNewDot2.length) == expDot ++ expNewDot2 &&
  sSameRen.status == .Running && sSameRen.readReg64 .x0 == 0#64 &&
  sSameCont.status == .Running && sSameCont.readReg64 .x0 != 0#64

theorem renameat_cross_parent_invalidates_moved_dir_snapshot_ok :
    checkCrossParentDirRenameInvalidatesSnapshot = true := by
  decide +kernel

/-- FS-#5 & FS-#8: `newfstatat(fd, NULL, &st, AT_EMPTY_PATH)` succeeds via `execFstat` (writing the
    identical 128-byte AArch64 `struct stat`), and a partially-writable `statbuf` (first byte
    writable, full 128 bytes not writable) traps fail-closed in both `fstat` and `newfstatat`. -/
def checkNewfstatatNullEmptyPathAndPartialFault : Bool :=
  let pathPtr : BitVec 64 := 0x60000#64
  let fullBuf : BitVec 64 := 0x62000#64
  let partBuf : BitVec 64 := 0x64000#64
  let unmapBuf : BitVec 64 := 0x70000#64
  let payload : List (BitVec 8) := [0x68#8, 0x65#8, 0x6c#8, 0x6c#8, 0x6f#8]
  let fsBase := withStdio (({} : FsState).setEntry ["hello.txt"] (some (.file payload)))
  let fileIno := (fsBase.tree.lookupName ["hello.txt"]).getD 0
  let fs0 := fsBase.setFd 4#64 (some { ino := fileIno, accMode := .rdonly, kind := .localFile })
  let m0 := memOfRegions [{ start := pathPtr, perm := .rw, bytes := cstrBytes "hello.txt" }]
  let mFull := withRwRange m0 0x62000 0x620ff 0#8
  let mPart := withRwRange mFull 0x64000 0x6403f 0#8
  let s0 : State := { pc := 0x1000#64, mem := mPart, os := { fs := fs0 } }
  -- FS-#5: newfstatat(4, NULL, fullBuf, AT_EMPTY_PATH) matches fstat(4, fullBuf)
  let sFstat := callSyscall6 s0 SYS_FSTAT 4#64 fullBuf 0#64 0#64 0#64 0#64
  let sNullAt := callSyscall6 s0 SYS_NEWFSTATAT 4#64 0#64 fullBuf (AT_EMPTY_PATH_W32.zeroExtend 64) 0#64 0#64
  -- FS-#8: partial-fault statbuf traps fail-closed; fully unmapped statbuf returns -EFAULT
  let sFstatPart := callSyscall6 s0 SYS_FSTAT 4#64 partBuf 0#64 0#64 0#64 0#64
  let sNewfPart := callSyscall6 s0 SYS_NEWFSTATAT atFdcwd64 pathPtr partBuf 0#64 0#64 0#64
  let sFstatUnmap := callSyscall6 s0 SYS_FSTAT 4#64 unmapBuf 0#64 0#64 0#64 0#64
  let sNewfUnmap := callSyscall6 s0 SYS_NEWFSTATAT atFdcwd64 pathPtr unmapBuf 0#64 0#64 0#64
  sFstat.status == .Running && sFstat.readReg64 .x0 == 0#64 &&
  sNullAt.status == .Running && sNullAt.readReg64 .x0 == 0#64 &&
  sNullAt.mem.readBytes fullBuf 128 == sFstat.mem.readBytes fullBuf 128 &&
  sNullAt.mem.read64 (fullBuf + 48#64) == 5#64 &&
  sFstatPart.status == .Exception "unmodeled fstat partial-fault statbuf" &&
  sNewfPart.status == .Exception "unmodeled newfstatat partial-fault statbuf" &&
  sFstatUnmap.status == .Running && sFstatUnmap.readReg64 .x0 == EFAULT_RET &&
  sNewfUnmap.status == .Running && sNewfUnmap.readReg64 .x0 == EFAULT_RET

theorem newfstatat_null_empty_path_and_partial_fault_ok :
    checkNewfstatatNullEmptyPathAndPartialFault = true := by
  decide +kernel

end Arm64.Testing.Regression.FsExtSyscalls
