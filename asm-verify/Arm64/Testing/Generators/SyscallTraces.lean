/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Arm64.Trusted.Process
public import Arm64.Testing.Harness.SyscallExec

/-!
# Linux Syscall Differential Trace Generators

Defines `dumpFsDiffTrace`, `dumpMmapDiffTrace`, `dumpSigaltstackDiffTrace`, `dumpMadviseDiffTrace`,
`dumpFsExtDiffTrace`, `dumpNetDiffTrace`, and `dumpAarch64AbiConstants`, which execute Linux AArch64
syscall traces directly via `Arm64.execSyscallDefault` and print comma-separated outcomes (or sorted
`KEY=VAL` AArch64 UAPI constants) for differential comparison against the host Linux kernel in
`tools/run-trusted-tests/src/fs_linux_diff_tests.rs`.
-/

@[expose] public section

namespace Testing.Generators

open Arm64

/-- Execute the CWD-relative FS syscall trace directly via `execSyscallDefault` and emit comma-separated
    results (`ioctl`, `clock_gettime`, `openat`, `fstat`, `pread64`, `read`, `lseek` across
    `SEEK_SET`/`SEEK_CUR`/`SEEK_END`, `close`, `write`, `fcntl` `F_GETFD`/`F_SETFD`) for
    differential testing against the host Linux kernel in
    `tools/run-trusted-tests/src/fs_linux_diff_tests.rs`. -/
def dumpFsDiffTrace : IO Unit := do
  let cstr (str : String) : List (BitVec 8) :=
    (str.toList.map fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]
  let s0 : State :=
    let mem := (Mem.empty.mapZero 0x2000#64 0x1000)
      |>.writeBytes 0x2000#64 (cstr "a")
      |>.writeBytes 0x2010#64 (cstr "b")
      |>.writeBytes 0x2020#64 (cstr "d")
      |>.writeBytes 0x2030#64 (cstr "missing/x")
      |>.writeBytes 0x2050#64 (cstr "a/x")
      |>.writeBytes 0x2070#64 (cstr "d/sub")
      |>.writeBytes 0x2090#64 (cstr ".//d//sub")
      |>.writeBytes 0x20b0#64 (cstr "<stdin>")
      |>.writeBytes 0x20c0#64 (cstr "<stdout>")
      |>.writeBytes 0x20d0#64 (cstr "<stderr>")
      |>.writeBytes 0x2180#64 [0x78#8, 0x79#8, 0x7a#8, 0x21#8]  -- "xyz!"
    let fs := Process.initFsState
      { stdin := [0x41#8]
        dirs  := ["d"]
        files := [("a", [65#8, 66#8, 67#8, 68#8, 69#8, 70#8, 71#8])] }
    { mem, os := { fs } }
  let step (s : State) (nr x0 x1 x2 x3 : BitVec 64) : State :=
    execSyscallDefault (((((s.writeReg64 .x8 nr).writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64 .x2 x2).writeReg64 .x3 x3)
  -- Directory lifecycle via `openat("d", O_RDONLY)` & `openat("d", O_RDONLY|O_CLOEXEC)` -> `fstat` -> `read` (-EISDIR, in-range unmapped -> -EISDIR, count=2^63 -> -EFAULT) -> `write` (-EBADF) -> `fcntl` (`F_GETFD`/`F_SETFD`) -> `close`
  let sDirOpen       := step s0       SYS_OPENAT (-100#64) 0x2020#64  0#64                 0#64 -- open dir "d" -> 3
  let sDirStat       := step sDirOpen SYS_FSTAT  3#64      0x2400#64  0#64                 0#64 -- stat dir "d" -> 0
  let dirMode        := sDirStat.mem.read32 0x2410#64
  let dirNlink       := sDirStat.mem.read32 0x2414#64
  let dirBlksize     := sDirStat.mem.read32 0x2438#64
  let sDirRead       := step sDirStat SYS_READ   3#64      0x2100#64  1#64                 0#64 -- read dir fd -> -21 (-EISDIR)
  let sDirReadUnm    := step sDirRead SYS_READ   3#64      0x90000#64 4#64                 0#64 -- read dir fd (in-range unmapped) -> -21 (-EISDIR)
  let sDirReadEfault := step sDirReadUnm SYS_READ 3#64     0x2100#64  0x8000000000000000#64 0#64 -- read dir fd (count = 2^63) -> -14 (-EFAULT)
  let sDirWrite      := step sDirReadEfault SYS_WRITE 3#64 0x2180#64  1#64                 0#64 -- write dir fd -> -9 (-EBADF)
  let sDirGetFd0     := step sDirWrite   SYS_FCNTL  3#64      1#64      0#64       0#64 -- F_GETFD on dir fd (O_RDONLY) -> 0
  let sDirSetFd1     := step sDirGetFd0  SYS_FCNTL  3#64      2#64      1#64       0#64 -- F_SETFD(FD_CLOEXEC) on dir fd -> 0
  let sDirGetFd1     := step sDirSetFd1  SYS_FCNTL  3#64      1#64      0#64       0#64 -- F_GETFD after F_SETFD(1) -> 1
  let sDirSetFd0     := step sDirGetFd1  SYS_FCNTL  3#64      2#64      0#64       0#64 -- F_SETFD(0) on dir fd -> 0
  let sDirGetFd2     := step sDirSetFd0  SYS_FCNTL  3#64      1#64      0#64       0#64 -- F_GETFD after F_SETFD(0) -> 0
  let sDirClose      := step sDirGetFd2  SYS_CLOSE  3#64      0#64      0#64       0#64 -- close dir fd -> 0
  let sDirCloOpen    := step sDirClose   SYS_OPENAT (-100#64) 0x2020#64 0x80000#64 0#64 -- open dir "d" (O_RDONLY|O_CLOEXEC) -> 3
  let sDirCloGetFd0  := step sDirCloOpen SYS_FCNTL  3#64      1#64      0#64       0#64 -- F_GETFD after O_CLOEXEC dir open -> 1
  let sDirCloSetFd0  := step sDirCloGetFd0 SYS_FCNTL 3#64     2#64      0#64       0#64 -- F_SETFD(0) on O_CLOEXEC dir fd -> 0
  let sDirCloGetFd1  := step sDirCloSetFd0 SYS_FCNTL 3#64     1#64      0#64       0#64 -- F_GETFD after F_SETFD(0) -> 0
  let sDirCloSetFd1  := step sDirCloGetFd1 SYS_FCNTL 3#64     2#64      1#64       0#64 -- F_SETFD(FD_CLOEXEC) on dir fd -> 0
  let sDirCloGetFd2  := step sDirCloSetFd1 SYS_FCNTL 3#64     1#64      0#64       0#64 -- F_GETFD after F_SETFD(1) -> 1
  let sDirCloClose   := step sDirCloGetFd2 SYS_CLOSE 3#64     0#64      0#64       0#64 -- close O_CLOEXEC dir fd -> 0
  let sDirCloClosedGet := step sDirCloClose SYS_FCNTL 3#64    1#64      0#64       0#64 -- F_GETFD on closed dir fd -> -9 (-EBADF)
  let dIno := (s0.fs.tree.lookupName ["d"]).getD 0
  let mkDirDesc (clo : Bool) : FdEntry :=
    { ino := dIno, accMode := .rdonly, append := false, cloexec := clo, offset := 0, kind := .localDir }
  let dirStateParityOk : Bool :=
    [sDirOpen, sDirGetFd0, sDirSetFd1, sDirGetFd1, sDirSetFd0, sDirGetFd2, sDirClose,
     sDirCloOpen, sDirCloGetFd0, sDirCloSetFd0, sDirCloGetFd1, sDirCloSetFd1, sDirCloGetFd2,
     sDirCloClose, sDirCloClosedGet].all (fun s => s.status == .Running) &&
    sDirOpen.fs.fds 3#64 == some (mkDirDesc false) &&
    sDirSetFd1.fs.fds 3#64 == some (mkDirDesc true) &&
    sDirSetFd0.fs.fds 3#64 == some (mkDirDesc false) &&
    sDirClose.fs.fds 3#64 == none &&
    sDirCloOpen.fs.fds 3#64 == some (mkDirDesc true) &&
    sDirCloSetFd0.fs.fds 3#64 == some (mkDirDesc false) &&
    sDirCloSetFd1.fs.fds 3#64 == some (mkDirDesc true) &&
    sDirCloClose.fs.fds 3#64 == none
  unless dirStateParityOk do
    throw (IO.userError "dumpFsDiffTrace: directory fcntl status/fd parity check failed")
  -- Standard-stream out-of-band check: `openat` on `"<stdin>"` / `"<stdout>"` / `"<stderr>"` returns `-ENOENT`
  let sOpenStdin  := step sDirCloClosedGet SYS_OPENAT (-100#64) 0x20b0#64 0#64   0#64 -- "<stdin>" -> -2 (-ENOENT)
  let sOpenStdout := step sDirCloClosedGet SYS_OPENAT (-100#64) 0x20c0#64 0#64   0#64 -- "<stdout>" -> -2 (-ENOENT)
  let sOpenStderr := step sDirCloClosedGet SYS_OPENAT (-100#64) 0x20d0#64 0#64   0#64 -- "<stderr>" -> -2 (-ENOENT)
  let s1  := step sDirCloClosedGet SYS_IOCTL 3#64    0x5401#64 0x2100#64 0#64 -- closed fd -> -9
  let s2  := step s1  SYS_CLOCK_GETTIME 1#64      0x2280#64 0#64      0#64 -- 0
  let s3  := step s2  SYS_OPENAT        (-100#64) 0x2010#64 0#64      0#64 -- missing "b" -> -2
  let s4  := step s3  SYS_OPENAT        (-100#64) 0x2000#64 0#64      0#64 -- "a" -> fd 3
  let s5  := step s4  SYS_IOCTL         3#64      0x5401#64 0x2100#64 0#64 -- open regular fd 3 -> -25
  let s6  := step s5  SYS_FSTAT         3#64      0x2200#64 0#64      0#64 -- stat fd 3
  let fstatMode := s6.mem.read32 0x2210#64
  let fstatNlink := s6.mem.read32 0x2214#64
  let fstatSize := s6.mem.read64 0x2230#64
  let fstatBlksize := s6.mem.read32 0x2238#64
  let fstatBlocks := s6.mem.read64 0x2240#64
  let s7  := step s6  SYS_PREAD64       3#64      0x2100#64 4#64      2#64 -- "CDEF" (4)
  let s8  := step s7  SYS_READ          3#64      0x2110#64 5#64      0#64 -- "ABCDE" (5)
  let s9  := step s8  SYS_READ          3#64      0x2120#64 5#64      0#64 -- "FG" (2)
  let s10 := step s9  SYS_READ          3#64      0x2130#64 5#64      0#64 -- "" (0)
  let s11 := step s10 SYS_LSEEK         3#64      (-2#64)   2#64      0#64 -- SEEK_END - 2 -> 5
  let s12 := step s11 SYS_LSEEK         3#64      (-1#64)   1#64      0#64 -- SEEK_CUR - 1 -> 4
  let s13 := step s12 SYS_LSEEK         3#64      2#64      0#64      0#64 -- SEEK_SET 2 -> 2
  let s14 := step s13 SYS_CLOSE         3#64      0#64      0#64      0#64 -- 0
  let s15 := step s14 SYS_READ          3#64      0x2100#64 1#64      0#64 -- -9
  let s16 := step s15 SYS_OPENAT        (-100#64) 0x2010#64 0x241#64  0x1a4#64 -- O_WRONLY|O_CREAT|O_TRUNC 0644 -> 3
  let s17 := step s16 SYS_WRITE         3#64      0x2180#64 4#64      0#64 -- "xyz!" -> 4
  let s18 := step s17 SYS_OPENAT        (-100#64) 0x2010#64 0xc1#64   0x1a4#64 -- O_WRONLY|O_CREAT|O_EXCL 0644 -> -17
  let s19 := step s18 SYS_FSTAT         3#64      0x2300#64 0#64      0#64 -- fstat fd 3 ("b") -> size 4
  let s20 := step s19 SYS_FCNTL         3#64      1#64      0#64      0#64 -- F_GETFD before F_SETFD -> 0
  let s21 := step s20 SYS_FCNTL         3#64      2#64      1#64      0#64 -- F_SETFD (FD_CLOEXEC) on open fd 3 -> 0
  let s21b := step s21 SYS_FCNTL        3#64      1#64      0#64      0#64 -- F_GETFD after F_SETFD(1) -> 1
  let s22 := step s21b SYS_FCNTL        9#64      2#64      1#64      0#64 -- closed fd 9 -> -9 (-EBADF)
  let s23 := step s22 SYS_OPENAT        (-100#64) 0x2030#64 0x241#64  0x1a4#64 -- "missing/x" O_CREAT 0644 -> -2 (-ENOENT)
  let s24 := step s23 SYS_OPENAT        (-100#64) 0x2050#64 0x241#64  0x1a4#64 -- "a/x" O_CREAT 0644 -> -20 (-ENOTDIR)
  let s25 := step s24 SYS_OPENAT        (-100#64) 0x2070#64 0x241#64  0x1a4#64 -- "d/sub" O_CREAT 0644 -> 4
  let s26 := step s25 SYS_OPENAT        (-100#64) 0x2090#64 0x80000#64 0#64 -- ".//d//sub" O_RDONLY|O_CLOEXEC -> 5
  -- A 0-byte write at an offset past the end leaves the file unchanged (no zero padding), and
  -- `O_TRUNC` on an existing non-empty file ("b", "xyz!") empties it.
  let s27 := step s26 SYS_LSEEK         4#64      10#64     0#64      0#64 -- SEEK_SET 10 on empty "d/sub" -> 10
  let s28 := step s27 SYS_WRITE         4#64      0x2180#64 0#64      0#64 -- write 0 bytes -> 0
  let s29 := step s28 SYS_FSTAT         4#64      0x2600#64 0#64      0#64 -- stat "d/sub" -> size 0
  let s30 := step s29 SYS_OPENAT        (-100#64) 0x2010#64 0x201#64  0#64 -- O_WRONLY|O_TRUNC "b" -> 6
  let s31 := step s30 SYS_FSTAT         6#64      0x2680#64 0#64      0#64 -- stat "b" -> size 0
  let s32 := step s31 SYS_FCNTL         5#64      1#64      0#64      0#64 -- F_GETFD after O_CLOEXEC open -> 1
  -- `FS_SAFE_MAX_FILESIZE` (`0xffffffff`) boundary: `lseek` to `FS_SAFE_MAX_FILESIZE - 1` is
  -- modeled exactly, `write` 0 bytes there (mapped and unmapped in-range) -> `0`, and `lseek` to
  -- `FS_SAFE_MAX_FILESIZE` fails closed in the model (the host kernel's answer depends on the
  -- filesystem's `s_maxbytes`, so it is not compared). `O_APPEND` + `lseek(FS_SAFE_MAX_FILESIZE - 1)`
  -- + 1-byte `write` on the empty "b" writes at EOF (`0`) and returns `1`.
  let s33 := step s32 SYS_LSEEK         4#64      0xfffffffe#64         0#64    0#64
  let s34 := step s33 SYS_WRITE         4#64      0x2180#64             0#64    0#64
  let s34u := step s34 SYS_WRITE        4#64      0x90000#64            0#64    0#64
  let s35 := step s34u SYS_LSEEK        4#64      0xffffffff#64         0#64    0#64
  unless s35.status matches .Exception _ do
    throw (IO.userError "dumpFsDiffTrace: lseek to FS_SAFE_MAX_FILESIZE must fail closed")
  let s36 := step s34u SYS_OPENAT       (-100#64) 0x2010#64             0x401#64 0#64 -- "b" O_WRONLY|O_APPEND -> 7
  let s37 := step s36 SYS_LSEEK         7#64      0xfffffffe#64         0#64    0#64
  let s38 := step s37 SYS_WRITE         7#64      0x2180#64             1#64    0#64
  let vals : List Int := [
    (s1.readReg64 .x0).toInt,  -- ioctl closed (-9)
    (s2.readReg64 .x0).toInt,  -- clock_gettime (0)
    (s3.readReg64 .x0).toInt,  -- openat missing (-2)
    (s4.readReg64 .x0).toInt,  -- openat a (3)
    (s5.readReg64 .x0).toInt,  -- ioctl regular (-25)
    (s6.readReg64 .x0).toInt,  -- fstat ret (0)
    Int.ofNat fstatMode.toNat,           -- st_mode (0x81a4 = 33188)
    Int.ofNat fstatNlink.toNat,          -- st_nlink (1)
    Int.ofNat fstatSize.toNat,           -- st_size (7)
    Int.ofNat fstatBlksize.toNat,        -- st_blksize (4096)
    Int.ofNat fstatBlocks.toNat,         -- st_blocks (1)
    (s7.readReg64 .x0).toInt,  -- pread64 (4)
    (s8.readReg64 .x0).toInt,  -- read1 (5)
    (s9.readReg64 .x0).toInt,  -- read2 (2)
    (s10.readReg64 .x0).toInt, -- read3 (0)
    (s11.readReg64 .x0).toInt, -- lseek SEEK_END - 2 (5)
    (s12.readReg64 .x0).toInt, -- lseek SEEK_CUR - 1 (4)
    (s13.readReg64 .x0).toInt, -- lseek SEEK_SET 2 (2)
    (s14.readReg64 .x0).toInt, -- close (0)
    (s15.readReg64 .x0).toInt, -- read closed (-9)
    (s16.readReg64 .x0).toInt, -- openat create (3)
    (s17.readReg64 .x0).toInt, -- write (4)
    (s18.readReg64 .x0).toInt, -- openat excl (-17)
    (s19.readReg64 .x0).toInt, -- fstat fd 3 (0)
    Int.ofNat (s19.mem.read64 0x2330#64).toNat, -- fstat fd 3 size (4)
    (s20.readReg64 .x0).toInt, -- fcntl F_GETFD before F_SETFD (0)
    (s21.readReg64 .x0).toInt, -- fcntl F_SETFD (0)
    (s21b.readReg64 .x0).toInt, -- fcntl F_GETFD after F_SETFD (1)
    (s22.readReg64 .x0).toInt, -- fcntl closed fd (-9)
    (s23.readReg64 .x0).toInt, -- openat missing/x O_CREAT (-2)
    (s24.readReg64 .x0).toInt, -- openat a/x O_CREAT (-20)
    (s25.readReg64 .x0).toInt, -- openat d/sub O_CREAT (4)
    (s26.readReg64 .x0).toInt, -- openat .//d//sub O_RDONLY|O_CLOEXEC (5)
    (s27.readReg64 .x0).toInt, -- lseek past end (10)
    (s28.readReg64 .x0).toInt, -- write 0 bytes (0)
    (s29.readReg64 .x0).toInt, -- fstat d/sub (0)
    Int.ofNat (s29.mem.read64 0x2630#64).toNat, -- fstat d/sub size (0: no zero padding)
    (s30.readReg64 .x0).toInt, -- openat O_TRUNC existing b (6)
    (s31.readReg64 .x0).toInt, -- fstat b (0)
    Int.ofNat (s31.mem.read64 0x26b0#64).toNat, -- fstat b size (0: truncated)
    (s32.readReg64 .x0).toInt, -- fcntl F_GETFD after O_CLOEXEC open (1)
    (sDirOpen.readReg64 .x0).toInt,  -- openat dir "d" (3)
    (sDirStat.readReg64 .x0).toInt,  -- fstat dir "d" ret (0)
    Int.ofNat dirMode.toNat,         -- dir st_mode (0x41ed = 16877)
    Int.ofNat dirNlink.toNat,        -- dir st_nlink (2)
    Int.ofNat dirBlksize.toNat,      -- dir st_blksize (4096)
    (sDirRead.readReg64 .x0).toInt,       -- read dir fd (-21 = -EISDIR)
    (sDirReadUnm.readReg64 .x0).toInt,    -- read dir fd unmapped in-range (-21 = -EISDIR)
    (sDirReadEfault.readReg64 .x0).toInt, -- read dir fd count=2^63 (-14 = -EFAULT)
    (sDirWrite.readReg64 .x0).toInt,      -- write dir fd (-9 = -EBADF)
    (sDirGetFd0.readReg64 .x0).toInt,     -- fcntl F_GETFD on O_RDONLY dir fd (0)
    (sDirSetFd1.readReg64 .x0).toInt,     -- fcntl F_SETFD(FD_CLOEXEC) on dir fd (0)
    (sDirGetFd1.readReg64 .x0).toInt,     -- fcntl F_GETFD after F_SETFD(1) on dir fd (1)
    (sDirSetFd0.readReg64 .x0).toInt,     -- fcntl F_SETFD(0) on dir fd (0)
    (sDirGetFd2.readReg64 .x0).toInt,     -- fcntl F_GETFD after F_SETFD(0) on dir fd (0)
    (sDirClose.readReg64 .x0).toInt,      -- close dir fd (0)
    (sDirCloOpen.readReg64 .x0).toInt,    -- openat dir "d" O_RDONLY|O_CLOEXEC (3)
    (sDirCloGetFd0.readReg64 .x0).toInt,  -- fcntl F_GETFD after O_CLOEXEC dir open (1)
    (sDirCloSetFd0.readReg64 .x0).toInt,  -- fcntl F_SETFD(0) on O_CLOEXEC dir fd (0)
    (sDirCloGetFd1.readReg64 .x0).toInt,  -- fcntl F_GETFD after F_SETFD(0) (0)
    (sDirCloSetFd1.readReg64 .x0).toInt,  -- fcntl F_SETFD(FD_CLOEXEC) on dir fd (0)
    (sDirCloGetFd2.readReg64 .x0).toInt,  -- fcntl F_GETFD after F_SETFD(1) (1)
    (sDirCloClose.readReg64 .x0).toInt,   -- close O_CLOEXEC dir fd (0)
    (sDirCloClosedGet.readReg64 .x0).toInt, -- fcntl F_GETFD on closed dir fd (-9 = -EBADF)
    (sOpenStdin.readReg64 .x0).toInt,     -- openat "<stdin>" (-2 = -ENOENT)
    (sOpenStdout.readReg64 .x0).toInt,    -- openat "<stdout>" (-2 = -ENOENT)
    (sOpenStderr.readReg64 .x0).toInt,    -- openat "<stderr>" (-2 = -ENOENT)
    (s33.readReg64 .x0).toInt,  -- lseek FS_SAFE_MAX_FILESIZE - 1 (0xfffffffe)
    (s34.readReg64 .x0).toInt,  -- write 0 bytes at FS_SAFE_MAX_FILESIZE - 1 (0)
    (s34u.readReg64 .x0).toInt, -- write 0 bytes (unmapped in-range buf) at FS_SAFE_MAX_FILESIZE - 1 (0)
    (s36.readReg64 .x0).toInt,  -- openat "b" O_WRONLY|O_APPEND (7)
    (s37.readReg64 .x0).toInt,  -- lseek O_APPEND fd to FS_SAFE_MAX_FILESIZE - 1 (0xfffffffe)
    (s38.readReg64 .x0).toInt   -- write 1 byte on O_APPEND fd: writes at EOF (1)
  ]
  IO.println (String.intercalate "," (vals.map toString))

/-- Execute an 11-step guard-page memory syscall trace directly via `execSyscallDefault` and emit 11
    comma-separated results for differential testing against the host Linux kernel in
    `tools/run-trusted-tests/src/fs_linux_diff_tests.rs` (`mmap_guard_trace_matches_linux_kernel`).
    Addresses are reported relative to the base `B` of a three-page read/write mapping so the
    model (`B = 0x50000`) and the host (`B` chosen by the kernel) can be compared:
    1. pages `B`, `B + 0x1000`, `B + 0x2000` are mapped read/write and hold `0x41`, `0x42`, `0x43`;
    2. `mmap(B + 0x1000, 0x1000, PROT_NONE, MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED, -1, 0)` -> `0x1000`
       (relative);
    3. `write(fd, B + 0x1000, 1)` from the `PROT_NONE` page to a regular file -> `-EFAULT` (`-14`);
    4. `mprotect(B + 0x1000, 0x1000, PROT_READ|PROT_WRITE)` -> `0`, then the page reads `0` (the
       fixed mapping replaced it with zero-filled memory) and its neighbors still read `0x41`,
       `0x43`;
    5. after storing `0x55` at `B + 0x1000`, a second `MAP_FIXED` `PROT_NONE` mapping -> `0x1000`,
       then `mprotect` RW -> `0` and the page reads `0` again;
    6. `mmap(..., len = 0, ..., MAP_FIXED, ...)` -> `-EINVAL` (`-22`), `munmap(B, 0x3000)` -> `0`. -/
def dumpMmapDiffTrace : IO Unit := do
  let base : BitVec 64 := 0x50000#64
  let mem := ((((Mem.empty.mapZero base 0x3000).write8 base 0x41#8).write8 (base + 0x1000#64) 0x42#8).write8
    (base + 0x2000#64) 0x43#8)
  let fs0 := ({} : FsState).setFile "/out" (some (.file []))
  let outIno := (fs0.tree.lookupName (normalizePath "/out")).getD 0
  let fs := fs0.setFd 3#64 (some { ino := outIno, accMode := .wronly })
  let s0 : State := { mem, os := { fs } }
  let step (s : State) (nr x0 x1 x2 x3 : BitVec 64) : State :=
    execSyscallDefault ((((((s.writeReg64 .x8 nr).writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64 .x2 x2).writeReg64
      .x3 x3).writeReg64 .x4 (-1#64) |>.writeReg64 .x5 0#64)
  let s1 := step s0 SYS_MMAP (base + 0x1000#64) 0x1000#64 0#64 0x32#64     -- MAP_FIXED PROT_NONE -> B + 0x1000
  let s2 := step s1 SYS_WRITE 3#64 (base + 0x1000#64) 1#64 0#64            -- write from PROT_NONE -> -14
  let s3 := step s2 SYS_MPROTECT (base + 0x1000#64) 0x1000#64 3#64 0#64    -- RW -> 0
  let s4 := { s3 with mem := s3.mem.write8 (base + 0x1000#64) 0x55#8 }
  let s5 := step s4 SYS_MMAP (base + 0x1000#64) 0x1000#64 0#64 0x32#64     -- MAP_FIXED again -> B + 0x1000
  let s6 := step s5 SYS_MPROTECT (base + 0x1000#64) 0x1000#64 3#64 0#64    -- RW -> 0
  let s7 := step s6 SYS_MMAP (base + 0x1000#64) 0#64 0#64 0x32#64          -- len 0 -> -22
  let s8 := step s7 SYS_MUNMAP base 0x3000#64 0#64 0#64                    -- 0
  let rel (v : BitVec 64) : Int := (v - base).toInt
  let vals : List Int := [
    rel (s1.readReg64 .x0),                          -- mmap fixed (0x1000 = 4096)
    (s2.readReg64 .x0).toInt,                        -- write from PROT_NONE (-14)
    (s3.readReg64 .x0).toInt,                        -- mprotect RW (0)
    (s3.mem.read8 (base + 0x1000#64)).toNat,         -- guard page byte after mprotect (0)
    (s3.mem.read8 base).toNat,                       -- lower neighbour (0x41 = 65)
    (s3.mem.read8 (base + 0x2000#64)).toNat,         -- upper neighbour (0x43 = 67)
    rel (s5.readReg64 .x0),                          -- second mmap fixed (4096)
    (s6.readReg64 .x0).toInt,                        -- mprotect RW (0)
    (s6.mem.read8 (base + 0x1000#64)).toNat,         -- replaced page byte (0)
    (s7.readReg64 .x0).toInt,                        -- mmap len 0 (-22)
    (s8.readReg64 .x0).toInt                         -- munmap (0)
  ]
  IO.println (String.intercalate "," (vals.map toString))

/-- Execute `MAP_STACK` `mmap` and `sigaltstack` (`SYS_SIGALTSTACK = 132`) edge cases through
    `Arm64.execSyscallDefault` and print comma-separated `Int` outcomes for differential comparison
    against the host Linux kernel (`fs_linux_diff_tests::sigaltstack_and_map_stack_trace_matches_linux_kernel`). -/
def dumpSigaltstackDiffTrace : IO Unit := do
  let sInit : State := { sp := 0x7fff_0000#64, os := { physMemAvail := 2 ^ 30 } }
  let call6 (s : State) (nr x0 x1 x2 x3 x4 x5 : BitVec 64) : State :=
    execSyscallDefault (((((((s.writeReg64 .x8 nr).writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64 .x2 x2).writeReg64
      .x3 x3).writeReg64 .x4 x4).writeReg64 .x5 x5)
  let sMap := call6 sInit SYS_MMAP 0#64 0x4000#64 3#64 MMAP_FLAGS_PRIVATE_ANON_STACK (-1#64) 0#64
  let base := sMap.readReg64 .x0
  let guardVa := base + 0x1000#64
  let altSp := base + 0x2000#64
  let uss := base
  let uoss := base + 0x40#64
  let writeStackT (m : Memory) (addr sp : BitVec 64) (fl pad : BitVec 32) (sz : BitVec 64) : Memory :=
    m.writeBytes addr (leBytes64 sp ++ leBytes32 fl ++ leBytes32 pad ++ leBytes64 sz)
  let fillFF (m : Memory) (addr : BitVec 64) : Memory :=
    m.writeBytes addr (List.replicate 24 0xff#8)
  -- 1. Convert `guardVa` page to `PROT_NONE` for deterministic `-EFAULT` checks
  let sProt := call6 sMap SYS_MPROTECT guardVa 0x1000#64 0#64 0#64 0#64 0#64
  -- 2. Initial disabled query (`uss = 0, uoss != 0`)
  let sQ0 := call6 { sProt with mem := fillFF sProt.mem uoss } SYS_SIGALTSTACK 0#64 uoss 0#64 0#64 0#64 0#64
  -- 3. `ss_size = 1024 < MINSIGSTKSZ` -> `-ENOMEM` (`uoss` untouched)
  let mSmall := fillFF (writeStackT sQ0.mem uss altSp 0#32 0#32 1024#64) uoss
  let sSmall := call6 { sQ0 with mem := mSmall } SYS_SIGALTSTACK uss uoss 0#64 0#64 0#64 0#64
  -- 4. Install `{ sp := altSp, flags := 0, pad := 0xdeadbeef, size := 0x2000 }`
  let mInst := fillFF (writeStackT sSmall.mem uss altSp 0#32 0xdeadbeef#32 0x2000#64) uoss
  let sInst := call6 { sSmall with mem := mInst } SYS_SIGALTSTACK uss uoss 0#64 0#64 0#64 0#64
  -- 5. Query active (`uss = 0`)
  let sQAct := call6 { sInst with mem := fillFF sInst.mem uoss } SYS_SIGALTSTACK 0#64 uoss 0#64 0#64 0#64 0#64
  -- 6. Install `SS_AUTODISARM` (`0x80000000`) + query
  let sAuto := call6 { sQAct with mem := writeStackT sQAct.mem uss altSp SS_AUTODISARM 0#32 0x2000#64 }
    SYS_SIGALTSTACK uss 0#64 0#64 0#64 0#64 0#64
  let sQAuto := call6 sAuto SYS_SIGALTSTACK 0#64 uoss 0#64 0#64 0#64 0#64
  -- 7. Disable with `SS_AUTODISARM | SS_DISABLE` and non-zero `size = 16` + query
  let sAutoDis := call6 { sQAuto with mem := writeStackT sQAuto.mem uss altSp (SS_AUTODISARM ||| SS_DISABLE) 0#32 16#64 }
    SYS_SIGALTSTACK uss 0#64 0#64 0#64 0#64 0#64
  let sQAutoDis := call6 sAutoDis SYS_SIGALTSTACK 0#64 uoss 0#64 0#64 0#64 0#64
  -- 8. Disable with `SS_DISABLE` and non-zero `size = 0x41000` + query
  let sDis := call6 { sQAutoDis with mem := writeStackT sQAutoDis.mem uss altSp SS_DISABLE 0#32 0x41000#64 }
    SYS_SIGALTSTACK uss 0#64 0#64 0#64 0#64 0#64
  let sQDis := call6 sDis SYS_SIGALTSTACK 0#64 uoss 0#64 0#64 0#64 0#64
  -- 9. Invalid flags (`4` and `3 = SS_ONSTACK | SS_DISABLE`)
  let sBad4 := call6 { sQDis with mem := writeStackT sQDis.mem uss altSp 4#32 0#32 0x2000#64 }
    SYS_SIGALTSTACK uss 0#64 0#64 0#64 0#64 0#64
  let sBad3 := call6 { sQDis with mem := writeStackT sQDis.mem uss altSp 3#32 0#32 0x2000#64 }
    SYS_SIGALTSTACK uss 0#64 0#64 0#64 0#64 0#64
  -- 10. `PROT_NONE` `uss = guardVa` -> `-EFAULT`
  let sEfUss := call6 sQDis SYS_SIGALTSTACK guardVa 0#64 0#64 0#64 0#64 0#64
  -- 11. Post-commit `uoss = guardVa` (`PROT_NONE`) `-EFAULT` ordering check + query
  let sEfUoss := call6 { sQDis with mem := writeStackT sQDis.mem uss altSp 0#32 0#32 0x2000#64 }
    SYS_SIGALTSTACK uss guardVa 0#64 0#64 0#64 0#64
  let sQAfterEf := call6 sEfUoss SYS_SIGALTSTACK 0#64 uoss 0#64 0#64 0#64 0#64
  -- 12. `munmap(base, 0x4000)` -> `0`
  let sUnmap := call6 sQAfterEf SYS_MUNMAP base 0x4000#64 0#64 0#64 0#64 0#64
  let rel (v : BitVec 64) : Int := (v - base).toInt
  let u (n : Nat) : Int := Int.ofNat n
  let vals : List Int := [
    (sProt.readReg64 .x0).toInt,
    (sQ0.readReg64 .x0).toInt,
    u (sQ0.mem.read64 uoss).toNat,
    u (sQ0.mem.read32 (uoss + 8#64)).toNat,
    u (sQ0.mem.read32 (uoss + 12#64)).toNat,
    u (sQ0.mem.read64 (uoss + 16#64)).toNat,
    (sSmall.readReg64 .x0).toInt,
    u (sSmall.mem.read8 uoss).toNat,
    (sInst.readReg64 .x0).toInt,
    u (sInst.mem.read32 (uoss + 8#64)).toNat,
    u (sInst.mem.read32 (uoss + 12#64)).toNat,
    (sQAct.readReg64 .x0).toInt,
    rel (sQAct.mem.read64 uoss),
    u (sQAct.mem.read32 (uoss + 8#64)).toNat,
    u (sQAct.mem.read32 (uoss + 12#64)).toNat,
    u (sQAct.mem.read64 (uoss + 16#64)).toNat,
    (sAuto.readReg64 .x0).toInt,
    (sQAuto.readReg64 .x0).toInt,
    u (sQAuto.mem.read32 (uoss + 8#64)).toNat,
    (sAutoDis.readReg64 .x0).toInt,
    (sQAutoDis.readReg64 .x0).toInt,
    u (sQAutoDis.mem.read64 uoss).toNat,
    u (sQAutoDis.mem.read32 (uoss + 8#64)).toNat,
    u (sQAutoDis.mem.read64 (uoss + 16#64)).toNat,
    (sDis.readReg64 .x0).toInt,
    u (sQDis.mem.read64 uoss).toNat,
    u (sQDis.mem.read32 (uoss + 8#64)).toNat,
    u (sQDis.mem.read64 (uoss + 16#64)).toNat,
    (sBad4.readReg64 .x0).toInt,
    (sBad3.readReg64 .x0).toInt,
    (sEfUss.readReg64 .x0).toInt,
    (sEfUoss.readReg64 .x0).toInt,
    rel (sQAfterEf.mem.read64 uoss),
    u (sQAfterEf.mem.read32 (uoss + 8#64)).toNat,
    u (sQAfterEf.mem.read64 (uoss + 16#64)).toNat,
    (sUnmap.readReg64 .x0).toInt
  ]
  IO.println (String.intercalate "," (vals.map toString))

/-- Execute `madvise` (`SYS_MADVISE = 233`) validation-order and fork-advice probes over both
    anonymous (`MAP_PRIVATE | MAP_ANONYMOUS`) and file-backed (`Snapshot.Region` with
    `nonAnonLen = 4096`) pages through `Arm64.execSyscallDefault` and print comma-separated `Int`
    outcomes for differential comparison against the live host Linux kernel
    (`fs_linux_diff_tests::madvise_wipeonfork_and_einval_trace_matches_linux_kernel`). -/
def dumpMadviseDiffTrace : IO Unit := do
  let dataSeg : Snapshot.Region :=
    { start := 0x20000#64
      perm := Perm.rw
      bytes := 0x42#8 :: List.replicate 4095 0#8 ++ (0x55#8 :: List.replicate 4095 0#8)
      nonAnonLen := 4096 }
  let textSeg : Snapshot.Region :=
    { start := 0x10000#64, perm := Perm.rx, bytes := List.replicate 4096 0#8, nonAnonLen := 4096 }
  let img : Process.ElfImage :=
    { entry := 0x10000#64
      phdrVaddr := 0x10040#64
      phent := 56
      phnum := 2
      segments := [textSeg, dataSeg]
      brkStart := 0x22000#64 }
  let inputs : Process.ProcessInputs :=
    { argv := [[0x74#8]]
      init := { stackTop := 0x400000#64, stackSize := 4 * 4096, physMemAvail := 2 ^ 30 } }
  let sInit ← match img.loadState inputs with
    | .ok s => pure s
    | .error e => throw (IO.userError s!"dumpMadviseDiffTrace: loadState failed: {e}")
  let call3 (s : State) (nr x0 x1 x2 : BitVec 64) : State :=
    execSyscallDefault ((((s.writeReg64 .x8 nr).writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64 .x2 x2)
  let fileVa : BitVec 64 := 0x20000#64
  let anonVa : BitVec 64 := 0x21000#64
  let unmapVa : BitVec 64 := 0x90000#64
  -- 1. Upfront `!madvise_behavior_valid` (`-1`, `W2` 32-bit truncation, `5`, `99`, `104`) before range/VMA checks
  let sNeg1        := call3 sInit SYS_MADVISE anonVa 4096#64 (-1#64)
  let sNeg1Upper   := call3 sInit SYS_MADVISE anonVa 4096#64 0x1234_5678_ffff_ffff#64
  let sNeg1Unalign := call3 sInit SYS_MADVISE (anonVa + 1#64) 4096#64 (-1#64)
  let sNeg1Len0    := call3 sInit SYS_MADVISE anonVa 0#64 (-1#64)
  let sNeg1Unmap   := call3 sInit SYS_MADVISE unmapVa 4096#64 (-1#64)
  let sAdv5        := call3 sInit SYS_MADVISE anonVa 4096#64 5#64
  let sAdv99       := call3 sInit SYS_MADVISE anonVa 4096#64 99#64
  let sAdv104      := call3 sInit SYS_MADVISE anonVa 4096#64 104#64
  -- 2. Contrast with valid `MADV_NORMAL` (`0`) on `len = 0` (`0`) and unmapped (`-ENOMEM` = `-12`)
  let sNormLen0    := call3 sInit SYS_MADVISE anonVa 0#64 MADV_NORMAL
  let sNormUnmap   := call3 sInit SYS_MADVISE unmapVa 4096#64 MADV_NORMAL
  -- 3. `MADV_WIPEONFORK` (`18`) and `MADV_KEEPONFORK` (`19`) on anonymous vs file-backed pages
  let sAnonWipe    := call3 sInit SYS_MADVISE anonVa 4096#64 MADV_WIPEONFORK
  let sAnonWipeW2  := call3 sAnonWipe SYS_MADVISE anonVa 4096#64 0xdead_beef_0000_0012#64
  let sAnonKeep    := call3 sAnonWipeW2 SYS_MADVISE anonVa 4096#64 MADV_KEEPONFORK
  let sFileWipe    := call3 sAnonKeep SYS_MADVISE fileVa 4096#64 MADV_WIPEONFORK
  let sMixedWipe   := call3 sFileWipe SYS_MADVISE fileVa 8192#64 MADV_WIPEONFORK
  let sFileKeep    := call3 sMixedWipe SYS_MADVISE fileVa 4096#64 MADV_KEEPONFORK
  let vals : List Int := [
    (sNeg1.readReg64 .x0).toInt,
    (sNeg1Upper.readReg64 .x0).toInt,
    (sNeg1Unalign.readReg64 .x0).toInt,
    (sNeg1Len0.readReg64 .x0).toInt,
    (sNeg1Unmap.readReg64 .x0).toInt,
    (sAdv5.readReg64 .x0).toInt,
    (sAdv99.readReg64 .x0).toInt,
    (sAdv104.readReg64 .x0).toInt,
    (sNormLen0.readReg64 .x0).toInt,
    (sNormUnmap.readReg64 .x0).toInt,
    (sAnonWipe.readReg64 .x0).toInt,
    (sAnonWipeW2.readReg64 .x0).toInt,
    (sAnonKeep.readReg64 .x0).toInt,
    Int.ofNat (sAnonKeep.mem.read8 anonVa).toNat,
    (sFileWipe.readReg64 .x0).toInt,
    (sMixedWipe.readReg64 .x0).toInt,
    (sFileKeep.readReg64 .x0).toInt,
    Int.ofNat (sFileKeep.mem.read8 fileVa).toNat
  ]
  IO.println (String.intercalate "," (vals.map toString))

def writeOpenHow (m : Memory) (addr flags mode resolve : BitVec 64) : Memory :=
  m.writeBytes addr (leBytes64 flags ++ leBytes64 mode ++ leBytes64 resolve)

def countDirents64 (m : Memory) (base : BitVec 64) (totalLen : Nat) : Nat :=
  let rec go (fuel off acc : Nat) : Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if off ≥ totalLen then acc
      else
        let reclen := (m.read16 (base + BitVec.ofNat 64 (off + 16))).toNat
        if reclen == 0 then acc
        else go fuel' (off + reclen) (acc + 1)
  go totalLen 0 0

def okFdVal (r : BitVec 64) : Int :=
  if r.slt 0#64 then r.toInt else 1

/-- Execute a 24-step extended VFS syscall differential trace (`openat2`, `statx`, `getdents64`,
    `pwrite64`, `pread64`, `ftruncate`, `fallocate`, `fsync`, `mkdirat`, `unlinkat`, `symlinkat`,
    `readlinkat`, `renameat2`, `fchmod`, `fchmodat`, `utimensat`) directly via
    `Arm64.execSyscallDefault` and emit comma-separated `Int` outcomes for live-kernel comparison.
    Precondition on host Linux: empty temporary working directory with `umask(0o022)`. Successful
    fd-allocating syscalls (`openat2`) are reported as `1` (exact negative errno on error), raw
    host inode numbers are never printed (checking `stx_ino != 0` and
    `ino_after_rename == ino_before_rename` as `0`/`1` flags instead), and `stx_mask` is masked
    with `STATX_BASIC_STATS`. -/
def dumpFsExtDiffTrace : IO Unit := do
  let cstr (str : String) : List (BitVec 8) :=
    (str.toList.map fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]
  let pF1       : BitVec 64 := 0x2000#64
  let pEsc      : BitVec 64 := 0x2020#64
  let pEmpty    : BitVec 64 := 0x2040#64
  let pDirA     : BitVec 64 := 0x2050#64
  let pDirACh   : BitVec 64 := 0x2070#64
  let pSym      : BitVec 64 := 0x2090#64
  let pDot      : BitVec 64 := 0x20b0#64
  let pF1Ren    : BitVec 64 := 0x20c0#64
  let pDirB     : BitVec 64 := 0x20e0#64
  let pDirBSub  : BitVec 64 := 0x2100#64
  let pRoF      : BitVec 64 := 0x2120#64
  let pMissing  : BitVec 64 := 0x2140#64
  let helloPtr  : BitVec 64 := 0x2180#64  -- "HELLO!"
  let zPtr      : BitVec 64 := 0x2190#64  -- "Z"
  let readBuf   : BitVec 64 := 0x2200#64
  let linkBuf   : BitVec 64 := 0x2280#64
  let howBuf    : BitVec 64 := 0x2300#64
  let tsBuf     : BitVec 64 := 0x2380#64
  let stxBuf    : BitVec 64 := 0x2400#64  -- 256 bytes
  let dentBuf   : BitVec 64 := 0x3000#64  -- 4096 bytes
  let mem0 := (Mem.empty.mapZero 0x2000#64 0x2000)
    |>.writeBytes pF1      (cstr "f1")
    |>.writeBytes pEsc     (cstr "../escape")
    |>.writeBytes pEmpty   (cstr "")
    |>.writeBytes pDirA    (cstr "dir_a")
    |>.writeBytes pDirACh  (cstr "dir_a/child")
    |>.writeBytes pSym     (cstr "sym")
    |>.writeBytes pDot     (cstr ".")
    |>.writeBytes pF1Ren   (cstr "f1_ren")
    |>.writeBytes pDirB    (cstr "dir_b")
    |>.writeBytes pDirBSub (cstr "dir_b/sub")
    |>.writeBytes pRoF     (cstr "ro_f")
    |>.writeBytes pMissing (cstr "no_such_file")
    |>.writeBytes helloPtr [0x48#8, 0x45#8, 0x4c#8, 0x4c#8, 0x4f#8, 0x21#8]
    |>.writeBytes zPtr     [0x5a#8]
  let fs0 := Process.initFsState {}
  let s0 : State := { mem := mem0, os := { fs := fs0 } }
  let call6 (s : State) (nr x0 x1 x2 x3 x4 x5 : BitVec 64) : State :=
    execSyscallDefault (((((((s.writeReg64 .x8 nr).writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64
      .x2 x2).writeReg64 .x3 x3).writeReg64 .x4 x4).writeReg64 .x5 x5)
  let atFdcwd : BitVec 64 := AT_FDCWD_W32.signExtend 64
  let oCreat64 : BitVec 64 := O_CREAT_W32.zeroExtend 64
  let oExcl64  : BitVec 64 := O_EXCL_W32.zeroExtend 64
  let oDir64   : BitVec 64 := O_DIRECTORY_W32.zeroExtend 64
  let oNof64   : BitVec 64 := O_NOFOLLOW_W32.zeroExtend 64
  let oPath64  : BitVec 64 := O_PATH_W32.zeroExtend 64
  let atEmpty64 : BitVec 64 := AT_EMPTY_PATH_W32.zeroExtend 64
  let atRmdir64 : BitVec 64 := AT_REMOVEDIR_W32.zeroExtend 64
  let stxMask64 : BitVec 64 := STATX_BASIC_STATS.zeroExtend 64
  -- Step 1: `openat2` bad `usize = 16 < 24` -> `-EINVAL`
  let s1 := call6 { s0 with mem := writeOpenHow s0.mem howBuf (2#64 ||| oCreat64 ||| oExcl64) 0o666#64 RESOLVE_BENEATH }
    SYS_OPENAT2 atFdcwd pF1 howBuf 16#64 0#64 0#64
  -- Step 2: `openat2` create `"f1"` (`O_RDWR|O_CREAT|O_EXCL`, `0o666` masked by `umask 0o022` -> `0o644`, `RESOLVE_BENEATH`)
  let s2 := call6 s1 SYS_OPENAT2 atFdcwd pF1 howBuf 24#64 0#64 0#64
  let fd1 := s2.readReg64 .x0
  -- Step 3: `openat2` `RESOLVE_BENEATH` escape `"../escape"` -> `-EXDEV`
  let s3 := call6 { s2 with mem := writeOpenHow s2.mem howBuf 0#64 0#64 RESOLVE_BENEATH }
    SYS_OPENAT2 atFdcwd pEsc howBuf 24#64 0#64 0#64
  -- Step 4: `fallocate(fd1, 0, 0, 0)` -> `-EINVAL`
  let s4 := call6 s3 SYS_FALLOCATE fd1 0#64 0#64 0#64 0#64 0#64
  -- Step 5: `fallocate(fd1, 0, 0, 4096)` -> `0`
  let s5 := call6 s4 SYS_FALLOCATE fd1 0#64 0#64 4096#64 0#64 0#64
  -- Step 6: `pwrite64(fd1, "HELLO!", 6, -1)` -> `-EINVAL`
  let s6 := call6 s5 SYS_PWRITE64 fd1 helloPtr 6#64 (-1#64) 0#64 0#64
  -- Step 7: `pwrite64(fd1, "HELLO!", 6, 4)` -> `6`, `lseek(fd1, 0, SEEK_CUR)` -> `0`, `pread64(fd1, readBuf, 6, 4)` -> `6`
  let s7a := call6 s6  SYS_PWRITE64 fd1 helloPtr 6#64 4#64 0#64 0#64
  let s7b := call6 s7a SYS_LSEEK    fd1 0#64 1#64 0#64 0#64 0#64
  let s7c := call6 s7b SYS_PREAD64  fd1 readBuf 6#64 4#64 0#64 0#64
  let p7First := s7c.mem.read8 readBuf
  let p7Last  := s7c.mem.read8 (readBuf + 5#64)
  -- Step 8: `fsync(fd1)` -> `0`
  let s8 := call6 s7c SYS_FSYNC fd1 0#64 0#64 0#64 0#64 0#64
  -- Step 9: `statx(fd1, "", AT_EMPTY_PATH, STATX_BASIC_STATS, stxBuf)` -> linked file metadata
  let s9 := call6 s8 SYS_STATX fd1 pEmpty atEmpty64 stxMask64 stxBuf 0#64
  let stx9Mask   := s9.mem.read32 stxBuf &&& STATX_BASIC_STATS
  let stx9Nlink  := s9.mem.read32 (stxBuf + 0x10#64)
  let stx9Mode   := s9.mem.read16 (stxBuf + 0x1c#64)
  let stx9Ino    := s9.mem.read64 (stxBuf + 0x20#64)
  let stx9Size   := s9.mem.read64 (stxBuf + 0x28#64)
  let stx9Blocks := s9.mem.read64 (stxBuf + 0x30#64)
  -- Step 10: `fchmod(fd1, 0o600)` -> `0`, verify via `statx`
  let s10a := call6 s9   SYS_FCHMOD fd1 0o600#64 0#64 0#64 0#64 0#64
  let s10b := call6 s10a SYS_STATX  fd1 pEmpty atEmpty64 stxMask64 stxBuf 0#64
  let stx10Mode := s10b.mem.read16 (stxBuf + 0x1c#64)
  -- Step 11: `fchmodat(AT_FDCWD, "f1", 0o640, 0xdeadbeef)` (garbage `X3` ignored) -> `0`, verify via `statx`
  let s11a := call6 s10b SYS_FCHMODAT atFdcwd pF1 0o640#64 0xdeadbeef#64 0#64 0#64
  let s11b := call6 s11a SYS_STATX    atFdcwd pF1 0#64 stxMask64 stxBuf 0#64
  let stx11Mode := s11b.mem.read16 (stxBuf + 0x1c#64)
  -- Step 12: `mkdirat(AT_FDCWD, "dir_a", 0o777)` -> `0`, `statx("dir_a")` (`stx_mode = 0o40755`, `stx_nlink = 2`)
  let s12a := call6 s11b SYS_MKDIRAT atFdcwd pDirA 0o777#64 0#64 0#64 0#64
  let s12b := call6 s12a SYS_STATX   atFdcwd pDirA 0#64 stxMask64 stxBuf 0#64
  let stx12Mode  := s12b.mem.read16 (stxBuf + 0x1c#64)
  let stx12Nlink := s12b.mem.read32 (stxBuf + 0x10#64)
  -- Step 13: `mkdirat("dir_a/child", 0o755)` -> `0`, duplicate `mkdirat("dir_a", 0o755)` -> `-EEXIST`
  let s13a := call6 s12b SYS_MKDIRAT atFdcwd pDirACh 0o755#64 0#64 0#64 0#64
  let s13b := call6 s13a SYS_MKDIRAT atFdcwd pDirA   0o755#64 0#64 0#64 0#64
  -- Step 14: `unlinkat` (`-EISDIR`, `-ENOTEMPTY`, `AT_REMOVEDIR` on empty child dir -> `0`)
  let s14a := call6 s13b SYS_UNLINKAT atFdcwd pDirA   0#64      0#64 0#64 0#64
  let s14b := call6 s14a SYS_UNLINKAT atFdcwd pDirA   atRmdir64 0#64 0#64 0#64
  let s14c := call6 s14b SYS_UNLINKAT atFdcwd pDirACh atRmdir64 0#64 0#64 0#64
  -- Step 15: `symlinkat("f1", AT_FDCWD, "sym")` -> `0`, duplicate -> `-EEXIST`
  let s15a := call6 s14c SYS_SYMLINKAT pF1 atFdcwd pSym 0#64 0#64 0#64
  let s15b := call6 s15a SYS_SYMLINKAT pF1 atFdcwd pSym 0#64 0#64 0#64
  -- Step 16: `readlinkat` concrete `"sym"` (`2`, `"f1"`), truncated `bufsiz=1` (`1`, `'f'`), non-symlink `-EINVAL`, `bufsiz=0/-1` `-EINVAL`
  let s16a := call6 s15b SYS_READLINKAT atFdcwd pSym linkBuf 16#64 0#64 0#64
  let rlB0 := s16a.mem.read8 linkBuf
  let rlB1 := s16a.mem.read8 (linkBuf + 1#64)
  let s16b := call6 s16a SYS_READLINKAT atFdcwd pSym (linkBuf + 16#64) 1#64 0#64 0#64
  let rlT0 := s16b.mem.read8 (linkBuf + 16#64)
  let s16c := call6 s16b SYS_READLINKAT atFdcwd pF1  linkBuf 16#64 0#64 0#64
  let s16d := call6 s16c SYS_READLINKAT atFdcwd pSym linkBuf 0#64  0#64 0#64
  let s16e := call6 s16d SYS_READLINKAT atFdcwd pSym linkBuf (-1#64) 0#64 0#64
  -- Step 17: `openat2("sym", O_RDONLY, RESOLVE_NO_SYMLINKS)` -> `-ELOOP`
  let s17 := call6 { s16e with mem := writeOpenHow s16e.mem howBuf 0#64 0#64 RESOLVE_NO_SYMLINKS }
    SYS_OPENAT2 atFdcwd pSym howBuf 24#64 0#64 0#64
  -- Step 18: `openat2("sym", O_PATH | O_NOFOLLOW)` -> `.oPath` fd, `statx` symlink, `fsync` -> `-EBADF`, `close` -> `0`
  let s18a := call6 { s17 with mem := writeOpenHow s17.mem howBuf (oPath64 ||| oNof64) 0#64 0#64 }
    SYS_OPENAT2 atFdcwd pSym howBuf 24#64 0#64 0#64
  let symFd := s18a.readReg64 .x0
  let s18b := call6 s18a SYS_STATX symFd pEmpty atEmpty64 stxMask64 stxBuf 0#64
  let stx18Mode  := s18b.mem.read16 (stxBuf + 0x1c#64)
  let stx18Nlink := s18b.mem.read32 (stxBuf + 0x10#64)
  let stx18Size  := s18b.mem.read64 (stxBuf + 0x28#64)
  let s18c := call6 s18b SYS_FSYNC symFd 0#64 0#64 0#64 0#64 0#64
  let s18d := call6 s18c SYS_CLOSE symFd 0#64 0#64 0#64 0#64 0#64
  -- Step 19: `openat2(".", O_RDONLY | O_DIRECTORY, RESOLVE_BENEATH)` -> `dirFd`, `fsync(dirFd)` -> `0`
  let s19a := call6 { s18d with mem := writeOpenHow s18d.mem howBuf oDir64 0#64 RESOLVE_BENEATH }
    SYS_OPENAT2 atFdcwd pDot howBuf 24#64 0#64 0#64
  let dirFd := s19a.readReg64 .x0
  let s19b := call6 s19a SYS_FSYNC dirFd 0#64 0#64 0#64 0#64 0#64
  -- Step 20: `getdents64` small-buf `-EINVAL`, full read (`128` bytes, `5` entries), EOF (`0`), `lseek(0, SEEK_SET)` rewind, re-read (`128`), `close`
  let s20a := call6 s19b SYS_GETDENTS64 dirFd dentBuf 16#64   0#64 0#64 0#64
  let s20b := call6 s20a SYS_GETDENTS64 dirFd dentBuf 4096#64 0#64 0#64 0#64
  let dentCnt := countDirents64 s20b.mem dentBuf (s20b.readReg64 .x0).toNat
  let s20c := call6 s20b SYS_GETDENTS64 dirFd dentBuf 4096#64 0#64 0#64 0#64
  let s20d := call6 s20c SYS_LSEEK      dirFd 0#64 0#64 0#64 0#64 0#64
  let s20e := call6 s20d SYS_GETDENTS64 dirFd dentBuf 4096#64 0#64 0#64 0#64
  let s20f := call6 s20e SYS_CLOSE      dirFd 0#64 0#64 0#64 0#64 0#64
  -- Step 21: `renameat2` (`RENAME_NOREPLACE` existing -> `-EEXIST`, file rename + inode check, dir rename, self-subtree -> `-EINVAL`, rmdir)
  let rnNoRep64 : BitVec 64 := RENAME_NOREPLACE_W32.zeroExtend 64
  let s21a := call6 s20f SYS_RENAMEAT2 atFdcwd pF1    atFdcwd pSym     rnNoRep64 0#64
  let s21b := call6 s21a SYS_RENAMEAT2 atFdcwd pF1    atFdcwd pF1Ren   rnNoRep64 0#64
  let s21c := call6 s21b SYS_STATX     fd1     pEmpty atEmpty64 stxMask64 stxBuf 0#64
  let stx21Ino    := s21c.mem.read64 (stxBuf + 0x20#64)
  let stx21Nlink  := s21c.mem.read32 (stxBuf + 0x10#64)
  let stx21Size   := s21c.mem.read64 (stxBuf + 0x28#64)
  let stx21Blocks := s21c.mem.read64 (stxBuf + 0x30#64)
  let s21d := call6 s21c SYS_RENAMEAT2 atFdcwd pDirA  atFdcwd pDirB    0#64 0#64
  let s21e := call6 s21d SYS_RENAMEAT2 atFdcwd pDirB  atFdcwd pDirBSub 0#64 0#64
  let s21f := call6 s21e SYS_UNLINKAT  atFdcwd pDirB  atRmdir64 0#64 0#64 0#64
  -- Step 22: unlink `"f1_ren"` while `fd1` is open -> `stx_nlink = 0`, `ino` preserved, I/O still works
  let s22a := call6 s21f SYS_UNLINKAT atFdcwd pF1Ren 0#64 0#64 0#64 0#64
  let s22b := call6 s22a SYS_STATX    fd1 pEmpty atEmpty64 stxMask64 stxBuf 0#64
  let stx22Ino    := s22b.mem.read64 (stxBuf + 0x20#64)
  let stx22Nlink  := s22b.mem.read32 (stxBuf + 0x10#64)
  let stx22Size   := s22b.mem.read64 (stxBuf + 0x28#64)
  let stx22Blocks := s22b.mem.read64 (stxBuf + 0x30#64)
  let s22c := call6 s22b SYS_PWRITE64 fd1 zPtr 1#64 4#64 0#64 0#64
  let s22d := call6 s22c SYS_PREAD64  fd1 readBuf 2#64 4#64 0#64 0#64
  let uB0 := s22d.mem.read8 readBuf
  let uB1 := s22d.mem.read8 (readBuf + 1#64)
  -- Step 23: `ftruncate` (`-1` -> `-EINVAL`, `10` -> `0`, `0` -> `0` with `stx_blocks = 0`), `close(fd1)`, read-only `ftruncate` -> `-EINVAL`
  let s23a := call6 s22d SYS_FTRUNCATE fd1 (-1#64) 0#64 0#64 0#64 0#64
  let s23b := call6 s23a SYS_FTRUNCATE fd1 10#64   0#64 0#64 0#64 0#64
  let s23c := call6 s23b SYS_STATX     fd1 pEmpty atEmpty64 stxMask64 stxBuf 0#64
  let stx23cSize := s23c.mem.read64 (stxBuf + 0x28#64)
  let s23d := call6 s23c SYS_FTRUNCATE fd1 0#64    0#64 0#64 0#64 0#64
  let s23e := call6 s23d SYS_STATX     fd1 pEmpty atEmpty64 stxMask64 stxBuf 0#64
  let stx23eSize   := s23e.mem.read64 (stxBuf + 0x28#64)
  let stx23eBlocks := s23e.mem.read64 (stxBuf + 0x30#64)
  let s23f := call6 s23e SYS_CLOSE     fd1 0#64 0#64 0#64 0#64 0#64
  let s23g := call6 { s23f with mem := writeOpenHow s23f.mem howBuf (oCreat64 ||| oExcl64) 0o644#64 0#64 }
    SYS_OPENAT2 atFdcwd pRoF howBuf 24#64 0#64 0#64
  let roFd := s23g.readReg64 .x0
  let s23h := call6 s23g SYS_FTRUNCATE roFd 4#64 0#64 0#64 0#64 0#64
  let s23i := call6 s23h SYS_CLOSE     roFd 0#64 0#64 0#64 0#64 0#64
  -- Step 24: `utimensat` (`UTIME_OMIT`/`UTIME_OMIT` short-circuit -> `0`, invalid `tv_nsec` -> `-EINVAL`, valid `UTIME_NOW`/`UTIME_OMIT` -> `0`)
  let tsBothOmit := leBytes64 0#64 ++ leBytes64 UTIME_OMIT ++ leBytes64 0#64 ++ leBytes64 UTIME_OMIT
  let tsBadNsec  := leBytes64 0#64 ++ leBytes64 1000000000#64 ++ leBytes64 0#64 ++ leBytes64 UTIME_OMIT
  let tsValid    := leBytes64 0#64 ++ leBytes64 UTIME_NOW ++ leBytes64 0#64 ++ leBytes64 UTIME_OMIT
  let s24a := call6 { s23i with mem := s23i.mem.writeBytes tsBuf tsBothOmit }
    SYS_UTIMENSAT atFdcwd pMissing tsBuf 0x1234#64 0#64 0#64
  let s24b := call6 { s24a with mem := s24a.mem.writeBytes tsBuf tsBadNsec }
    SYS_UTIMENSAT atFdcwd pRoF     tsBuf 0#64      0#64 0#64
  let s24c := call6 { s24b with mem := s24b.mem.writeBytes tsBuf tsValid }
    SYS_UTIMENSAT atFdcwd pRoF     tsBuf 0#64      0#64 0#64
  let s24d := call6 s24c SYS_UNLINKAT atFdcwd pSym 0#64 0#64 0#64 0#64
  let s24e := call6 s24d SYS_UNLINKAT atFdcwd pRoF 0#64 0#64 0#64 0#64
  let allRunning := [s1, s2, s3, s4, s5, s6, s7a, s7b, s7c, s8, s9, s10a, s10b, s11a, s11b,
    s12a, s12b, s13a, s13b, s14a, s14b, s14c, s15a, s15b, s16a, s16b, s16c, s16d, s16e,
    s17, s18a, s18b, s18c, s18d, s19a, s19b, s20a, s20b, s20c, s20d, s20e, s20f,
    s21a, s21b, s21c, s21d, s21e, s21f, s22a, s22b, s22c, s22d,
    s23a, s23b, s23c, s23d, s23e, s23f, s23g, s23h, s23i, s24a, s24b, s24c, s24d, s24e].all
    (·.status == .Running)
  unless allRunning && stx9Ino != 0#64 && stx21Ino == stx9Ino && stx22Ino == stx9Ino do
    throw (IO.userError "dumpFsExtDiffTrace: internal status or inode parity check failed")
  let u (n : Nat) : Int := Int.ofNat n
  let vals : List Int := [
    (s1.readReg64 .x0).toInt,            -- 1: openat2 usize=16 (-22)
    okFdVal fd1,                         -- 2: openat2 create f1 (1)
    (s3.readReg64 .x0).toInt,            -- 3: openat2 RESOLVE_BENEATH ../escape (-18)
    (s4.readReg64 .x0).toInt,            -- 4: fallocate len=0 (-22)
    (s5.readReg64 .x0).toInt,            -- 5: fallocate 4096 (0)
    (s6.readReg64 .x0).toInt,            -- 6: pwrite64 pos=-1 (-22)
    (s7a.readReg64 .x0).toInt,           -- 7a: pwrite64 "HELLO!" @4 (6)
    (s7b.readReg64 .x0).toInt,           -- 7b: lseek SEEK_CUR after pwrite64 (0)
    (s7c.readReg64 .x0).toInt,           -- 7c: pread64 @4 (6)
    u p7First.toNat,                     -- 7d: 'H' (72)
    u p7Last.toNat,                      -- 7e: '!' (33)
    (s8.readReg64 .x0).toInt,            -- 8: fsync(fd1) (0)
    (s9.readReg64 .x0).toInt,            -- 9a: statx(fd1) ret (0)
    u stx9Mask.toNat,                    -- 9b: stx_mask & STATX_BASIC_STATS (2047)
    u stx9Mode.toNat,                    -- 9c: stx_mode (0o100644 = 33188)
    u stx9Nlink.toNat,                   -- 9d: stx_nlink (1)
    u stx9Size.toNat,                    -- 9e: stx_size (4096)
    u stx9Blocks.toNat,                  -- 9f: stx_blocks (8)
    if stx9Ino != 0#64 then 1 else 0,    -- 9g: stx_ino != 0 (1)
    (s10a.readReg64 .x0).toInt,          -- 10a: fchmod(fd1, 0o600) (0)
    u stx10Mode.toNat,                   -- 10b: stx_mode (0o100600 = 33152)
    (s11a.readReg64 .x0).toInt,          -- 11a: fchmodat("f1", 0o640, garbage X3) (0)
    u stx11Mode.toNat,                   -- 11b: stx_mode (0o100640 = 33184)
    (s12a.readReg64 .x0).toInt,          -- 12a: mkdirat("dir_a", 0o777) (0)
    u stx12Mode.toNat,                   -- 12b: dir_a stx_mode (0o40755 = 16877)
    u stx12Nlink.toNat,                  -- 12c: dir_a stx_nlink (2)
    (s13a.readReg64 .x0).toInt,          -- 13a: mkdirat("dir_a/child") (0)
    (s13b.readReg64 .x0).toInt,          -- 13b: mkdirat("dir_a") dup (-17)
    (s14a.readReg64 .x0).toInt,          -- 14a: unlinkat("dir_a", 0) (-21)
    (s14b.readReg64 .x0).toInt,          -- 14b: unlinkat("dir_a", AT_REMOVEDIR) non-empty (-39)
    (s14c.readReg64 .x0).toInt,          -- 14c: unlinkat("dir_a/child", AT_REMOVEDIR) (0)
    (s15a.readReg64 .x0).toInt,          -- 15a: symlinkat("f1", "sym") (0)
    (s15b.readReg64 .x0).toInt,          -- 15b: symlinkat("f1", "sym") dup (-17)
    (s16a.readReg64 .x0).toInt,          -- 16a: readlinkat("sym", 16) (2)
    u rlB0.toNat,                        -- 16b: 'f' (102)
    u rlB1.toNat,                        -- 16c: '1' (49)
    (s16b.readReg64 .x0).toInt,          -- 16d: readlinkat("sym", 1) (1)
    u rlT0.toNat,                        -- 16e: 'f' (102)
    (s16c.readReg64 .x0).toInt,          -- 16f: readlinkat("f1", 16) non-symlink (-22)
    (s16d.readReg64 .x0).toInt,          -- 16g: readlinkat("sym", 0) (-22)
    (s16e.readReg64 .x0).toInt,          -- 16h: readlinkat("sym", -1) (-22)
    (s17.readReg64 .x0).toInt,           -- 17: openat2("sym", RESOLVE_NO_SYMLINKS) (-40)
    okFdVal symFd,                       -- 18a: openat2("sym", O_PATH|O_NOFOLLOW) (1)
    (s18b.readReg64 .x0).toInt,          -- 18b: statx(symFd) ret (0)
    u stx18Mode.toNat,                   -- 18c: symlink stx_mode (0o120777 = 41471)
    u stx18Nlink.toNat,                  -- 18d: symlink stx_nlink (1)
    u stx18Size.toNat,                   -- 18e: symlink stx_size (2)
    (s18c.readReg64 .x0).toInt,          -- 18f: fsync(symFd) on O_PATH (-9)
    (s18d.readReg64 .x0).toInt,          -- 18g: close(symFd) (0)
    okFdVal dirFd,                       -- 19a: openat2(".", O_DIRECTORY|RESOLVE_BENEATH) (1)
    (s19b.readReg64 .x0).toInt,          -- 19b: fsync(dirFd) (0)
    (s20a.readReg64 .x0).toInt,          -- 20a: getdents64 small buf=16 (-22)
    (s20b.readReg64 .x0).toInt,          -- 20b: getdents64 full bytes (128)
    u dentCnt,                           -- 20c: getdents64 entry count (5)
    (s20c.readReg64 .x0).toInt,          -- 20d: getdents64 EOF (0)
    (s20d.readReg64 .x0).toInt,          -- 20e: lseek(dirFd, 0, SEEK_SET) (0)
    (s20e.readReg64 .x0).toInt,          -- 20f: getdents64 after rewind (128)
    (s20f.readReg64 .x0).toInt,          -- 20g: close(dirFd) (0)
    (s21a.readReg64 .x0).toInt,          -- 21a: renameat2("f1", "sym", RENAME_NOREPLACE) (-17)
    (s21b.readReg64 .x0).toInt,          -- 21b: renameat2("f1", "f1_ren", RENAME_NOREPLACE) (0)
    (s21c.readReg64 .x0).toInt,          -- 21c: statx(fd1) after rename (0)
    if stx21Ino == stx9Ino then 1 else 0,-- 21d: ino_after_rename == ino_before_rename (1)
    u stx21Nlink.toNat,                  -- 21e: stx_nlink after rename (1)
    u stx21Size.toNat,                   -- 21f: stx_size after rename (4096)
    u stx21Blocks.toNat,                 -- 21g: stx_blocks after rename (8)
    (s21d.readReg64 .x0).toInt,          -- 21h: renameat2("dir_a", "dir_b", 0) (0)
    (s21e.readReg64 .x0).toInt,          -- 21i: renameat2("dir_b", "dir_b/sub", 0) (-22)
    (s21f.readReg64 .x0).toInt,          -- 21j: unlinkat("dir_b", AT_REMOVEDIR) (0)
    (s22a.readReg64 .x0).toInt,          -- 22a: unlinkat("f1_ren", 0) while fd1 open (0)
    (s22b.readReg64 .x0).toInt,          -- 22b: statx(fd1) after unlink (0)
    if stx22Ino == stx9Ino then 1 else 0,-- 22c: ino_after_unlink == ino_before_rename (1)
    u stx22Nlink.toNat,                  -- 22d: stx_nlink after unlink (0)
    u stx22Size.toNat,                   -- 22e: stx_size after unlink (4096)
    u stx22Blocks.toNat,                 -- 22f: stx_blocks after unlink (8)
    (s22c.readReg64 .x0).toInt,          -- 22g: pwrite64("Z") on unlinked fd1 (1)
    (s22d.readReg64 .x0).toInt,          -- 22h: pread64 on unlinked fd1 (2)
    u uB0.toNat,                         -- 22i: 'Z' (90)
    u uB1.toNat,                         -- 22j: 'E' (69)
    (s23a.readReg64 .x0).toInt,          -- 23a: ftruncate(fd1, -1) (-22)
    (s23b.readReg64 .x0).toInt,          -- 23b: ftruncate(fd1, 10) (0)
    u stx23cSize.toNat,                  -- 23c: stx_size after ftruncate(10) (10)
    (s23d.readReg64 .x0).toInt,          -- 23d: ftruncate(fd1, 0) (0)
    u stx23eSize.toNat,                  -- 23e: stx_size after ftruncate(0) (0)
    u stx23eBlocks.toNat,                -- 23f: stx_blocks after ftruncate(0) (0)
    (s23f.readReg64 .x0).toInt,          -- 23g: close(fd1) (0)
    okFdVal roFd,                        -- 23h: openat2("ro_f", O_RDONLY|O_CREAT|O_EXCL) (1)
    (s23h.readReg64 .x0).toInt,          -- 23i: ftruncate(roFd, 4) (-22)
    (s23i.readReg64 .x0).toInt,          -- 23j: close(roFd) (0)
    (s24a.readReg64 .x0).toInt,          -- 24a: utimensat(UTIME_OMIT, UTIME_OMIT) short-circuit (0)
    (s24b.readReg64 .x0).toInt,          -- 24b: utimensat invalid tv_nsec=1e9 (-22)
    (s24c.readReg64 .x0).toInt,          -- 24c: utimensat(UTIME_NOW, UTIME_OMIT) (0)
    (s24d.readReg64 .x0).toInt,          -- 24d: unlinkat("sym", 0) (0)
    (s24e.readReg64 .x0).toInt           -- 24e: unlinkat("ro_f", 0) (0)
  ]
  IO.println (String.intercalate "," (vals.map toString))

/-- Execute a deterministic network/socket + `ppoll` differential trace (`socket`, `connect`,
    `sendto`, `recvfrom`, `getsockopt`, `shutdown`, `ppoll`, `lseek`, `fsync`, `close`) directly
    via `Arm64.execSyscallDefault` and emit comma-separated `Int` outcomes for live-kernel
    comparison. Successful fd-allocating syscalls (`socket`/`openat`) are reported as `1` (exact
    negative errno on error). -/
def dumpNetDiffTrace : IO Unit := do
  let cstr (str : String) : List (BitVec 8) :=
    (str.toList.map fun c => BitVec.ofNat 8 c.toNat) ++ [0#8]
  let sInit : State := { os := { fs := Process.initFsState {}, physMemAvail := 2 ^ 30 } }
  let call6 (s : State) (nr x0 x1 x2 x3 x4 x5 : BitVec 64) : State :=
    execSyscallDefault (((((((s.writeReg64 .x8 nr).writeReg64 .x0 x0).writeReg64 .x1 x1).writeReg64
      .x2 x2).writeReg64 .x3 x3).writeReg64 .x4 x4).writeReg64 .x5 x5)
  -- Map 2 pages: `base` (RW scratch) and `guardVa = base + 0x1000` (`PROT_NONE` for `-EFAULT`).
  let sMap  := call6 sInit SYS_MMAP 0#64 0x2000#64 3#64 MMAP_FLAGS_PRIVATE_ANON (-1#64) 0#64
  let base  := sMap.readReg64 .x0
  let guardVa := base + 0x1000#64
  let sProt := call6 sMap SYS_MPROTECT guardVa 0x1000#64 0#64 0#64 0#64 0#64
  let pReg       := base + 0x000#64
  let saValid    := base + 0x040#64  -- AF_INET, 127.0.0.1:80
  let saBadFam   := base + 0x060#64  -- sin_family = 99
  let saPort0    := base + 0x080#64  -- AF_INET, port = 0
  let dataBuf    := base + 0x0c0#64  -- "ping"
  let optVal     := base + 0x100#64
  let optLen4    := base + 0x108#64
  let optLenNeg  := base + 0x110#64
  let tsZero     := base + 0x120#64
  let tsNegSec   := base + 0x130#64
  let tsBadNsec  := base + 0x140#64
  let sigMaskBuf := base + 0x150#64
  let pollNegBuf := base + 0x160#64  -- { fd = -1, events = POLLIN, revents = 0x55 }
  let pollStdBuf := base + 0x170#64  -- { fd = 1,  events = 0,      revents = 0x55 }
  let saValidBs  : List (BitVec 8) := [2#8, 0#8, 0#8, 80#8, 127#8, 0#8, 0#8, 1#8] ++ List.replicate 8 0#8
  let saBadFamBs : List (BitVec 8) := [99#8, 0#8, 0#8, 80#8, 127#8, 0#8, 0#8, 1#8] ++ List.replicate 8 0#8
  let saPort0Bs  : List (BitVec 8) := [2#8, 0#8, 0#8, 0#8,  127#8, 0#8, 0#8, 1#8] ++ List.replicate 8 0#8
  let mPrep := sProt.mem
    |>.writeBytes pReg       (cstr "net_reg")
    |>.writeBytes saValid    saValidBs
    |>.writeBytes saBadFam   saBadFamBs
    |>.writeBytes saPort0    saPort0Bs
    |>.writeBytes dataBuf    [0x70#8, 0x69#8, 0x6e#8, 0x67#8]
    |>.writeBytes optVal     (leBytes32 0xdeadbeef#32)
    |>.writeBytes optLen4    (leBytes32 4#32)
    |>.writeBytes optLenNeg  (leBytes32 (-1#32))
    |>.writeBytes tsZero     (leBytes64 0#64 ++ leBytes64 0#64)
    |>.writeBytes tsNegSec   (leBytes64 (-1#64) ++ leBytes64 0#64)
    |>.writeBytes tsBadNsec  (leBytes64 0#64 ++ leBytes64 1000000000#64)
    |>.writeBytes sigMaskBuf (leBytes64 0#64)
    |>.writeBytes pollNegBuf (leBytes32 (-1#32) ++ leBytes16 POLLIN ++ leBytes16 0x55#16)
    |>.writeBytes pollStdBuf (leBytes32 1#32    ++ leBytes16 0#16   ++ leBytes16 0x55#16)
  let s0 := { sProt with mem := mPrep }
  let atFdcwd : BitVec 64 := AT_FDCWD_W32.signExtend 64
  let afInet64 : BitVec 64 := AF_INET.zeroExtend 64
  let afUnix64 : BitVec 64 := AF_UNIX.zeroExtend 64
  let stStream64 : BitVec 64 := SOCK_STREAM.zeroExtend 64
  let stDgram64  : BitVec 64 := SOCK_DGRAM.zeroExtend 64
  let oClo64 : BitVec 64 := O_CLOEXEC_W32.zeroExtend 64
  let oNb64  : BitVec 64 := O_NONBLOCK_W32.zeroExtend 64
  let solSock64 : BitVec 64 := SOL_SOCKET.zeroExtend 64
  let soErr64   : BitVec 64 := SO_ERROR.zeroExtend 64
  let msgNoSig64 : BitVec 64 := MSG_NOSIGNAL.zeroExtend 64
  -- Step 1: `socket(AF_INET, SOCK_STREAM | O_CLOEXEC | O_NONBLOCK, 0)` -> `sTcp`
  let s1 := call6 s0 SYS_SOCKET afInet64 (stStream64 ||| oClo64 ||| oNb64) 0#64 0#64 0#64 0#64
  let sTcp := s1.readReg64 .x0
  -- Step 2: `socket(AF_INET, SOCK_DGRAM, 0)` -> `sUdp`
  let s2 := call6 s1 SYS_SOCKET afInet64 stDgram64 0#64 0#64 0#64 0#64
  let sUdp := s2.readReg64 .x0
  -- Step 3: `socket(AF_UNIX, SOCK_STREAM | O_CLOEXEC, 0)` -> `sUnix`
  let s3 := call6 s2 SYS_SOCKET afUnix64 (stStream64 ||| oClo64) 0#64 0#64 0#64 0#64
  let sUnix := s3.readReg64 .x0
  -- Step 4: `socket` error paths (`AF_UNSPEC=0` -> `-EAFNOSUPPORT`, `99` -> `-EAFNOSUPPORT`, `type=7` -> `-ESOCKTNOSUPPORT`, `TCP+proto=17` -> `-EPROTONOSUPPORT`, bad flags -> `-EINVAL`)
  let s4a := call6 s3  SYS_SOCKET 0#64     stStream64            0#64  0#64 0#64 0#64
  let s4b := call6 s4a SYS_SOCKET 99#64    stStream64            0#64  0#64 0#64 0#64
  let s4c := call6 s4b SYS_SOCKET afInet64 7#64                  0#64  0#64 0#64 0#64
  let s4d := call6 s4c SYS_SOCKET afInet64 stStream64            17#64 0#64 0#64 0#64
  let s4e := call6 s4d SYS_SOCKET afInet64 (stStream64 ||| 0x100#64) 0#64 0#64 0#64 0#64
  -- Step 5: open regular file `fReg` for `-ENOTSOCK` checks
  let s5 := call6 s4e SYS_OPENAT atFdcwd pReg (2#64 ||| O_CREAT_W32.zeroExtend 64) 0o644#64 0#64 0#64
  let fReg := s5.readReg64 .x0
  -- Step 6: `getsockopt` deterministic checks (`-EBADF`, `-ENOTSOCK`, `-EFAULT` optlen, `-EINVAL` neg optlen, `-EFAULT` optval, fresh `SO_ERROR == 0`)
  let s6a := call6 s5  SYS_GETSOCKOPT (-1#64) solSock64 soErr64 optVal  optLen4   0#64
  let s6b := call6 s6a SYS_GETSOCKOPT fReg    solSock64 soErr64 optVal  optLen4   0#64
  let s6c := call6 s6b SYS_GETSOCKOPT sTcp    solSock64 soErr64 optVal  guardVa   0#64
  let s6d := call6 s6c SYS_GETSOCKOPT sTcp    solSock64 soErr64 optVal  optLenNeg 0#64
  let s6e := call6 s6d SYS_GETSOCKOPT sTcp    solSock64 soErr64 guardVa optLen4   0#64
  let s6f := call6 s6e SYS_GETSOCKOPT sTcp    solSock64 soErr64 optVal  optLen4   0#64
  let soErrVal := s6f.mem.read32 optVal
  let soErrLen := s6f.mem.read32 optLen4
  -- Step 7: `connect` deterministic error paths (`-EBADF`, `-ENOTSOCK`, `-EINVAL` len=-1/129/4, `-EFAULT`, `-EAFNOSUPPORT`)
  let s7a := call6 s6f SYS_CONNECT (-1#64) saValid  16#64  0#64 0#64 0#64
  let s7b := call6 s7a SYS_CONNECT fReg    saValid  16#64  0#64 0#64 0#64
  let s7c := call6 s7b SYS_CONNECT sTcp    saValid  (-1#64) 0#64 0#64 0#64
  let s7d := call6 s7c SYS_CONNECT sTcp    saValid  129#64 0#64 0#64 0#64
  let s7e := call6 s7d SYS_CONNECT sTcp    guardVa  16#64  0#64 0#64 0#64
  let s7f := call6 s7e SYS_CONNECT sTcp    saValid  4#64   0#64 0#64 0#64
  let s7g := call6 s7f SYS_CONNECT sTcp    saBadFam 16#64  0#64 0#64 0#64
  -- Step 8: `sendto` deterministic error paths (`-EBADF`, `-ENOTSOCK`, unconnected TCP `-EPIPE`, unconnected UDP `-EDESTADDRREQ`, UDP `-EMSGSIZE`, `-EFAULT` destAddr, `-EINVAL` addrlen 129/4/port0)
  let s8a := call6 s7g SYS_SENDTO (-1#64) dataBuf 4#64     0#64       0#64    0#64
  let s8b := call6 s8a SYS_SENDTO fReg    dataBuf 4#64     0#64       0#64    0#64
  let s8c := call6 s8b SYS_SENDTO sTcp    dataBuf 4#64     msgNoSig64 0#64    0#64
  let s8d := call6 s8c SYS_SENDTO sUdp    dataBuf 4#64     0#64       0#64    0#64
  let s8e := call6 s8d SYS_SENDTO sUdp    dataBuf 65536#64 0#64       0#64    0#64
  let s8f := call6 s8e SYS_SENDTO sUdp    dataBuf 4#64     0#64       guardVa 16#64
  let s8g := call6 s8f SYS_SENDTO sUdp    dataBuf 4#64     0#64       saValid 129#64
  let s8h := call6 s8g SYS_SENDTO sUdp    dataBuf 4#64     0#64       saValid 4#64
  let s8i := call6 s8h SYS_SENDTO sUdp    dataBuf 4#64     0#64       saPort0 16#64
  -- Step 9: `recvfrom` deterministic error paths (`-EBADF`, `-ENOTSOCK`, unconnected TCP `-ENOTCONN`, `import_ubuf` `-EFAULT` before `-EBADF`)
  let s9a := call6 s8i SYS_RECVFROM (-1#64) dataBuf 4#64 0#64 0#64 0#64
  let s9b := call6 s9a SYS_RECVFROM fReg    dataBuf 4#64 0#64 0#64 0#64
  let s9c := call6 s9b SYS_RECVFROM sTcp    dataBuf 4#64 0#64 0#64 0#64
  let s9d := call6 s9c SYS_RECVFROM (-1#64) 0x8000000000000000#64 4#64 0#64 0#64 0#64
  -- Step 10: `shutdown` deterministic paths (`-EBADF`, `-ENOTSOCK`, `how=3` `-EINVAL`, unconnected TCP/UDP `-ENOTCONN`, `AF_UNIX` -> `0`)
  let s10a := call6 s9d  SYS_SHUTDOWN (-1#64) 0#64 0#64 0#64 0#64 0#64
  let s10b := call6 s10a SYS_SHUTDOWN fReg    0#64 0#64 0#64 0#64 0#64
  let s10c := call6 s10b SYS_SHUTDOWN sTcp    3#64 0#64 0#64 0#64 0#64
  let s10d := call6 s10c SYS_SHUTDOWN sTcp    2#64 0#64 0#64 0#64 0#64
  let s10e := call6 s10d SYS_SHUTDOWN sUdp    2#64 0#64 0#64 0#64 0#64
  let s10f := call6 s10e SYS_SHUTDOWN sUnix   2#64 0#64 0#64 0#64 0#64
  -- Step 11: `ppoll` deterministic paths (`nfds=0`, neg `tv_sec`, bad `tv_nsec`, `tsp` `-EFAULT`, bad `sigsetsize`, `sigmask` `-EFAULT`, huge `nfds` `-EINVAL`, `ufds` `-EFAULT`, `fd=-1` zeroing revents, `fd=1` zero-timeout)
  let s11a := call6 s10f SYS_PPOLL pollNegBuf 0#64         tsZero    0#64       0#64 0#64
  let s11b := call6 s11a SYS_PPOLL pollNegBuf 1#64         tsNegSec  0#64       0#64 0#64
  let s11c := call6 s11b SYS_PPOLL pollNegBuf 1#64         tsBadNsec 0#64       0#64 0#64
  let s11d := call6 s11c SYS_PPOLL pollNegBuf 1#64         guardVa   0#64       0#64 0#64
  let s11e := call6 s11d SYS_PPOLL pollNegBuf 1#64         tsZero    sigMaskBuf 4#64 0#64
  let s11f := call6 s11e SYS_PPOLL pollNegBuf 1#64         tsZero    guardVa    8#64 0#64
  let s11g := call6 s11f SYS_PPOLL pollNegBuf 0xffffffff#64 tsZero   0#64       0#64 0#64
  let s11h := call6 s11g SYS_PPOLL guardVa    1#64         tsZero    0#64       0#64 0#64
  let s11i := call6 s11h SYS_PPOLL pollNegBuf 1#64         tsZero    0#64       0#64 0#64
  let pollNegRev := s11i.mem.read16 (pollNegBuf + 6#64)
  let s11j := call6 s11i SYS_PPOLL pollStdBuf 1#64         tsZero    0#64       0#64 0#64
  let pollStdRev := s11j.mem.read16 (pollStdBuf + 6#64)
  -- Step 12: `lseek` (`-ESPIPE`), `fsync` (`-EINVAL`), and `close` on sockets + cleanup
  let s12a := call6 s11j SYS_LSEEK  sTcp  0#64 1#64 0#64 0#64 0#64
  let s12b := call6 s12a SYS_LSEEK  sUdp  0#64 0#64 0#64 0#64 0#64
  let s12c := call6 s12b SYS_FSYNC  sTcp  0#64 0#64 0#64 0#64 0#64
  let s12d := call6 s12c SYS_CLOSE  sTcp  0#64 0#64 0#64 0#64 0#64
  let s12e := call6 s12d SYS_CLOSE  sTcp  0#64 0#64 0#64 0#64 0#64
  let s12f := call6 s12e SYS_CLOSE  sUdp  0#64 0#64 0#64 0#64 0#64
  let s12g := call6 s12f SYS_CLOSE  sUnix 0#64 0#64 0#64 0#64 0#64
  let s12h := call6 s12g SYS_CLOSE  fReg  0#64 0#64 0#64 0#64 0#64
  let s12i := call6 s12h SYS_UNLINKAT atFdcwd pReg 0#64 0#64 0#64 0#64
  let s12j := call6 s12i SYS_MUNMAP base 0x2000#64 0#64 0#64 0#64 0#64
  let allRunning := [sMap, sProt, s1, s2, s3, s4a, s4b, s4c, s4d, s4e, s5,
    s6a, s6b, s6c, s6d, s6e, s6f, s7a, s7b, s7c, s7d, s7e, s7f, s7g,
    s8a, s8b, s8c, s8d, s8e, s8f, s8g, s8h, s8i, s9a, s9b, s9c, s9d,
    s10a, s10b, s10c, s10d, s10e, s10f,
    s11a, s11b, s11c, s11d, s11e, s11f, s11g, s11h, s11i, s11j,
    s12a, s12b, s12c, s12d, s12e, s12f, s12g, s12h, s12i, s12j].all (·.status == .Running)
  let sockFlagsOk : Bool :=
    (match s1.fs.fds sTcp with | some d => d.cloexec && d.nonblock | none => false) &&
    (match s2.fs.fds sUdp with | some d => !d.cloexec && !d.nonblock | none => false) &&
    (match s3.fs.fds sUnix with | some d => d.cloexec && !d.nonblock | none => false)
  unless allRunning && sockFlagsOk do
    throw (IO.userError "dumpNetDiffTrace: unexpected non-Running state or socket flags mismatch")
  let u (n : Nat) : Int := Int.ofNat n
  let vals : List Int := [
    okFdVal sTcp,               -- 1:  socket(AF_INET, SOCK_STREAM|O_CLOEXEC|O_NONBLOCK, 0) (1)
    okFdVal sUdp,               -- 2:  socket(AF_INET, SOCK_DGRAM, 0) (1)
    okFdVal sUnix,              -- 3:  socket(AF_UNIX, SOCK_STREAM|O_CLOEXEC, 0) (1)
    (s4a.readReg64 .x0).toInt,  -- 4a: socket(AF_UNSPEC=0, SOCK_STREAM, 0) (-97)
    (s4b.readReg64 .x0).toInt,  -- 4b: socket(99, SOCK_STREAM, 0) (-97)
    (s4c.readReg64 .x0).toInt,  -- 4c: socket(AF_INET, type=7, 0) (-94)
    (s4d.readReg64 .x0).toInt,  -- 4d: socket(AF_INET, SOCK_STREAM, proto=17) (-93)
    (s4e.readReg64 .x0).toInt,  -- 4e: socket(AF_INET, SOCK_STREAM|0x100, 0) (-22)
    okFdVal fReg,               -- 5:  openat("net_reg", O_RDWR|O_CREAT) (1)
    (s6a.readReg64 .x0).toInt,  -- 6a: getsockopt(-1) (-9)
    (s6b.readReg64 .x0).toInt,  -- 6b: getsockopt(fReg) (-88)
    (s6c.readReg64 .x0).toInt,  -- 6c: getsockopt(optlen=guardVa) (-14)
    (s6d.readReg64 .x0).toInt,  -- 6d: getsockopt(optlen=-1) (-22)
    (s6e.readReg64 .x0).toInt,  -- 6e: getsockopt(optval=guardVa) (-14)
    (s6f.readReg64 .x0).toInt,  -- 6f: getsockopt(sTcp, SO_ERROR) (0)
    u soErrVal.toNat,           -- 6g: SO_ERROR value (0)
    u soErrLen.toNat,           -- 6h: SO_ERROR optlen (4)
    (s7a.readReg64 .x0).toInt,  -- 7a: connect(-1) (-9)
    (s7b.readReg64 .x0).toInt,  -- 7b: connect(fReg) (-88)
    (s7c.readReg64 .x0).toInt,  -- 7c: connect(addrlen=-1) (-22)
    (s7d.readReg64 .x0).toInt,  -- 7d: connect(addrlen=129) (-22)
    (s7e.readReg64 .x0).toInt,  -- 7e: connect(guardVa, 16) (-14)
    (s7f.readReg64 .x0).toInt,  -- 7f: connect(saValid, 4) (-22)
    (s7g.readReg64 .x0).toInt,  -- 7g: connect(saBadFam, 16) (-97)
    (s8a.readReg64 .x0).toInt,  -- 8a: sendto(-1) (-9)
    (s8b.readReg64 .x0).toInt,  -- 8b: sendto(fReg) (-88)
    (s8c.readReg64 .x0).toInt,  -- 8c: sendto(unconnected TCP, MSG_NOSIGNAL) (-32)
    (s8d.readReg64 .x0).toInt,  -- 8d: sendto(unconnected UDP, NULL dest) (-89)
    (s8e.readReg64 .x0).toInt,  -- 8e: sendto(UDP, len=65536) (-90)
    (s8f.readReg64 .x0).toInt,  -- 8f: sendto(UDP, dest=guardVa) (-14)
    (s8g.readReg64 .x0).toInt,  -- 8g: sendto(UDP, addrlen=129) (-22)
    (s8h.readReg64 .x0).toInt,  -- 8h: sendto(UDP, addrlen=4) (-22)
    (s8i.readReg64 .x0).toInt,  -- 8i: sendto(UDP, port=0) (-22)
    (s9a.readReg64 .x0).toInt,  -- 9a: recvfrom(-1) (-9)
    (s9b.readReg64 .x0).toInt,  -- 9b: recvfrom(fReg) (-88)
    (s9c.readReg64 .x0).toInt,  -- 9c: recvfrom(unconnected TCP) (-107)
    (s9d.readReg64 .x0).toInt,  -- 9d: recvfrom(-1, buf=0x8000..0000) (-14)
    (s10a.readReg64 .x0).toInt, -- 10a: shutdown(-1, 0) (-9)
    (s10b.readReg64 .x0).toInt, -- 10b: shutdown(fReg, 0) (-88)
    (s10c.readReg64 .x0).toInt, -- 10c: shutdown(sTcp, 3) (-22)
    (s10d.readReg64 .x0).toInt, -- 10d: shutdown(unconnected TCP, 2) (-107)
    (s10e.readReg64 .x0).toInt, -- 10e: shutdown(unconnected UDP, 2) (-107)
    (s10f.readReg64 .x0).toInt, -- 10f: shutdown(AF_UNIX, 2) (0)
    (s11a.readReg64 .x0).toInt, -- 11a: ppoll(nfds=0, tsZero) (0)
    (s11b.readReg64 .x0).toInt, -- 11b: ppoll(tv_sec=-1) (-22)
    (s11c.readReg64 .x0).toInt, -- 11c: ppoll(tv_nsec=1e9) (-22)
    (s11d.readReg64 .x0).toInt, -- 11d: ppoll(tsp=guardVa) (-14)
    (s11e.readReg64 .x0).toInt, -- 11e: ppoll(sigmask!=0, sigsetsize=4) (-22)
    (s11f.readReg64 .x0).toInt, -- 11f: ppoll(sigmask=guardVa, sigsetsize=8) (-14)
    (s11g.readReg64 .x0).toInt, -- 11g: ppoll(nfds=0xffffffff) (-22)
    (s11h.readReg64 .x0).toInt, -- 11h: ppoll(ufds=guardVa, nfds=1) (-14)
    (s11i.readReg64 .x0).toInt, -- 11i: ppoll(fd=-1, tsZero) (0)
    u pollNegRev.toNat,         -- 11j: ppoll(fd=-1) revents zeroed (0)
    (s11j.readReg64 .x0).toInt, -- 11k: ppoll(fd=1, events=0, tsZero) (0)
    u pollStdRev.toNat,         -- 11l: ppoll(fd=1) revents (0)
    (s12a.readReg64 .x0).toInt, -- 12a: lseek(sTcp, 0, SEEK_CUR) (-29)
    (s12b.readReg64 .x0).toInt, -- 12b: lseek(sUdp, 0, SEEK_SET) (-29)
    (s12c.readReg64 .x0).toInt, -- 12c: fsync(sTcp) (-22)
    (s12d.readReg64 .x0).toInt, -- 12d: close(sTcp) (0)
    (s12e.readReg64 .x0).toInt, -- 12e: close(sTcp) again (-9)
    (s12f.readReg64 .x0).toInt, -- 12f: close(sUdp) (0)
    (s12g.readReg64 .x0).toInt, -- 12g: close(sUnix) (0)
    (s12h.readReg64 .x0).toInt, -- 12h: close(fReg) (0)
    (s12i.readReg64 .x0).toInt, -- 12i: unlinkat("net_reg", 0) (0)
    (s12j.readReg64 .x0).toInt  -- 12j: munmap(base, 0x2000) (0)
  ]
  IO.println (String.intercalate "," (vals.map toString))

/-- Print sorted `KEY=VAL` lines (decimal unsigned; 32-bit flags such as `AT_FDCWD` printed as
    unsigned `uint32_t`) for the probed Linux AArch64 `SYS_*` syscall numbers (56), key UAPI flags
    and constants, and all 46 probed Linux AArch64 errnos for 1-to-1 comparison against a
    `qemu-aarch64` C ABI probe. -/
def dumpAarch64AbiConstants : IO Unit := do
  let entries : Array (String × Nat) := #[
    -- Modeled Linux AArch64 syscall numbers (`include/uapi/asm-generic/unistd.h`)
    ("SYS_BRK",                SYS_BRK.toNat),
    ("SYS_CLOCK_GETTIME",      SYS_CLOCK_GETTIME.toNat),
    ("SYS_CLOSE",              SYS_CLOSE.toNat),
    ("SYS_CONNECT",            SYS_CONNECT.toNat),
    ("SYS_EXIT",               SYS_EXIT.toNat),
    ("SYS_EXIT_GROUP",         SYS_EXIT_GROUP.toNat),
    ("SYS_FALLOCATE",          SYS_FALLOCATE.toNat),
    ("SYS_FCHDIR",             SYS_FCHDIR.toNat),
    ("SYS_FCHMOD",             SYS_FCHMOD.toNat),
    ("SYS_FCHMODAT",           SYS_FCHMODAT.toNat),
    ("SYS_FCNTL",              SYS_FCNTL.toNat),
    ("SYS_FSTAT",              SYS_FSTAT.toNat),
    ("SYS_FSYNC",              SYS_FSYNC.toNat),
    ("SYS_FTRUNCATE",          SYS_FTRUNCATE.toNat),
    ("SYS_FUTEX",              SYS_FUTEX.toNat),
    ("SYS_GETDENTS64",         SYS_GETDENTS64.toNat),
    ("SYS_GETPID",             SYS_GETPID.toNat),
    ("SYS_GETRANDOM",          SYS_GETRANDOM.toNat),
    ("SYS_GETSOCKOPT",         SYS_GETSOCKOPT.toNat),
    ("SYS_GETTID",             SYS_GETTID.toNat),
    ("SYS_IOCTL",              SYS_IOCTL.toNat),
    ("SYS_LSEEK",              SYS_LSEEK.toNat),
    ("SYS_MADVISE",            SYS_MADVISE.toNat),
    ("SYS_MKDIRAT",            SYS_MKDIRAT.toNat),
    ("SYS_MMAP",               SYS_MMAP.toNat),
    ("SYS_MPROTECT",           SYS_MPROTECT.toNat),
    ("SYS_MREMAP",             SYS_MREMAP.toNat),
    ("SYS_MUNMAP",             SYS_MUNMAP.toNat),
    ("SYS_OPENAT",             SYS_OPENAT.toNat),
    ("SYS_OPENAT2",            SYS_OPENAT2.toNat),
    ("SYS_PPOLL",              SYS_PPOLL.toNat),
    ("SYS_PREAD64",            SYS_PREAD64.toNat),
    ("SYS_PWRITE64",           SYS_PWRITE64.toNat),
    ("SYS_READ",               SYS_READ.toNat),
    ("SYS_READLINKAT",         SYS_READLINKAT.toNat),
    ("SYS_READV",              SYS_READV.toNat),
    ("SYS_RECVFROM",           SYS_RECVFROM.toNat),
    ("SYS_RENAMEAT2",          SYS_RENAMEAT2.toNat),
    ("SYS_RT_SIGACTION",       SYS_RT_SIGACTION.toNat),
    ("SYS_RT_SIGPROCMASK",     SYS_RT_SIGPROCMASK.toNat),
    ("SYS_SCHED_GETAFFINITY",  SYS_SCHED_GETAFFINITY.toNat),
    ("SYS_SENDTO",             SYS_SENDTO.toNat),
    ("SYS_SET_TID_ADDRESS",    SYS_SET_TID_ADDRESS.toNat),
    ("SYS_SETSOCKOPT",         SYS_SETSOCKOPT.toNat),
    ("SYS_SHUTDOWN",           SYS_SHUTDOWN.toNat),
    ("SYS_SIGALTSTACK",        SYS_SIGALTSTACK.toNat),
    ("SYS_SOCKET",             SYS_SOCKET.toNat),
    ("SYS_STATX",              SYS_STATX.toNat),
    ("SYS_SYMLINKAT",          SYS_SYMLINKAT.toNat),
    ("SYS_TGKILL",             SYS_TGKILL.toNat),
    ("SYS_TKILL",              SYS_TKILL.toNat),
    ("SYS_UMASK",              SYS_UMASK.toNat),
    ("SYS_UNLINKAT",           SYS_UNLINKAT.toNat),
    ("SYS_UTIMENSAT",          SYS_UTIMENSAT.toNat),
    ("SYS_WRITE",              SYS_WRITE.toNat),
    ("SYS_WRITEV",             SYS_WRITEV.toNat),
    -- Key UAPI flags and constants
    ("O_PATH",                     O_PATH_W32.toNat),
    ("O_DIRECTORY",                O_DIRECTORY_W32.toNat),
    ("O_NOFOLLOW",                 O_NOFOLLOW_W32.toNat),
    ("O_CLOEXEC",                  O_CLOEXEC_W32.toNat),
    ("O_NONBLOCK",                 O_NONBLOCK_W32.toNat),
    ("AT_FDCWD",                   AT_FDCWD_W32.toNat),
    ("AT_SYMLINK_NOFOLLOW",        AT_SYMLINK_NOFOLLOW_W32.toNat),
    ("AT_REMOVEDIR",               AT_REMOVEDIR_W32.toNat),
    ("AT_EMPTY_PATH",              AT_EMPTY_PATH_W32.toNat),
    ("RESOLVE_NO_MAGICLINKS",      RESOLVE_NO_MAGICLINKS.toNat),
    ("RESOLVE_NO_SYMLINKS",        RESOLVE_NO_SYMLINKS.toNat),
    ("RESOLVE_BENEATH",            RESOLVE_BENEATH.toNat),
    ("RESOLVE_IN_ROOT",            RESOLVE_IN_ROOT.toNat),
    ("STATX_BASIC_STATS",          STATX_BASIC_STATS.toNat),
    ("RENAME_NOREPLACE",           RENAME_NOREPLACE_W32.toNat),
    ("DT_DIR",                     DT_DIR.toNat),
    ("DT_REG",                     DT_REG.toNat),
    ("DT_LNK",                     DT_LNK.toNat),
    ("UTIME_NOW",                  UTIME_NOW.toNat),
    ("UTIME_OMIT",                 UTIME_OMIT.toNat),
    ("POLLIN",                     POLLIN.toNat),
    ("POLLOUT",                    POLLOUT.toNat),
    ("POLLERR",                    POLLERR.toNat),
    ("POLLHUP",                    POLLHUP.toNat),
    ("POLLNVAL",                   POLLNVAL.toNat),
    ("AF_UNIX",                    AF_UNIX.toNat),
    ("AF_INET",                    AF_INET.toNat),
    ("SOCK_STREAM",                SOCK_STREAM.toNat),
    ("SOCK_DGRAM",                 SOCK_DGRAM.toNat),
    ("SOCK_SEQPACKET",             SOCK_SEQPACKET.toNat),
    ("SOL_SOCKET",                 SOL_SOCKET.toNat),
    ("SO_ERROR",                   SO_ERROR.toNat),
    ("SO_BROADCAST",               SO_BROADCAST.toNat),
    ("SO_SNDBUF",                  SO_SNDBUF.toNat),
    ("SO_RCVBUF",                  SO_RCVBUF.toNat),
    ("SO_LINGER",                  SO_LINGER.toNat),
    ("SHUT_RD",                    SHUT_RD.toNat),
    ("SHUT_WR",                    SHUT_WR.toNat),
    ("SHUT_RDWR",                  SHUT_RDWR.toNat),
    ("MSG_TRUNC",                  MSG_TRUNC.toNat),
    ("MSG_DONTWAIT",               MSG_DONTWAIT.toNat),
    ("MSG_NOSIGNAL",               MSG_NOSIGNAL.toNat),
    -- Linux AArch64 errnos (`include/uapi/asm-generic/errno-base.h`, `errno.h`)
    ("EPERM",           EPERM.toNat),
    ("ENOENT",          ENOENT.toNat),
    ("ESRCH",           ESRCH.toNat),
    ("EINTR",           EINTR.toNat),
    ("ENXIO",           ENXIO.toNat),
    ("E2BIG",           E2BIG.toNat),
    ("EBADF",           EBADF.toNat),
    ("EAGAIN",          EAGAIN.toNat),
    ("ENOMEM",          ENOMEM.toNat),
    ("EACCES",          EACCES.toNat),
    ("EFAULT",          EFAULT.toNat),
    ("EBUSY",           EBUSY.toNat),
    ("EEXIST",          EEXIST.toNat),
    ("EXDEV",           EXDEV.toNat),
    ("ENODEV",          ENODEV.toNat),
    ("ENOTDIR",         ENOTDIR.toNat),
    ("EISDIR",          EISDIR.toNat),
    ("EINVAL",          EINVAL.toNat),
    ("EMFILE",          EMFILE.toNat),
    ("ENOTTY",          ENOTTY.toNat),
    ("EFBIG",           EFBIG.toNat),
    ("ESPIPE",          ESPIPE.toNat),
    ("EPIPE",           EPIPE.toNat),
    ("ENAMETOOLONG",    ENAMETOOLONG.toNat),
    ("ENOTEMPTY",       ENOTEMPTY.toNat),
    ("ELOOP",           ELOOP.toNat),
    ("ENONET",          ENONET.toNat),
    ("EPROTO",          EPROTO.toNat),
    ("ENOTSOCK",        ENOTSOCK.toNat),
    ("EDESTADDRREQ",    EDESTADDRREQ.toNat),
    ("EMSGSIZE",        EMSGSIZE.toNat),
    ("EPROTOTYPE",      EPROTOTYPE.toNat),
    ("ENOPROTOOPT",     ENOPROTOOPT.toNat),
    ("EPROTONOSUPPORT", EPROTONOSUPPORT.toNat),
    ("ESOCKTNOSUPPORT", ESOCKTNOSUPPORT.toNat),
    ("EOPNOTSUPP",      EOPNOTSUPP.toNat),
    ("EAFNOSUPPORT",    EAFNOSUPPORT.toNat),
    ("EADDRINUSE",      EADDRINUSE.toNat),
    ("EADDRNOTAVAIL",   EADDRNOTAVAIL.toNat),
    ("ENETDOWN",        ENETDOWN.toNat),
    ("ENETUNREACH",     ENETUNREACH.toNat),
    ("ECONNABORTED",    ECONNABORTED.toNat),
    ("ECONNRESET",      ECONNRESET.toNat),
    ("ENOBUFS",         ENOBUFS.toNat),
    ("EISCONN",         EISCONN.toNat),
    ("ENOTCONN",        ENOTCONN.toNat),
    ("ETIMEDOUT",       ETIMEDOUT.toNat),
    ("ECONNREFUSED",    ECONNREFUSED.toNat),
    ("EHOSTDOWN",       EHOSTDOWN.toNat),
    ("EHOSTUNREACH",    EHOSTUNREACH.toNat),
    ("EALREADY",        EALREADY.toNat),
    ("EINPROGRESS",     EINPROGRESS.toNat)
  ]
  let sorted := entries.qsort fun a b => a.1 < b.1
  for (k, v) in sorted do
    IO.println s!"{k}={v}"

end Testing.Generators
