/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Arm64.Trusted.Process
import Arm64.Testing.Harness.SyscallExec

/-!
# Linux AArch64 `eventfd2` & `epoll` Syscall Regression Tests

Kernel-checked conformance, error-path, fail-closed trap, AArch64 16-byte `struct epoll_event`
ABI layout, and relational `execEpollPwaitRel` tests for `Arm64.Trusted.Syscalls.Fs.Eventpoll`
(`eventfd2 = 19`, `epoll_create1 = 20`, `epoll_ctl = 21`, `epoll_pwait = 22`), `eventfd`
8-byte `read`/`write`, `close` epoll-target cleanup (`FsState.removeEpollTarget`), `fcntl`,
and the end-to-end non-blocking `eventfd` + `epoll` lifecycle.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

public section

namespace Arm64.Testing.Regression.EventpollSyscalls

open Arm64

/-! ## Helpers & Fixtures -/

/-- Construct a running AArch64 `State` at `pc = 0x1000` with register arguments `X0..X5`. -/
def mkState (mem : Memory) (os : LinuxOsState)
    (x0 x1 x2 x3 x4 x5 : BitVec 64 := 0#64) : State :=
  let s : State := { pc := 0x1000#64, mem := mem, os := os }
  let s := s.writeReg64 .x0 x0
  let s := s.writeReg64 .x1 x1
  let s := s.writeReg64 .x2 x2
  let s := s.writeReg64 .x3 x3
  let s := s.writeReg64 .x4 x4
  s.writeReg64 .x5 x5

/-- Standard `FsState` with open `stdin` (`0`), `stdout` (`1`), and `stderr` (`2`). -/
def fsWithStdio : FsState :=
  let fs : FsState := {}
  let fs := fs.setFd 0#64 (some { accMode := .rdonly, kind := .stdio })
  let fs := fs.setFd 1#64 (some { accMode := .wronly, kind := .stdio })
  fs.setFd 2#64 (some { accMode := .wronly, kind := .stdio })

/-- 16-byte AArch64 `struct epoll_event` byte encoding (`events : u32` at `+0`, `pad : u32` at
    `+4`, `data : u64` at `+8`). -/
def epollEventBytesArm64 (events : BitVec 32) (pad : BitVec 32) (data : BitVec 64) :
    List (BitVec 8) :=
  leBytes32 events ++ leBytes32 pad ++ leBytes64 data

/-- RW page-backed memory at `0x2000` (`64` bytes). -/
def rwBufMem : Memory :=
  Mem.empty.mapZero 0x2000#64 64

/-! ## 1. AArch64 Syscall Numbers, UAPI Constants, & 16-byte `struct epoll_event` ABI -/

theorem eventpoll_nr_and_abi_values :
    SYS_EVENTFD2 = 19#64 ∧
    SYS_EPOLL_CREATE1 = 20#64 ∧
    SYS_EPOLL_CTL = 21#64 ∧
    SYS_EPOLL_PWAIT = 22#64 ∧
    EFD_SEMAPHORE = 0x1#32 ∧
    EFD_NONBLOCK = 0x800#32 ∧
    EFD_CLOEXEC = 0x80000#32 ∧
    EPOLL_CLOEXEC = 0x80000#32 ∧
    EPOLL_CTL_ADD = 1#32 ∧
    EPOLL_CTL_DEL = 2#32 ∧
    EPOLL_CTL_MOD = 3#32 ∧
    EPOLLIN = 0x1#32 ∧
    EPOLLOUT = 0x4#32 ∧
    EPOLLERR = 0x8#32 ∧
    EPOLLHUP = 0x10#32 ∧
    EPOLLRDHUP = 0x2000#32 ∧
    EPOLLET = 0x80000000#32 ∧
    epollEventSize arm64Abi = 16 ∧
    epollEventDataOff arm64Abi = 8#64 ∧
    epollEventSize { arm64Abi with epollEventLayout := .packed12 } = 12 ∧
    epollEventDataOff { arm64Abi with epollEventLayout := .packed12 } = 4#64 := by
  decide +kernel

/-- `writeEpollEvent` writes `events` at `+0` and `data` at `+8` while leaving `[+4..+8)`
    alignment padding untouched (matching Linux `epoll_put_uevent`). -/
def checkEpollEventLayout : Bool :=
  let sentinel : BitVec 32 := 0xdeadbeef#32
  let m0 := rwBufMem.writeBytes 0x2000#64 (epollEventBytesArm64 0#32 sentinel 0#64)
  let ev : EpollEvent := { events := EPOLLIN, data := 0x0123456789abcdef#64 }
  let m1 := writeEpollEvent arm64Abi m0 0x2000#64 ev
  m1.read32 0x2000#64 == EPOLLIN &&
  m1.read32 0x2004#64 == sentinel &&
  m1.read64 0x2008#64 == 0x0123456789abcdef#64 &&
  readEpollEvent arm64Abi m1 0x2000#64 == .ok ev

theorem epoll_event_layout_ok : checkEpollEventLayout = true := by
  decide +kernel

/-! ## 2. `eventfd2`, `read`, `write`, `fcntl`, & Error Paths -/

def checkEventfd2AndRw : Bool :=
  let os0 : LinuxOsState := { fs := fsWithStdio }
  let expectedEfd1 : FdEntry :=
    { accMode := .rdwr, cloexec := true, nonblock := true,
      kind := FdKind.eventfd { count := 1#64, semaphore := false } }
  -- Invalid flag bit -> -EINVAL
  let badFlag := execEventfd2 (mkState rwBufMem os0 0#64 0x2#64)
  -- Create non-blocking close-on-exec eventfd with upper 32 bits ignored in count
  let s1 := execEventfd2 (mkState rwBufMem os0 0x0000000100000005#64
    ((EFD_CLOEXEC ||| EFD_NONBLOCK).zeroExtend 64))
  -- Check fcntl F_GETFD (= 1) and F_GETFL (= O_RDWR | O_NONBLOCK, no O_LARGEFILE)
  let sGetFd := execFcntl (mkState rwBufMem s1.os 3#64 (F_GETFD_W32.zeroExtend 64))
  let sGetFl := execFcntl (mkState rwBufMem s1.os 3#64 (AsmCore.F_GETFL_W32.zeroExtend 64))
  -- Read with count < 8 -> -EINVAL
  let sShortRd := execRead (mkState rwBufMem s1.os 3#64 0x2000#64 4#64)
  -- Read 8 bytes -> returns 8, writes 5, resets counter to 0
  let sRd1 := execRead (mkState rwBufMem s1.os 3#64 0x2000#64 8#64)
  -- Read on zero counter with O_NONBLOCK -> -EAGAIN
  let sRdEmpty := execRead (mkState sRd1.mem sRd1.os 3#64 0x2000#64 8#64)
  -- Write count != 8 (both < 8 and > 8) -> -EINVAL (Linux 7.3 `fs/eventfd.c:254`)
  let sShortWr := execWrite (mkState sRd1.mem sRd1.os 3#64 0x2000#64 4#64)
  let mOne := rwBufMem.write64 0x2000#64 1#64
  let sLongWr := execWrite (mkState mOne sRd1.os 3#64 0x2000#64 16#64)
  -- Write ULLONG_MAX -> -EINVAL
  let mMax := rwBufMem.write64 0x2000#64 0xffffffffffffffff#64
  let sMaxWr := execWrite (mkState mMax sRd1.os 3#64 0x2000#64 8#64)
  -- Write 1 -> returns 8, counter becomes 1
  let sWr1 := execWrite (mkState mOne sRd1.os 3#64 0x2000#64 8#64)
  -- Write 0xfffffffffffffffe on counter = 1 (overflow) with O_NONBLOCK -> -EAGAIN
  let mOv := rwBufMem.write64 0x2000#64 0xfffffffffffffffe#64
  let sWrOv := execWrite (mkState mOv sWr1.os 3#64 0x2000#64 8#64)
  -- Semaphore mode eventfd: init count 2 -> two reads return 1 each, third returns -EAGAIN
  let sSem := execEventfd2 (mkState rwBufMem os0 2#64
    ((EFD_SEMAPHORE ||| EFD_NONBLOCK).zeroExtend 64))
  let sSemRd1 := execRead (mkState rwBufMem sSem.os 3#64 0x2000#64 8#64)
  let sSemRd2 := execRead (mkState sSemRd1.mem sSemRd1.os 3#64 0x2000#64 8#64)
  let sSemRd3 := execRead (mkState sSemRd2.mem sSemRd2.os 3#64 0x2000#64 8#64)
  badFlag.readReg64 .x0 == -EINVAL &&
  s1.status == .Running && s1.pc == 0x1004#64 && s1.readReg64 .x0 == 3#64 &&
  sGetFd.readReg64 .x0 == 1#64 &&
  sGetFl.readReg64 .x0 == (2#64 ||| O_NONBLOCK_W32.zeroExtend 64) &&
  sShortRd.readReg64 .x0 == -EINVAL &&
  sRd1.readReg64 .x0 == 8#64 && sRd1.mem.read64 0x2000#64 == 5#64 &&
  sRdEmpty.readReg64 .x0 == -EAGAIN &&
  sShortWr.readReg64 .x0 == -EINVAL &&
  sLongWr.readReg64 .x0 == -EINVAL &&
  sMaxWr.readReg64 .x0 == -EINVAL &&
  sWr1.readReg64 .x0 == 8#64 &&
  sWr1.os.fs.fds 3#64 == some expectedEfd1 &&
  sWrOv.readReg64 .x0 == -EAGAIN &&
  sSemRd1.readReg64 .x0 == 8#64 && sSemRd1.mem.read64 0x2000#64 == 1#64 &&
  sSemRd2.readReg64 .x0 == 8#64 && sSemRd2.mem.read64 0x2000#64 == 1#64 &&
  sSemRd3.readReg64 .x0 == -EAGAIN

theorem eventfd2_and_rw_ok : checkEventfd2AndRw = true := by
  decide +kernel

/-! ## 3. `epoll_create1`, `epoll_ctl`, `close` Cleanup, & Error Paths -/

def checkEpollCreateAndCtl : Bool :=
  let fs0 := (fsWithStdio.setFd 5#64 (some { accMode := .rdwr, kind := .localFile })).setFd
    6#64 (some { accMode := .rdonly, kind := .oPath })
  let os0 : LinuxOsState := { fs := fs0 }
  let expectedEpAdd : FdEntry :=
    { accMode := .rdwr, cloexec := true, nonblock := false,
      kind := FdKind.epoll { interest := [(4#64, { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := 0x42#64 })] } }
  let expectedEpMod : FdEntry :=
    { accMode := .rdwr, cloexec := true, nonblock := false,
      kind := FdKind.epoll { interest := [(4#64, { events := EPOLLIN ||| EPOLLOUT ||| EPOLLERR ||| EPOLLHUP, data := 0x99#64 })] } }
  let expectedEpEmpty : FdEntry :=
    { accMode := .rdwr, cloexec := true, nonblock := false,
      kind := FdKind.epoll { interest := [] } }
  -- Invalid flag -> -EINVAL
  let badCreate := execEpollCreate1 (mkState rwBufMem os0 1#64)
  -- Create epoll fd (allocates fd 3) and eventfd (allocates fd 4)
  let sEp := execEpollCreate1 (mkState rwBufMem os0 (EPOLL_CLOEXEC.zeroExtend 64))
  let sEfd := execEventfd2 (mkState rwBufMem sEp.os 0#64
    ((EFD_CLOEXEC ||| EFD_NONBLOCK).zeroExtend 64))
  -- read/write/fsync on epoll fd -> -EINVAL
  let sEpRd := execRead (mkState rwBufMem sEfd.os 3#64 0x2000#64 8#64)
  let sEpWr := execWrite (mkState rwBufMem sEfd.os 3#64 0x2000#64 8#64)
  let sEpSync := execFsync (mkState rwBufMem sEfd.os 3#64)
  -- Prepare event { events := EPOLLIN | EPOLLWAKEUP, data := 0x42 }
  let mEv := rwBufMem.writeBytes 0x2000#64
    (epollEventBytesArm64 (EPOLLIN ||| EPOLLWAKEUP) 0#32 0x42#64)
  -- Unreadable event on ADD -> -EFAULT
  let sAddFault := execEpollCtl (mkState Mem.empty sEfd.os 3#64 (EPOLL_CTL_ADD.zeroExtend 64) 4#64 0x2000#64)
  -- Non-pollable localFile target (fd 5) -> -EPERM
  let sAddFile := execEpollCtl (mkState mEv sEfd.os 3#64 (EPOLL_CTL_ADD.zeroExtend 64) 5#64 0x2000#64)
  -- O_PATH fd as epfd (fd 6) or target fd (fd 6) -> -EBADF (`fdget` rejects `FMODE_PATH`)
  let sEpOpath := execEpollCtl (mkState mEv sEfd.os 6#64 (EPOLL_CTL_ADD.zeroExtend 64) 4#64 0x2000#64)
  let sTfdOpath := execEpollCtl (mkState mEv sEfd.os 3#64 (EPOLL_CTL_ADD.zeroExtend 64) 6#64 0x2000#64)
  let sWaitOpath := execEpollPwaitDefault (mkState rwBufMem sEfd.os 6#64 0x2000#64 4#64 0#64 0#64 0#64)
  -- Self-registration (epfd == fd) -> -EINVAL
  let sAddSelf := execEpollCtl (mkState mEv sEfd.os 3#64 (EPOLL_CTL_ADD.zeroExtend 64) 3#64 0x2000#64)
  -- Non-epoll epfd (fd 4) -> -EINVAL
  let sNonEp := execEpollCtl (mkState mEv sEfd.os 4#64 (EPOLL_CTL_ADD.zeroExtend 64) 3#64 0x2000#64)
  -- ADD eventfd 4 to epoll 3 -> 0 (strips EPOLLWAKEUP, sets EPOLLERR | EPOLLHUP)
  let sAdd := execEpollCtl (mkState mEv sEfd.os 3#64 (EPOLL_CTL_ADD.zeroExtend 64) 4#64 0x2000#64)
  -- Duplicate ADD -> -EEXIST
  let sAddDup := execEpollCtl (mkState mEv sAdd.os 3#64 (EPOLL_CTL_ADD.zeroExtend 64) 4#64 0x2000#64)
  -- MOD eventfd 4 -> updates events & data
  let mEvMod := rwBufMem.writeBytes 0x2000#64
    (epollEventBytesArm64 (EPOLLIN ||| EPOLLOUT) 0#32 0x99#64)
  let sMod := execEpollCtl (mkState mEvMod sAdd.os 3#64 (EPOLL_CTL_MOD.zeroExtend 64) 4#64 0x2000#64)
  -- DEL with NULL event pointer (0) -> 0
  let sDel := execEpollCtl (mkState Mem.empty sMod.os 3#64 (EPOLL_CTL_DEL.zeroExtend 64) 4#64 0#64)
  -- DEL again -> -ENOENT
  let sDelAgain := execEpollCtl (mkState Mem.empty sDel.os 3#64 (EPOLL_CTL_DEL.zeroExtend 64) 4#64 0#64)
  -- close(efd) automatically removes efd from epoll 3's interest set
  let sCloseEfd := execClose (mkState mEv sAdd.os 4#64)
  -- EPOLLONESHOT fails closed with .Exception
  let mOneshot := rwBufMem.writeBytes 0x2000#64
    (epollEventBytesArm64 (EPOLLIN ||| EPOLLONESHOT) 0#32 0#64)
  let sOneshot := execEpollCtl (mkState mOneshot sEfd.os 3#64 (EPOLL_CTL_ADD.zeroExtend 64) 4#64 0x2000#64)
  badCreate.readReg64 .x0 == -EINVAL &&
  sEp.readReg64 .x0 == 3#64 && sEfd.readReg64 .x0 == 4#64 &&
  sEpRd.readReg64 .x0 == -EINVAL && sEpWr.readReg64 .x0 == -EINVAL && sEpSync.readReg64 .x0 == -EINVAL &&
  sAddFault.readReg64 .x0 == EFAULT_RET &&
  sAddFile.readReg64 .x0 == -EPERM &&
  sEpOpath.readReg64 .x0 == -EBADF &&
  sTfdOpath.readReg64 .x0 == -EBADF &&
  sWaitOpath.readReg64 .x0 == -EBADF &&
  sAddSelf.readReg64 .x0 == -EINVAL &&
  sNonEp.readReg64 .x0 == -EINVAL &&
  sAdd.readReg64 .x0 == 0#64 &&
  sAdd.os.fs.fds 3#64 == some expectedEpAdd &&
  sAddDup.readReg64 .x0 == -EEXIST &&
  sMod.readReg64 .x0 == 0#64 &&
  sMod.os.fs.fds 3#64 == some expectedEpMod &&
  sDel.readReg64 .x0 == 0#64 &&
  sDel.os.fs.fds 3#64 == some expectedEpEmpty &&
  sDelAgain.readReg64 .x0 == -ENOENT &&
  sCloseEfd.readReg64 .x0 == 0#64 &&
  sCloseEfd.os.fs.fds 3#64 == some expectedEpEmpty &&
  (match sOneshot.status with | .Exception _ => true | _ => false)

theorem epoll_create_and_ctl_ok : checkEpollCreateAndCtl = true := by
  decide +kernel

/-! ## 4. Relational `epoll_pwait` & Netpoll `eventfd` Wakeup Invariants -/

/-- State after registering a non-blocking `eventfd` (`fd 4`, initial counter `cnt`) on `epoll`
    (`fd 3`) with `EPOLLIN` and user cookie `data = 0`. -/
def netpollInitOs (cnt : BitVec 64) : LinuxOsState :=
  let epEntry : FdEntry :=
    { accMode := .rdwr, cloexec := true,
      kind := FdKind.epoll { interest := [(4#64, { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := 0#64 })] } }
  let efdEntry : FdEntry :=
    { accMode := .rdwr, cloexec := true, nonblock := true,
      kind := FdKind.eventfd { count := cnt, semaphore := false } }
  { fs := (fsWithStdio.setFd 3#64 (some epEntry)).setFd 4#64 (some efdEntry) }

/-- When `eventfd` counter is `0`, `epoll_pwait(..., timeout = 0)` deterministically returns `0`. -/
theorem epoll_pwait_zero_empty_eq (s' : State) :
    execEpollPwaitRel (mkState rwBufMem (netpollInitOs 0#64) 3#64 0x2000#64 128#64 0#64 0#64 0#64) s' →
    s'.status = .Running ∧ s'.readReg64 .x0 = 0#64 := by
  intro h
  let s0 := mkState rwBufMem (netpollInitOs 0#64) 3#64 0x2000#64 128#64 0#64 0#64 0#64
  change execEpollPwaitRel s0 s' at h
  let ep : EpollDesc := { interest := [(4#64, { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := 0#64 })] }
  have hx0 : s0.readReg64 .x0 = 3#64 := rfl
  have hx1 : s0.readReg64 .x1 = 0x2000#64 := rfl
  have hx2 : s0.readReg64 .x2 = 128#64 := rfl
  have hx3 : s0.readReg64 .x3 = 0#64 := rfl
  have hx4 : s0.readReg64 .x4 = 0#64 := rfl
  have hx5 : s0.readReg64 .x5 = 0#64 := rfl
  have hlk : s0.os.fs.lookupFd ((3#64).truncate 32) =
      FsResolve.ok (3#64, { accMode := .rdwr, cloexec := true, kind := FdKind.epoll ep }) := rfl
  have hsup : epollInterestSupported s0.os.fs ep = true := by decide +kernel
  have hlev : epollAllLevelEventfd s0.os.fs ep = true := by decide +kernel
  have hready : epollReadyEventfdEvents s0.os.fs ep = [] := by decide +kernel
  unfold execEpollPwaitRel AsmCore.execEpollPwaitRel at h
  dsimp only [arm64Args] at h
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hlk] at h
  dsimp only [] at h
  rw [hsup, hlev, hready] at h
  have hstep : ∃ perm : List EpollEvent,
      List.Perm perm [] ∧
      ValidEpollDelivery arm64Abi s0.mem s0.os 0x2000#64 (perm.take 128)
        (fun r => s' = applySyscallResult s0 r) := by
    simpa only [show (0#64 != 0#64) = false from rfl,
      show ((128#64).truncate 32).slt 1#32 = false from rfl,
      show ((128#64).truncate 32).toNat = 128 from rfl,
      show decide (128 > INT_MAX / epollEventSize arm64Abi) = false from rfl,
      show (!decide ((0x2000#64).toNat + 128 * epollEventSize arm64Abi ≤
        arm64Abi.userVaLimit.toNat)) = false from rfl,
      show ((0#64).truncate 32 == 0#32) = true from rfl,
      Bool.false_and, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h
  rcases hstep with ⟨perm, hperm, hdel⟩
  have hnil : perm = [] := (List.Perm.nil_eq hperm.symm).symm
  subst hnil
  unfold ValidEpollDelivery at hdel
  simp only [List.take_nil, List.isEmpty_nil, ↓reduceIte] at hdel
  subst hdel
  exact ⟨rfl, rfl⟩

/-- When `eventfd` counter is `1`, `epoll_pwait(..., timeout = 0)` deterministically writes
    `{ events := EPOLLIN, data := 0 }` at `0x2000` (`+0` and `+8`) and returns `1`. -/
theorem epoll_pwait_zero_ready_eq (s' : State) :
    execEpollPwaitRel (mkState rwBufMem (netpollInitOs 1#64) 3#64 0x2000#64 128#64 0#64 0#64 0#64) s' →
    s'.status = .Running ∧ s'.readReg64 .x0 = 1#64 ∧
    s'.mem.read32 0x2000#64 = EPOLLIN ∧ s'.mem.read64 0x2008#64 = 0#64 := by
  intro h
  let s0 := mkState rwBufMem (netpollInitOs 1#64) 3#64 0x2000#64 128#64 0#64 0#64 0#64
  change execEpollPwaitRel s0 s' at h
  let ep : EpollDesc := { interest := [(4#64, { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := 0#64 })] }
  have hx0 : s0.readReg64 .x0 = 3#64 := rfl
  have hx1 : s0.readReg64 .x1 = 0x2000#64 := rfl
  have hx2 : s0.readReg64 .x2 = 128#64 := rfl
  have hx3 : s0.readReg64 .x3 = 0#64 := rfl
  have hx4 : s0.readReg64 .x4 = 0#64 := rfl
  have hx5 : s0.readReg64 .x5 = 0#64 := rfl
  have hlk : s0.os.fs.lookupFd ((3#64).truncate 32) =
      FsResolve.ok (3#64, { accMode := .rdwr, cloexec := true, kind := FdKind.epoll ep }) := rfl
  have hsup : epollInterestSupported s0.os.fs ep = true := by decide +kernel
  have hlev : epollAllLevelEventfd s0.os.fs ep = true := by decide +kernel
  have hready : epollReadyEventfdEvents s0.os.fs ep = [{ events := EPOLLIN, data := 0#64 }] := by
    decide +kernel
  unfold execEpollPwaitRel AsmCore.execEpollPwaitRel at h
  dsimp only [arm64Args] at h
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hlk] at h
  dsimp only [] at h
  rw [hsup, hlev, hready] at h
  have hstep : ∃ perm : List EpollEvent,
      List.Perm perm [{ events := EPOLLIN, data := 0#64 }] ∧
      ValidEpollDelivery arm64Abi s0.mem s0.os 0x2000#64 (perm.take 128)
        (fun r => s' = applySyscallResult s0 r) := by
    simpa only [show (0#64 != 0#64) = false from rfl,
      show ((128#64).truncate 32).slt 1#32 = false from rfl,
      show ((128#64).truncate 32).toNat = 128 from rfl,
      show decide (128 > INT_MAX / epollEventSize arm64Abi) = false from rfl,
      show (!decide ((0x2000#64).toNat + 128 * epollEventSize arm64Abi ≤
        arm64Abi.userVaLimit.toNat)) = false from rfl,
      show ((0#64).truncate 32 == 0#32) = true from rfl,
      Bool.false_and, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h
  rcases hstep with ⟨perm, hperm, hdel⟩
  have hsing : perm = [{ events := EPOLLIN, data := 0#64 }] :=
    List.Perm.eq_singleton hperm
  subst hsing
  unfold ValidEpollDelivery at hdel
  have htake : ([({ events := EPOLLIN, data := 0#64 } : EpollEvent)]).take 128 =
      [{ events := EPOLLIN, data := 0#64 }] := rfl
  have hw : allEpollEventsWritable arm64Abi s0.mem 0x2000#64 1 = true := by decide +kernel
  rw [htake] at hdel
  simp only [List.isEmpty_cons, List.length_singleton, Bool.false_eq_true, ↓reduceIte, hw] at hdel
  subst hdel
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide +kernel

/-- For any single `eventfd` registered with `EPOLLIN` and `data = 0` (and `count ≠ ULLONG_MAX`),
    every event delivered by `ValidEpollBatch` has exact `events = EPOLLIN` and `data = 0`, and
    the batch length is at most `1`. -/
theorem validEpollBatch_netpollEventfd {cnt : BitVec 64} (hcnt : cnt ≠ 0xffffffffffffffff#64)
    {outEvents : List EpollEvent}
    (hb : ValidEpollBatch (netpollInitOs cnt).fs
      { interest := [(4#64, { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := 0#64 })] }
      outEvents) :
    outEvents = [] ∨ outEvents = [{ events := EPOLLIN, data := 0#64 }] := by
  rcases hb with ⟨chosen, hnodup, hmem, hpairs⟩
  cases chosen with
  | nil =>
    cases outEvents with
    | nil => exact Or.inl rfl
    | cons _ _ => cases hpairs
  | cons p ps =>
    have hp := hmem p (List.Mem.head _)
    simp only [List.mem_singleton] at hp
    subst hp
    cases ps with
    | cons q qs =>
      have hq := hmem q (List.Mem.tail _ (List.Mem.head _))
      simp only [List.mem_singleton] at hq
      subst hq
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, true_or, not_true_eq_false,
        false_and] at hnodup
    | nil =>
      cases outEvents with
      | nil => cases hpairs
      | cons ev rest =>
        cases rest with
        | cons _ _ => exact absurd hpairs.2 (by simp [ValidEpollPairs])
        | nil =>
          right
          rcases hpairs with ⟨hev, _⟩
          unfold ValidEpollEntryEvent at hev
          rcases hev with ⟨hdata, hne, hmask⟩
          have hfd4 : (netpollInitOs cnt).fs.fds 4#64 =
              some { accMode := .rdwr, cloexec := true, nonblock := true,
                     kind := FdKind.eventfd { count := cnt, semaphore := false } } := rfl
          rw [hfd4] at hmask
          simp only [beq_eq_false_iff_ne.mpr hcnt, Bool.false_eq_true, ↓reduceIte] at hmask
          have hallow : ((EPOLLIN ||| EPOLLERR ||| EPOLLHUP) &&& (EPOLLIN ||| EPOLLOUT ||| 0#32)) = EPOLLIN := by
            decide +kernel
          rw [hallow] at hmask
          have h1lsb : ∀ k : Nat, (EPOLLIN).getLsbD (k + 1) = false := by
            intro k
            simp [EPOLLIN, BitVec.getLsbD_ofNat, Nat.testBit_succ]
          have hhi : ∀ k : Nat, k + 1 < 32 → ev.events.getLsbD (k + 1) = false := by
            intro k hlt
            have hb := congrArg (fun x : BitVec 32 => x.getLsbD (k + 1)) hmask
            simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero,
              h1lsb k, hlt, decide_true, Bool.not_false, Bool.and_true] at hb
            exact hb
          have h0 : ev.events.getLsbD 0 = true := by
            cases h0 : ev.events.getLsbD 0 with
            | true => rfl
            | false =>
              exfalso; apply hne
              apply BitVec.eq_of_getLsbD_eq
              intro i hi
              cases i with
              | zero => simpa using h0
              | succ k => simpa using hhi k hi
          have hev_eq : ev.events = EPOLLIN := by
            apply BitVec.eq_of_getLsbD_eq
            intro i hi
            cases i with
            | zero => simpa [EPOLLIN] using h0
            | succ k => rw [hhi k hi, h1lsb k]
          cases ev; simp_all

/-- Infinite timeout (`timeout = -1`) `epoll_pwait` never returns `0`. -/
theorem epoll_pwait_infinite_never_zero (s' : State) :
    execEpollPwaitRel (mkState rwBufMem (netpollInitOs 0#64) 3#64 0x2000#64 128#64
      0xffffffffffffffff#64 0#64 0#64) s' →
    s'.readReg64 .x0 ≠ 0#64 := by
  intro h
  let s0 := mkState rwBufMem (netpollInitOs 0#64) 3#64 0x2000#64 128#64
    0xffffffffffffffff#64 0#64 0#64
  change execEpollPwaitRel s0 s' at h
  let ep : EpollDesc := { interest := [(4#64, { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := 0#64 })] }
  have hx0 : s0.readReg64 .x0 = 3#64 := rfl
  have hx1 : s0.readReg64 .x1 = 0x2000#64 := rfl
  have hx2 : s0.readReg64 .x2 = 128#64 := rfl
  have hx3 : s0.readReg64 .x3 = 0xffffffffffffffff#64 := rfl
  have hx4 : s0.readReg64 .x4 = 0#64 := rfl
  have hx5 : s0.readReg64 .x5 = 0#64 := rfl
  have hlk : s0.os.fs.lookupFd ((3#64).truncate 32) =
      FsResolve.ok (3#64, { accMode := .rdwr, cloexec := true, kind := FdKind.epoll ep }) := rfl
  have hsup : epollInterestSupported s0.os.fs ep = true := by decide +kernel
  unfold execEpollPwaitRel AsmCore.execEpollPwaitRel at h
  dsimp only [arm64Args] at h
  rw [hx0, hx1, hx2, hx3, hx4, hx5, hlk] at h
  dsimp only [] at h
  rw [hsup] at h
  have hstep :
      s' = applySyscallResult s0 (AsmCore.SyscallResult.retVal s0.mem s0.os (-EINTR)) ∨
      ∃ outEvents : List EpollEvent,
        1 ≤ outEvents.length ∧
        outEvents.length ≤ 128 ∧
        ValidEpollBatch s0.os.fs ep outEvents ∧
        ValidEpollDelivery arm64Abi s0.mem s0.os 0x2000#64 outEvents
          (fun r => s' = applySyscallResult s0 r) := by
    simpa only [show (0#64 != 0#64) = false from rfl,
      show ((128#64).truncate 32).slt 1#32 = false from rfl,
      show ((128#64).truncate 32).toNat = 128 from rfl,
      show decide (128 > INT_MAX / epollEventSize arm64Abi) = false from rfl,
      show (!decide ((0x2000#64).toNat + 128 * epollEventSize arm64Abi ≤
        arm64Abi.userVaLimit.toNat)) = false from rfl,
      show ((0xffffffffffffffff#64).truncate 32 == 0#32) = false from rfl,
      show (!((0xffffffffffffffff#64).truncate 32).slt 0#32) = false from rfl,
      Bool.false_and, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using h
  rcases hstep with rfl | ⟨outEvents, hge1, hle, _, hdel⟩
  · decide +kernel
  · unfold ValidEpollDelivery at hdel
    have hne : outEvents.isEmpty = false := by
      cases outEvents with
      | nil => simp at hge1
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hdel
    split at hdel
    · subst hdel
      intro hz
      have hret :
          (applySyscallResult s0
            (AsmCore.SyscallResult.retVal (writeEpollEvents arm64Abi s0.mem 0x2000#64 outEvents)
              s0.os (BitVec.ofNat 64 outEvents.length))).readReg64 .x0 =
            BitVec.ofNat 64 outEvents.length := by
        simp [AsmCore.SyscallResult.retVal, CpuState.readReg64,
          RegFile.read, RegFile.write]
      rw [hret] at hz
      have hnat := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at hnat
      omega
    · split at hdel
      · subst hdel; decide +kernel
      · subst hdel; decide +kernel

/-! ## 5. End-to-End `Syscall.standard` / `execSyscallDefault` Lifecycle -/

private def mkSvcState (mem : Memory) (os : LinuxOsState) (nr : BitVec 64)
    (x0 x1 x2 x3 x4 x5 : BitVec 64 := 0#64) : State :=
  (mkState mem os x0 x1 x2 x3 x4 x5).writeReg64 .x8 nr

/-- Full non-blocking `epoll` + `eventfd` lifecycle executed through `execSyscallDefault`:
    `epoll_create1` -> `eventfd2` -> `epoll_ctl(ADD)` -> `epoll_pwait(0)` (empty) ->
    `write(efd, 1)` -> `epoll_pwait(0)` (`{EPOLLIN, 0}`) -> `read(efd)` (`1`) ->
    `read(efd)` (`-EAGAIN`) -> `close(efd)` -> `close(epfd)`. -/
def checkNetpollLifecycle : Bool :=
  let os0 : LinuxOsState := { fs := fsWithStdio }
  -- 1. epoll_create1(EPOLL_CLOEXEC) -> fd 3
  let s1 := execSyscallDefault
    (mkSvcState rwBufMem os0 SYS_EPOLL_CREATE1 (EPOLL_CLOEXEC.zeroExtend 64))
  let epfd := s1.readReg64 .x0
  -- 2. eventfd2(0, EFD_CLOEXEC | EFD_NONBLOCK) -> fd 4
  let s2 := execSyscallDefault
    (mkSvcState rwBufMem s1.os SYS_EVENTFD2 0#64 ((EFD_CLOEXEC ||| EFD_NONBLOCK).zeroExtend 64))
  let efd := s2.readReg64 .x0
  -- 3. epoll_ctl(epfd, EPOLL_CTL_ADD, efd, &{ events := EPOLLIN, data := 0 }) -> 0
  let mEv := rwBufMem.writeBytes 0x2000#64 (epollEventBytesArm64 EPOLLIN 0#32 0#64)
  let s3 := execSyscallDefault
    (mkSvcState mEv s2.os SYS_EPOLL_CTL epfd (EPOLL_CTL_ADD.zeroExtend 64) efd 0x2000#64)
  -- 4. epoll_pwait(epfd, 0x2010, 4, 0, NULL, 0) -> 0 (not ready)
  let s4 := execSyscallDefault
    (mkSvcState mEv s3.os SYS_EPOLL_PWAIT epfd 0x2010#64 4#64 0#64 0#64 0#64)
  -- 5. write(efd, &1, 8) -> 8 (wakes poll)
  let mOne := rwBufMem.writeBytes 0x2000#64 (leBytes64 1#64)
  let s5 := execSyscallDefault
    (mkSvcState mOne s4.os SYS_WRITE efd 0x2000#64 8#64)
  -- 6. epoll_pwait(epfd, 0x2010, 4, 0, NULL, 0) -> 1, writes { EPOLLIN, 0 } at 0x2010
  let s6 := execSyscallDefault
    (mkSvcState mOne s5.os SYS_EPOLL_PWAIT epfd 0x2010#64 4#64 0#64 0#64 0#64)
  -- 7. read(efd, &buf, 8) -> 8, drains counter (1 -> 0)
  let s7 := execSyscallDefault
    (mkSvcState rwBufMem s6.os SYS_READ efd 0x2020#64 8#64)
  -- 8. read(efd, &buf, 8) -> -EAGAIN
  let s8 := execSyscallDefault
    (mkSvcState rwBufMem s7.os SYS_READ efd 0x2020#64 8#64)
  -- 9. close(efd) -> 0 (also removes efd from epfd interest set)
  let s9 := execSyscallDefault (mkSvcState rwBufMem s8.os SYS_CLOSE efd)
  -- 10. close(epfd) -> 0
  let s10 := execSyscallDefault (mkSvcState rwBufMem s9.os SYS_CLOSE epfd)
  epfd == 3#64 && efd == 4#64 &&
  s3.readReg64 .x0 == 0#64 &&
  s4.readReg64 .x0 == 0#64 &&
  s5.readReg64 .x0 == 8#64 &&
  s6.readReg64 .x0 == 1#64 &&
  s6.mem.read32 0x2010#64 == EPOLLIN &&
  s6.mem.read64 0x2018#64 == 0#64 &&
  s7.readReg64 .x0 == 8#64 &&
  s7.mem.read64 0x2020#64 == 1#64 &&
  s8.readReg64 .x0 == -EAGAIN &&
  s9.readReg64 .x0 == 0#64 &&
  (match s9.os.fs.fds epfd with | some d => d.kind == FdKind.epoll {} | none => false) &&
  s10.readReg64 .x0 == 0#64 &&
  s10.os.fs.fds epfd == none && s10.os.fs.fds efd == none

theorem netpoll_lifecycle_ok : checkNetpollLifecycle = true := by
  decide +kernel

/-- Pollable socket readiness permits `EPOLLPRI`, `EPOLLRDNORM`, `EPOLLRDBAND`, `EPOLLWRNORM`,
    `EPOLLWRBAND`, and `EPOLLMSG` when registered (in addition to `EPOLLIN`/`EPOLLOUT`/`EPOLLRDHUP`
    and always-allowed `EPOLLERR`/`EPOLLHUP`), while rejecting unregistered `EPOLLRDNORM`. -/
theorem validEpollEntryEvent_socket_rdnorm_pri :
    let fs := fsWithStdio.setFd 5#64 (some { accMode := .rdwr, kind := .socket (.unix .stream) })
    let regAll : EpollEvent :=
      { events := EPOLLIN ||| EPOLLPRI ||| EPOLLOUT ||| EPOLLRDNORM ||| EPOLLRDBAND |||
                  EPOLLWRNORM ||| EPOLLWRBAND ||| EPOLLMSG ||| EPOLLRDHUP ||| EPOLLERR ||| EPOLLHUP
        data := 0x77#64 }
    let regInOnly : EpollEvent := { events := EPOLLIN ||| EPOLLERR ||| EPOLLHUP, data := 0x77#64 }
    ValidEpollEntryEvent fs 5#64 regAll { events := EPOLLIN ||| EPOLLRDNORM ||| EPOLLPRI, data := 0x77#64 } ∧
    ValidEpollEntryEvent fs 5#64 regAll { events := EPOLLWRNORM ||| EPOLLWRBAND ||| EPOLLRDBAND ||| EPOLLMSG, data := 0x77#64 } ∧
    ¬ ValidEpollEntryEvent fs 5#64 regInOnly { events := EPOLLRDNORM, data := 0x77#64 } := by
  dsimp only
  have hfd5 : (fsWithStdio.setFd 5#64 (some { accMode := .rdwr, kind := .socket (.unix .stream) })).fds 5#64 =
      some { accMode := .rdwr, kind := .socket (.unix .stream) } := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨rfl, by decide, ?_⟩
    rw [hfd5]
    exact ⟨rfl, by decide⟩
  · refine ⟨rfl, by decide, ?_⟩
    rw [hfd5]
    exact ⟨rfl, by decide⟩
  · intro h
    rcases h with ⟨_, _, hmask⟩
    rw [hfd5] at hmask
    exact absurd hmask.2 (by decide)

/-- `epoll_pwait` on an `O_PATH` descriptor returns `-EBADF` (even before checking `maxevents`),
    matching `fs/eventpoll.c:2814-2816` (`CLASS(fd, f)` -> `fdget` rejecting `FMODE_PATH`). -/
theorem epoll_pwait_opath_ebadf (s' : State) :
    let os := { fs := fsWithStdio.setFd 6#64 (some { accMode := .rdonly, kind := .oPath }) : LinuxOsState }
    execEpollPwaitRel (mkState rwBufMem os 6#64 0x2000#64 0#64 0#64 0#64 0#64) s' →
    s'.status = .Running ∧ s'.readReg64 .x0 = -EBADF := by
  intro os h
  let s0 := mkState rwBufMem os 6#64 0x2000#64 0#64 0#64 0#64 0#64
  change execEpollPwaitRel s0 s' at h
  have hx0 : s0.readReg64 .x0 = 6#64 := rfl
  have hx4 : s0.readReg64 .x4 = 0#64 := rfl
  have hx5 : s0.readReg64 .x5 = 0#64 := rfl
  have hlk : s0.os.fs.lookupFd ((6#64).truncate 32) =
      FsResolve.ok (6#64, { accMode := .rdonly, kind := .oPath }) := rfl
  unfold execEpollPwaitRel AsmCore.execEpollPwaitRel at h
  dsimp only [arm64Args] at h
  rw [hx0, hx4, hx5, hlk] at h
  simp only [show (0#64 != 0#64) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  subst h
  exact ⟨rfl, rfl⟩

/-- FS-#4 & FS-#2: `pwrite64` on `.epoll` returns `-ESPIPE` (while `write` still returns `-EINVAL`),
    and `readv`/`writev` on `.eventfd` returns `0` when `vlen = 0` or total iovec length is `0`,
    trapping fail-closed on non-zero vectored I/O instead of returning `-EINVAL`. -/
def checkEpollPwriteAndEventfdRwv : Bool :=
  let os0 : LinuxOsState := { fs := fsWithStdio }
  let sEp := execSyscallDefault (mkSvcState rwBufMem os0 SYS_EPOLL_CREATE1 0#64)
  let epfd := sEp.readReg64 .x0
  let sEfd := execSyscallDefault (mkSvcState rwBufMem sEp.os SYS_EVENTFD2 1#64 0#64)
  let efd := sEfd.readReg64 .x0
  -- FS-#4: pwrite64 on .epoll returns -ESPIPE, write on .epoll returns -EINVAL
  let sPwrite := execSyscallDefault (mkSvcState rwBufMem sEfd.os SYS_PWRITE64 epfd 0x2000#64 8#64 0#64)
  let sWrite := execSyscallDefault (mkSvcState rwBufMem sEfd.os SYS_WRITE epfd 0x2000#64 8#64)
  -- FS-#2: readv/writev on .eventfd
  let iovZeroMem := rwBufMem.writeBytes 0x2010#64 (leBytes64 0x2000#64 ++ leBytes64 0#64)
  let iovEightMem := rwBufMem.writeBytes 0x2010#64 (leBytes64 0x2000#64 ++ leBytes64 8#64)
  let sReadv0 := execSyscallDefault (mkSvcState rwBufMem sEfd.os SYS_READV efd 0x2010#64 0#64)
  let sWritev0 := execSyscallDefault (mkSvcState rwBufMem sEfd.os SYS_WRITEV efd 0x2010#64 0#64)
  let sReadvTot0 := execSyscallDefault (mkSvcState iovZeroMem sEfd.os SYS_READV efd 0x2010#64 1#64)
  let sWritevTot0 := execSyscallDefault (mkSvcState iovZeroMem sEfd.os SYS_WRITEV efd 0x2010#64 1#64)
  let sReadvNz := execSyscallDefault (mkSvcState iovEightMem sEfd.os SYS_READV efd 0x2010#64 1#64)
  let sWritevNz := execSyscallDefault (mkSvcState iovEightMem sEfd.os SYS_WRITEV efd 0x2010#64 1#64)
  sPwrite.status == .Running && sPwrite.readReg64 .x0 == -ESPIPE &&
  sWrite.status == .Running && sWrite.readReg64 .x0 == -EINVAL &&
  sReadv0.status == .Running && sReadv0.readReg64 .x0 == 0#64 &&
  sWritev0.status == .Running && sWritev0.readReg64 .x0 == 0#64 &&
  sReadvTot0.status == .Running && sReadvTot0.readReg64 .x0 == 0#64 &&
  sWritevTot0.status == .Running && sWritevTot0.readReg64 .x0 == 0#64 &&
  sReadvNz.status == .Exception "unmodeled readv/writev on eventfd" &&
  sWritevNz.status == .Exception "unmodeled readv/writev on eventfd"

theorem epoll_pwrite_espipe_and_eventfd_rwv_ok : checkEpollPwriteAndEventfdRwv = true := by
  decide +kernel

end Arm64.Testing.Regression.EventpollSyscalls
