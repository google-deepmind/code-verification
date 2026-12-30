/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Arm64.Trusted.Process

/-!
# Syscall Family Dispatch Equivalence and Bundle Regression Tests

Proves pointwise equivalence between table-driven `Syscall.standard` (`Syscall.dispatch
Syscall.standardTable`) and a reference 57-way `if`/`else if` dispatch, together with exact Linux
AArch64 syscall-number checks, positive dispatch theorems, and fail-closed trap checks for all
syscall bundles (`Syscall.stdioCli`, `Syscall.fileIo`, `Syscall.poll`, `Syscall.alloc`, and
`Syscall.net`).
-/

@[expose] public section

namespace Arm64.Testing.Regression.SyscallFamilies

open Arm64

/-- Reference 57-syscall relational `if`/`else if` dispatch corresponding to `Syscall.standard`. -/
def legacySyscallRel (s s' : State) : Prop :=
  let nr := s.readReg64 Reg.x8
  if nr == SYS_IOCTL then SvcRel.ofFn execIoctl s s'
  else if nr == SYS_UNLINKAT then SvcRel.ofFn execUnlinkat s s'
  else if nr == SYS_RENAMEAT then SvcRel.ofFn execRenameat s s'
  else if nr == SYS_FTRUNCATE then SvcRel.ofFn execFtruncate s s'
  else if nr == SYS_OPENAT then SvcRel.ofFn execOpenat s s'
  else if nr == SYS_CLOSE then SvcRel.ofFn execClose s s'
  else if nr == SYS_LSEEK then SvcRel.ofFn execLseek s s'
  else if nr == SYS_READ then execReadRel s s'
  else if nr == SYS_WRITE then SvcRel.ofFn execWrite s s'
  else if nr == SYS_READV then SvcRel.ofFn execReadv s s'
  else if nr == SYS_WRITEV then SvcRel.ofFn execWritev s s'
  else if nr == SYS_PREAD64 then execPread64Rel s s'
  else if nr == SYS_PWRITE64 then SvcRel.ofFn execPwrite64 s s'
  else if nr == SYS_PPOLL then execPpollRel s s'
  else if nr == SYS_FSTAT then SvcRel.ofFn execFstat s s'
  else if nr == SYS_FSYNC then SvcRel.ofFn execFsync s s'
  else if nr == SYS_RENAMEAT2 then SvcRel.ofFn execRenameat2 s s'
  else if nr == SYS_MKDIRAT then SvcRel.ofFn execMkdirat s s'
  else if nr == SYS_SYMLINKAT then SvcRel.ofFn execSymlinkat s s'
  else if nr == SYS_FALLOCATE then SvcRel.ofFn execFallocate s s'
  else if nr == SYS_FCHMOD then SvcRel.ofFn execFchmod s s'
  else if nr == SYS_FCHMODAT then SvcRel.ofFn execFchmodat s s'
  else if nr == SYS_GETDENTS64 then execGetdents64Rel s s'
  else if nr == SYS_READLINKAT then execReadlinkatRel s s'
  else if nr == SYS_UTIMENSAT then SvcRel.ofFn execUtimensat s s'
  else if nr == SYS_STATX then SvcRel.ofFn execStatx s s'
  else if nr == SYS_OPENAT2 then SvcRel.ofFn execOpenat2 s s'
  else if nr == SYS_CLOCK_GETTIME then execClockGettimeRel s s'
  else if nr == SYS_BRK then SvcRel.ofFn execBrk s s'
  else if nr == SYS_MUNMAP then SvcRel.ofFn execMunmap s s'
  else if nr == SYS_MREMAP then execMremapRel s s'
  else if nr == SYS_MMAP then execMmapRel s s'
  else if nr == SYS_MPROTECT then SvcRel.ofFn execMprotect s s'
  else if nr == SYS_MADVISE then execMadviseRel s s'
  else if nr == SYS_GETRANDOM then execGetrandomRel s s'
  else if nr == SYS_EXIT || nr == SYS_EXIT_GROUP then
    SvcRel.ofFn execExit s s'
  else if nr == SYS_SET_TID_ADDRESS then SvcRel.ofFn execSetTidAddress s s'
  else if nr == SYS_FUTEX then SvcRel.ofFn execFutex s s'
  else if nr == SYS_SCHED_GETAFFINITY then execSchedGetaffinityRel s s'
  else if nr == SYS_FCNTL then SvcRel.ofFn execFcntl s s'
  else if nr == SYS_GETPID || nr == SYS_GETTID then SvcRel.ofFn execGetpid s s'
  else if nr == SYS_SIGALTSTACK then SvcRel.ofFn execSigaltstack s s'
  else if nr == SYS_RT_SIGPROCMASK then SvcRel.ofFn execRtSigprocmask s s'
  else if nr == SYS_RT_SIGACTION then SvcRel.ofFn execRtSigaction s s'
  else if nr == SYS_TKILL then SvcRel.ofFn execTkill s s'
  else if nr == SYS_TGKILL then SvcRel.ofFn execTgkill s s'
  else if nr == SYS_SOCKET then SvcRel.ofFn execSocket s s'
  else if nr == SYS_CONNECT then execConnectRel s s'
  else if nr == SYS_SENDTO then execSendtoRel s s'
  else if nr == SYS_RECVFROM then execRecvfromRel s s'
  else if nr == SYS_SETSOCKOPT then SvcRel.ofFn execSetsockopt s s'
  else if nr == SYS_GETSOCKOPT then execGetsockoptRel s s'
  else if nr == SYS_SHUTDOWN then execShutdownRel s s'
  else if nr == SYS_UMASK then SvcRel.ofFn execUmask s s'
  else if nr == SYS_FCHDIR then SvcRel.ofFn execFchdir s s'
  else if nr == SYS_EVENTFD2 then SvcRel.ofFn execEventfd2 s s'
  else if nr == SYS_EPOLL_CREATE1 then SvcRel.ofFn execEpollCreate1 s s'
  else if nr == SYS_EPOLL_CTL then SvcRel.ofFn execEpollCtl s s'
  else if nr == SYS_EPOLL_PWAIT then execEpollPwaitRel s s'
  else if nr == SYS_NEWFSTATAT then SvcRel.ofFn execNewfstatat s s'
  else if nr == SYS_SCHED_YIELD then SvcRel.ofFn execSchedYield s s'
  else if nr == SYS_PRCTL then execPrctlRel s s'
  else
    s' = s.setStatus (.Exception "unmodeled syscall (svc)")

private theorem mem_and_key_of_find?_eq_some (nr : BitVec 64) :
    ∀ (l : List (BitVec 64 × Nat)) (p : BitVec 64 × Nat),
      l.find? (·.1 == nr) = some p → p ∈ l ∧ p.1 = nr
  | [], _, h => by cases h
  | hd :: tl, p, h => by
    simp only [List.find?] at h
    cases heq : (hd.1 == nr) with
    | true =>
      rw [heq] at h; cases h
      exact ⟨List.mem_cons_self, beq_iff_eq.mp heq⟩
    | false =>
      rw [heq] at h
      have ⟨hm, hk⟩ := mem_and_key_of_find?_eq_some nr tl p h
      exact ⟨List.mem_cons_of_mem hd hm, hk⟩

private theorem find?_eq_of_all_agree (l1 l2 : List (BitVec 64 × Nat))
    (h12 : l1.all (fun p => l2.find? (·.1 == p.1) == some p) = true)
    (h21 : l2.all (fun p => l1.find? (·.1 == p.1) == some p) = true)
    (nr : BitVec 64) :
    l1.find? (·.1 == nr) = l2.find? (·.1 == nr) := by
  cases hf1 : l1.find? (·.1 == nr) with
  | some p =>
    have ⟨hmem, hkey⟩ := mem_and_key_of_find?_eq_some nr l1 p hf1
    have hagree := List.all_eq_true.mp h12 p hmem
    rw [hkey] at hagree
    exact (beq_iff_eq.mp hagree).symm
  | none =>
    cases hf2 : l2.find? (·.1 == nr) with
    | none => rfl
    | some q =>
      have ⟨hmem, hkey⟩ := mem_and_key_of_find?_eq_some nr l2 q hf2
      have hagree := List.all_eq_true.mp h21 q hmem
      rw [hkey, hf1] at hagree
      cases hagree

private theorem find?_map_snd {α : Type} (l : List (BitVec 64 × Nat)) (f : Nat → α)
    (nr : BitVec 64) :
    (l.map fun p => (p.1, f p.2)).find? (·.1 == nr) =
      (l.find? (·.1 == nr)).map fun p => (p.1, f p.2) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?]
    cases hd.1 == nr <;> simp [ih]

private def evalDispatch (l : List (BitVec 64 × Syscall.SyscallRel)) (nr : BitVec 64)
    (s s' : State) (unmodeled : Syscall.SyscallRel) : Prop :=
  match l.find? (·.1 == nr) with
  | some (_, h) => h s s'
  | none => unmodeled s s'

private theorem evalDispatch_nil (nr : BitVec 64) (s s' : State)
    (unmodeled : Syscall.SyscallRel) :
    evalDispatch [] nr s s' unmodeled = unmodeled s s' := rfl

private theorem evalDispatch_cons (k nr : BitVec 64) (v : Syscall.SyscallRel)
    (rest : List (BitVec 64 × Syscall.SyscallRel)) (s s' : State)
    (unmodeled : Syscall.SyscallRel) :
    evalDispatch ((k, v) :: rest) nr s s' unmodeled =
      if nr == k then v s s' else evalDispatch rest nr s s' unmodeled := by
  unfold evalDispatch
  simp only [List.find?]
  by_cases h : k = nr
  · subst h; simp
  · have h1 : (k == nr) = false := beq_eq_false_iff_ne.mpr h
    have h2 : (nr == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    simp [h1, h2]

private theorem ite_or_eq (b1 b2 : Bool) (t e : Prop) :
    (if (b1 || b2) = true then t else e) =
      (if b1 = true then t else if b2 = true then t else e) := by
  cases b1 <;> cases b2 <;> rfl

/-- Index-tagged key order matching `Syscall.standardTable`. -/
private def standardIdxTable : List (BitVec 64 × Nat) :=
  [(SYS_READ, 0), (SYS_WRITE, 1), (SYS_READV, 2), (SYS_WRITEV, 3),
   (SYS_EXIT, 4), (SYS_EXIT_GROUP, 4),
   (SYS_FCNTL, 5), (SYS_IOCTL, 6), (SYS_UNLINKAT, 7), (SYS_RENAMEAT, 8), (SYS_FTRUNCATE, 9),
   (SYS_FCHDIR, 54),
   (SYS_OPENAT, 10), (SYS_CLOSE, 11), (SYS_LSEEK, 12), (SYS_PREAD64, 13), (SYS_PWRITE64, 14),
   (SYS_NEWFSTATAT, 59), (SYS_FSTAT, 15), (SYS_FSYNC, 16), (SYS_RENAMEAT2, 17),
   (SYS_MKDIRAT, 18), (SYS_SYMLINKAT, 19), (SYS_FALLOCATE, 20),
   (SYS_FCHMOD, 21), (SYS_FCHMODAT, 22), (SYS_GETDENTS64, 23),
   (SYS_READLINKAT, 24), (SYS_UTIMENSAT, 25), (SYS_UMASK, 53), (SYS_STATX, 26), (SYS_OPENAT2, 27),
   (SYS_PPOLL, 28),
   (SYS_EVENTFD2, 55), (SYS_EPOLL_CREATE1, 56), (SYS_EPOLL_CTL, 57), (SYS_EPOLL_PWAIT, 58),
   (SYS_BRK, 29), (SYS_MUNMAP, 30), (SYS_MREMAP, 31), (SYS_MMAP, 32),
   (SYS_MPROTECT, 33), (SYS_MADVISE, 34),
   (SYS_TKILL, 35), (SYS_TGKILL, 36), (SYS_SIGALTSTACK, 37),
   (SYS_RT_SIGACTION, 38), (SYS_RT_SIGPROCMASK, 39),
   (SYS_CLOCK_GETTIME, 40),
   (SYS_GETRANDOM, 41),
   (SYS_SET_TID_ADDRESS, 42), (SYS_FUTEX, 43), (SYS_SCHED_GETAFFINITY, 44),
   (SYS_SCHED_YIELD, 60), (SYS_PRCTL, 61),
   (SYS_GETPID, 45), (SYS_GETTID, 45),
   (SYS_SOCKET, 46), (SYS_CONNECT, 47), (SYS_SENDTO, 48),
   (SYS_RECVFROM, 49), (SYS_SETSOCKOPT, 50), (SYS_GETSOCKOPT, 51), (SYS_SHUTDOWN, 52)]

/-- Index-tagged key order matching the `if`/`else if` chain of `legacySyscallRel`. -/
private def legacyIdxTable : List (BitVec 64 × Nat) :=
  [(SYS_IOCTL, 6), (SYS_UNLINKAT, 7), (SYS_RENAMEAT, 8), (SYS_FTRUNCATE, 9),
   (SYS_OPENAT, 10), (SYS_CLOSE, 11), (SYS_LSEEK, 12),
   (SYS_READ, 0), (SYS_WRITE, 1), (SYS_READV, 2), (SYS_WRITEV, 3),
   (SYS_PREAD64, 13), (SYS_PWRITE64, 14), (SYS_PPOLL, 28), (SYS_FSTAT, 15),
   (SYS_FSYNC, 16), (SYS_RENAMEAT2, 17),
   (SYS_MKDIRAT, 18), (SYS_SYMLINKAT, 19), (SYS_FALLOCATE, 20),
   (SYS_FCHMOD, 21), (SYS_FCHMODAT, 22), (SYS_GETDENTS64, 23),
   (SYS_READLINKAT, 24), (SYS_UTIMENSAT, 25), (SYS_STATX, 26), (SYS_OPENAT2, 27),
   (SYS_CLOCK_GETTIME, 40),
   (SYS_BRK, 29), (SYS_MUNMAP, 30), (SYS_MREMAP, 31), (SYS_MMAP, 32),
   (SYS_MPROTECT, 33), (SYS_MADVISE, 34),
   (SYS_GETRANDOM, 41),
   (SYS_EXIT, 4), (SYS_EXIT_GROUP, 4),
   (SYS_SET_TID_ADDRESS, 42), (SYS_FUTEX, 43), (SYS_SCHED_GETAFFINITY, 44),
   (SYS_FCNTL, 5),
   (SYS_GETPID, 45), (SYS_GETTID, 45),
   (SYS_SIGALTSTACK, 37), (SYS_RT_SIGPROCMASK, 39), (SYS_RT_SIGACTION, 38),
   (SYS_TKILL, 35), (SYS_TGKILL, 36),
   (SYS_SOCKET, 46), (SYS_CONNECT, 47), (SYS_SENDTO, 48),
   (SYS_RECVFROM, 49), (SYS_SETSOCKOPT, 50), (SYS_GETSOCKOPT, 51), (SYS_SHUTDOWN, 52),
   (SYS_UMASK, 53), (SYS_FCHDIR, 54),
   (SYS_EVENTFD2, 55), (SYS_EPOLL_CREATE1, 56), (SYS_EPOLL_CTL, 57), (SYS_EPOLL_PWAIT, 58),
   (SYS_NEWFSTATAT, 59), (SYS_SCHED_YIELD, 60), (SYS_PRCTL, 61)]

private theorem standardIdxTable_find?_eq_legacyIdxTable_find? (nr : BitVec 64) :
    standardIdxTable.find? (·.1 == nr) = legacyIdxTable.find? (·.1 == nr) :=
  find?_eq_of_all_agree standardIdxTable legacyIdxTable
    (by decide +kernel) (by decide +kernel) nr

set_option maxHeartbeats 400000 in
private theorem dispatch_standard_eq_ite (s s' : State) (nr : BitVec 64)
    (f_read f_write f_readv f_writev f_exit
     f_fcntl f_ioctl f_unlinkat f_renameat f_ftruncate
     f_openat f_close f_lseek f_pread64 f_pwrite64 f_fstat
     f_fsync f_renameat2
     f_mkdirat f_symlinkat f_fallocate
     f_fchmod f_fchmodat f_getdents64 f_readlinkat
     f_utimensat f_statx f_openat2
     f_ppoll
     f_eventfd2 f_epollCreate1 f_epollCtl f_epollPwait
     f_brk f_munmap f_mremap f_mmap f_mprotect f_madvise
     f_tkill f_tgkill f_sigaltstack f_rtSigaction f_rtSigprocmask
     f_clockGettime f_getrandom
     f_setTidAddress f_futex f_schedGetaffinity f_getpid
     f_socket f_connect f_sendto f_recvfrom f_setsockopt f_getsockopt f_shutdown
     f_umask f_fchdir f_newfstatat f_schedYield f_prctl
     f_unmodeled : Syscall.SyscallRel) :
    (match
      ([(SYS_READ, f_read), (SYS_WRITE, f_write),
        (SYS_READV, f_readv), (SYS_WRITEV, f_writev),
        (SYS_EXIT, f_exit), (SYS_EXIT_GROUP, f_exit)] ++
       [(SYS_FCNTL, f_fcntl), (SYS_IOCTL, f_ioctl), (SYS_UNLINKAT, f_unlinkat),
        (SYS_RENAMEAT, f_renameat), (SYS_FTRUNCATE, f_ftruncate),
        (SYS_FCHDIR, f_fchdir),
        (SYS_OPENAT, f_openat), (SYS_CLOSE, f_close), (SYS_LSEEK, f_lseek),
        (SYS_PREAD64, f_pread64), (SYS_PWRITE64, f_pwrite64), (SYS_NEWFSTATAT, f_newfstatat),
        (SYS_FSTAT, f_fstat),
        (SYS_FSYNC, f_fsync), (SYS_RENAMEAT2, f_renameat2),
        (SYS_MKDIRAT, f_mkdirat), (SYS_SYMLINKAT, f_symlinkat), (SYS_FALLOCATE, f_fallocate),
        (SYS_FCHMOD, f_fchmod), (SYS_FCHMODAT, f_fchmodat), (SYS_GETDENTS64, f_getdents64),
        (SYS_READLINKAT, f_readlinkat), (SYS_UTIMENSAT, f_utimensat),
        (SYS_UMASK, f_umask), (SYS_STATX, f_statx), (SYS_OPENAT2, f_openat2)] ++
       [(SYS_PPOLL, f_ppoll)] ++
       [(SYS_EVENTFD2, f_eventfd2), (SYS_EPOLL_CREATE1, f_epollCreate1),
        (SYS_EPOLL_CTL, f_epollCtl), (SYS_EPOLL_PWAIT, f_epollPwait)] ++
       [(SYS_BRK, f_brk), (SYS_MUNMAP, f_munmap), (SYS_MREMAP, f_mremap), (SYS_MMAP, f_mmap),
        (SYS_MPROTECT, f_mprotect), (SYS_MADVISE, f_madvise)] ++
       [(SYS_TKILL, f_tkill), (SYS_TGKILL, f_tgkill), (SYS_SIGALTSTACK, f_sigaltstack),
        (SYS_RT_SIGACTION, f_rtSigaction), (SYS_RT_SIGPROCMASK, f_rtSigprocmask)] ++
       [(SYS_CLOCK_GETTIME, f_clockGettime)] ++
       [(SYS_GETRANDOM, f_getrandom)] ++
       [(SYS_SET_TID_ADDRESS, f_setTidAddress), (SYS_FUTEX, f_futex),
        (SYS_SCHED_GETAFFINITY, f_schedGetaffinity),
        (SYS_SCHED_YIELD, f_schedYield), (SYS_PRCTL, f_prctl),
        (SYS_GETPID, f_getpid), (SYS_GETTID, f_getpid)] ++
       [(SYS_SOCKET, f_socket), (SYS_CONNECT, f_connect), (SYS_SENDTO, f_sendto),
        (SYS_RECVFROM, f_recvfrom), (SYS_SETSOCKOPT, f_setsockopt),
        (SYS_GETSOCKOPT, f_getsockopt), (SYS_SHUTDOWN, f_shutdown)]).find?
          (·.1 == nr) with
     | some (_, h) => h s s'
     | none        => f_unmodeled s s') =
    (if nr == SYS_IOCTL then f_ioctl s s'
     else if nr == SYS_UNLINKAT then f_unlinkat s s'
     else if nr == SYS_RENAMEAT then f_renameat s s'
     else if nr == SYS_FTRUNCATE then f_ftruncate s s'
     else if nr == SYS_OPENAT then f_openat s s'
     else if nr == SYS_CLOSE then f_close s s'
     else if nr == SYS_LSEEK then f_lseek s s'
     else if nr == SYS_READ then f_read s s'
     else if nr == SYS_WRITE then f_write s s'
     else if nr == SYS_READV then f_readv s s'
     else if nr == SYS_WRITEV then f_writev s s'
     else if nr == SYS_PREAD64 then f_pread64 s s'
     else if nr == SYS_PWRITE64 then f_pwrite64 s s'
     else if nr == SYS_PPOLL then f_ppoll s s'
     else if nr == SYS_FSTAT then f_fstat s s'
     else if nr == SYS_FSYNC then f_fsync s s'
     else if nr == SYS_RENAMEAT2 then f_renameat2 s s'
     else if nr == SYS_MKDIRAT then f_mkdirat s s'
     else if nr == SYS_SYMLINKAT then f_symlinkat s s'
     else if nr == SYS_FALLOCATE then f_fallocate s s'
     else if nr == SYS_FCHMOD then f_fchmod s s'
     else if nr == SYS_FCHMODAT then f_fchmodat s s'
     else if nr == SYS_GETDENTS64 then f_getdents64 s s'
     else if nr == SYS_READLINKAT then f_readlinkat s s'
     else if nr == SYS_UTIMENSAT then f_utimensat s s'
     else if nr == SYS_STATX then f_statx s s'
     else if nr == SYS_OPENAT2 then f_openat2 s s'
     else if nr == SYS_CLOCK_GETTIME then f_clockGettime s s'
     else if nr == SYS_BRK then f_brk s s'
     else if nr == SYS_MUNMAP then f_munmap s s'
     else if nr == SYS_MREMAP then f_mremap s s'
     else if nr == SYS_MMAP then f_mmap s s'
     else if nr == SYS_MPROTECT then f_mprotect s s'
     else if nr == SYS_MADVISE then f_madvise s s'
     else if nr == SYS_GETRANDOM then f_getrandom s s'
     else if nr == SYS_EXIT || nr == SYS_EXIT_GROUP then f_exit s s'
     else if nr == SYS_SET_TID_ADDRESS then f_setTidAddress s s'
     else if nr == SYS_FUTEX then f_futex s s'
     else if nr == SYS_SCHED_GETAFFINITY then f_schedGetaffinity s s'
     else if nr == SYS_FCNTL then f_fcntl s s'
     else if nr == SYS_GETPID || nr == SYS_GETTID then f_getpid s s'
     else if nr == SYS_SIGALTSTACK then f_sigaltstack s s'
     else if nr == SYS_RT_SIGPROCMASK then f_rtSigprocmask s s'
     else if nr == SYS_RT_SIGACTION then f_rtSigaction s s'
     else if nr == SYS_TKILL then f_tkill s s'
     else if nr == SYS_TGKILL then f_tgkill s s'
     else if nr == SYS_SOCKET then f_socket s s'
     else if nr == SYS_CONNECT then f_connect s s'
     else if nr == SYS_SENDTO then f_sendto s s'
     else if nr == SYS_RECVFROM then f_recvfrom s s'
     else if nr == SYS_SETSOCKOPT then f_setsockopt s s'
     else if nr == SYS_GETSOCKOPT then f_getsockopt s s'
     else if nr == SYS_SHUTDOWN then f_shutdown s s'
     else if nr == SYS_UMASK then f_umask s s'
     else if nr == SYS_FCHDIR then f_fchdir s s'
     else if nr == SYS_EVENTFD2 then f_eventfd2 s s'
     else if nr == SYS_EPOLL_CREATE1 then f_epollCreate1 s s'
     else if nr == SYS_EPOLL_CTL then f_epollCtl s s'
     else if nr == SYS_EPOLL_PWAIT then f_epollPwait s s'
     else if nr == SYS_NEWFSTATAT then f_newfstatat s s'
     else if nr == SYS_SCHED_YIELD then f_schedYield s s'
     else if nr == SYS_PRCTL then f_prctl s s'
     else f_unmodeled s s') := by
  let lookup : Nat → Syscall.SyscallRel := fun
    | 0 => f_read | 1 => f_write | 2 => f_readv | 3 => f_writev | 4 => f_exit
    | 5 => f_fcntl | 6 => f_ioctl | 7 => f_unlinkat | 8 => f_renameat | 9 => f_ftruncate
    | 10 => f_openat | 11 => f_close | 12 => f_lseek | 13 => f_pread64 | 14 => f_pwrite64
    | 15 => f_fstat | 16 => f_fsync | 17 => f_renameat2
    | 18 => f_mkdirat | 19 => f_symlinkat | 20 => f_fallocate
    | 21 => f_fchmod | 22 => f_fchmodat | 23 => f_getdents64
    | 24 => f_readlinkat | 25 => f_utimensat | 26 => f_statx | 27 => f_openat2 | 28 => f_ppoll
    | 29 => f_brk | 30 => f_munmap | 31 => f_mremap | 32 => f_mmap | 33 => f_mprotect
    | 34 => f_madvise | 35 => f_tkill | 36 => f_tgkill | 37 => f_sigaltstack
    | 38 => f_rtSigaction | 39 => f_rtSigprocmask | 40 => f_clockGettime | 41 => f_getrandom
    | 42 => f_setTidAddress | 43 => f_futex | 44 => f_schedGetaffinity | 45 => f_getpid
    | 46 => f_socket | 47 => f_connect | 48 => f_sendto | 49 => f_recvfrom
    | 50 => f_setsockopt | 51 => f_getsockopt | 52 => f_shutdown | 53 => f_umask | 54 => f_fchdir
    | 55 => f_eventfd2 | 56 => f_epollCreate1 | 57 => f_epollCtl | 58 => f_epollPwait
    | 59 => f_newfstatat | 60 => f_schedYield | 61 => f_prctl
    | _ => f_unmodeled
  have hfind :
      ([(SYS_READ, f_read), (SYS_WRITE, f_write),
        (SYS_READV, f_readv), (SYS_WRITEV, f_writev),
        (SYS_EXIT, f_exit), (SYS_EXIT_GROUP, f_exit)] ++
       [(SYS_FCNTL, f_fcntl), (SYS_IOCTL, f_ioctl), (SYS_UNLINKAT, f_unlinkat),
        (SYS_RENAMEAT, f_renameat), (SYS_FTRUNCATE, f_ftruncate),
        (SYS_FCHDIR, f_fchdir),
        (SYS_OPENAT, f_openat), (SYS_CLOSE, f_close), (SYS_LSEEK, f_lseek),
        (SYS_PREAD64, f_pread64), (SYS_PWRITE64, f_pwrite64), (SYS_NEWFSTATAT, f_newfstatat),
        (SYS_FSTAT, f_fstat),
        (SYS_FSYNC, f_fsync), (SYS_RENAMEAT2, f_renameat2),
        (SYS_MKDIRAT, f_mkdirat), (SYS_SYMLINKAT, f_symlinkat), (SYS_FALLOCATE, f_fallocate),
        (SYS_FCHMOD, f_fchmod), (SYS_FCHMODAT, f_fchmodat), (SYS_GETDENTS64, f_getdents64),
        (SYS_READLINKAT, f_readlinkat), (SYS_UTIMENSAT, f_utimensat),
        (SYS_UMASK, f_umask), (SYS_STATX, f_statx), (SYS_OPENAT2, f_openat2)] ++
       [(SYS_PPOLL, f_ppoll)] ++
       [(SYS_EVENTFD2, f_eventfd2), (SYS_EPOLL_CREATE1, f_epollCreate1),
        (SYS_EPOLL_CTL, f_epollCtl), (SYS_EPOLL_PWAIT, f_epollPwait)] ++
       [(SYS_BRK, f_brk), (SYS_MUNMAP, f_munmap), (SYS_MREMAP, f_mremap), (SYS_MMAP, f_mmap),
        (SYS_MPROTECT, f_mprotect), (SYS_MADVISE, f_madvise)] ++
       [(SYS_TKILL, f_tkill), (SYS_TGKILL, f_tgkill), (SYS_SIGALTSTACK, f_sigaltstack),
        (SYS_RT_SIGACTION, f_rtSigaction), (SYS_RT_SIGPROCMASK, f_rtSigprocmask)] ++
       [(SYS_CLOCK_GETTIME, f_clockGettime)] ++
       [(SYS_GETRANDOM, f_getrandom)] ++
       [(SYS_SET_TID_ADDRESS, f_setTidAddress), (SYS_FUTEX, f_futex),
        (SYS_SCHED_GETAFFINITY, f_schedGetaffinity),
        (SYS_SCHED_YIELD, f_schedYield), (SYS_PRCTL, f_prctl),
        (SYS_GETPID, f_getpid), (SYS_GETTID, f_getpid)] ++
       [(SYS_SOCKET, f_socket), (SYS_CONNECT, f_connect), (SYS_SENDTO, f_sendto),
        (SYS_RECVFROM, f_recvfrom), (SYS_SETSOCKOPT, f_setsockopt),
        (SYS_GETSOCKOPT, f_getsockopt), (SYS_SHUTDOWN, f_shutdown)]).find?
          (·.1 == nr) =
      (legacyIdxTable.map fun p => (p.1, lookup p.2)).find? (·.1 == nr) := by
    change (standardIdxTable.map fun p => (p.1, lookup p.2)).find? (·.1 == nr) = _
    rw [find?_map_snd, standardIdxTable_find?_eq_legacyIdxTable_find?, ← find?_map_snd]
  rw [hfind]
  have heval :
      (match (legacyIdxTable.map fun p => (p.1, lookup p.2)).find? (·.1 == nr) with
       | some (_, h) => h s s'
       | none        => f_unmodeled s s') =
      evalDispatch (legacyIdxTable.map fun p => (p.1, lookup p.2)) nr s s' f_unmodeled := by
    unfold evalDispatch
    cases (legacyIdxTable.map fun p => (p.1, lookup p.2)).find? (·.1 == nr) <;> rfl
  rw [heval]
  dsimp only [legacyIdxTable, List.map, lookup]
  simp only [evalDispatch_cons, evalDispatch_nil, ite_or_eq]

/-- `Syscall.standard` agrees on every `(s, s')` with the 57-way `legacySyscallRel` dispatch. -/
theorem standard_eq_legacySyscallRel (s s' : State) :
    Syscall.standard s s' = legacySyscallRel s s' :=
  dispatch_standard_eq_ite s s' (s.readReg64 Reg.x8)
    execReadRel (SvcRel.ofFn execWrite)
    (SvcRel.ofFn execReadv) (SvcRel.ofFn execWritev) (SvcRel.ofFn execExit)
    (SvcRel.ofFn execFcntl) (SvcRel.ofFn execIoctl)
    (SvcRel.ofFn execUnlinkat) (SvcRel.ofFn execRenameat) (SvcRel.ofFn execFtruncate)
    (SvcRel.ofFn execOpenat) (SvcRel.ofFn execClose) (SvcRel.ofFn execLseek)
    execPread64Rel (SvcRel.ofFn execPwrite64) (SvcRel.ofFn execFstat)
    (SvcRel.ofFn execFsync) (SvcRel.ofFn execRenameat2)
    (SvcRel.ofFn execMkdirat) (SvcRel.ofFn execSymlinkat) (SvcRel.ofFn execFallocate)
    (SvcRel.ofFn execFchmod) (SvcRel.ofFn execFchmodat) execGetdents64Rel
    execReadlinkatRel (SvcRel.ofFn execUtimensat) (SvcRel.ofFn execStatx)
    (SvcRel.ofFn execOpenat2)
    execPpollRel
    (SvcRel.ofFn execEventfd2) (SvcRel.ofFn execEpollCreate1)
    (SvcRel.ofFn execEpollCtl) execEpollPwaitRel
    (SvcRel.ofFn execBrk) (SvcRel.ofFn execMunmap) execMremapRel execMmapRel
    (SvcRel.ofFn execMprotect) execMadviseRel
    (SvcRel.ofFn execTkill) (SvcRel.ofFn execTgkill)
    (SvcRel.ofFn execSigaltstack) (SvcRel.ofFn execRtSigaction) (SvcRel.ofFn execRtSigprocmask)
    execClockGettimeRel execGetrandomRel
    (SvcRel.ofFn execSetTidAddress) (SvcRel.ofFn execFutex)
    execSchedGetaffinityRel (SvcRel.ofFn execGetpid)
    (SvcRel.ofFn execSocket) execConnectRel execSendtoRel
    execRecvfromRel (SvcRel.ofFn execSetsockopt) execGetsockoptRel execShutdownRel
    (SvcRel.ofFn execUmask) (SvcRel.ofFn execFchdir)
    (SvcRel.ofFn execNewfstatat) (SvcRel.ofFn execSchedYield) execPrctlRel
    (SvcRel.ofFn (fun s => s.setStatus (.Exception "unmodeled syscall (svc)")))

theorem standard_eq_legacySyscallRel_fun : Syscall.standard = legacySyscallRel :=
  funext fun s => funext fun s' => standard_eq_legacySyscallRel s s'

/-- Table cardinalities for `fileIoOnlyTable` (`26`), `fileIoTable` (`32`), `eventpollTable` (`4`),
    `allocTable` (`6`), `netTable` (`7`), and `standardTable` (`64`). -/
theorem table_lengths :
    Syscall.fileIoOnlyTable.length = 26 ∧ Syscall.fileIoTable.length = 32 ∧
    Syscall.eventpollTable.length = 4 ∧ Syscall.allocTable.length = 6 ∧
    Syscall.netTable.length = 7 ∧ Syscall.standardTable.length = 64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Linux AArch64 Syscall Numbers -/

/-- Linux AArch64 syscall numbers for `ppoll` (`73`), `brk` (`214`), `mremap` (`216`),
    and `mmap` (`222`). -/
theorem allocator_and_poll_nr_values :
    SYS_PPOLL = 73#64 ∧ SYS_BRK = 214#64 ∧ SYS_MREMAP = 216#64 ∧
    SYS_MMAP = 222#64 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Linux AArch64 syscall numbers for the 18 extended file-system and sync syscalls. -/
theorem fsExt_nr_values :
    SYS_MKDIRAT = 34#64 ∧ SYS_UNLINKAT = 35#64 ∧ SYS_SYMLINKAT = 36#64 ∧
    SYS_RENAMEAT = 38#64 ∧ SYS_FTRUNCATE = 46#64 ∧ SYS_FALLOCATE = 47#64 ∧
    SYS_FCHDIR = 50#64 ∧ SYS_FCHMOD = 52#64 ∧ SYS_FCHMODAT = 53#64 ∧
    SYS_GETDENTS64 = 61#64 ∧ SYS_PWRITE64 = 68#64 ∧ SYS_READLINKAT = 78#64 ∧
    SYS_FSYNC = 82#64 ∧ SYS_UTIMENSAT = 88#64 ∧ SYS_UMASK = 166#64 ∧
    SYS_RENAMEAT2 = 276#64 ∧ SYS_STATX = 291#64 ∧ SYS_OPENAT2 = 437#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Linux AArch64 syscall numbers for the 7 network socket syscalls (`Syscall.netTable`). -/
theorem net_nr_values :
    SYS_SOCKET = 198#64 ∧ SYS_CONNECT = 203#64 ∧ SYS_SENDTO = 206#64 ∧
    SYS_RECVFROM = 207#64 ∧ SYS_SETSOCKOPT = 208#64 ∧ SYS_GETSOCKOPT = 209#64 ∧
    SYS_SHUTDOWN = 210#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Generic Bundle Dispatch & Trap Helper -/

private theorem find?_none_of_all_ne (nr : BitVec 64) :
    ∀ table : List (BitVec 64 × Syscall.SyscallRel),
      (table.map Prod.fst).all (· != nr) = true →
      table.find? (·.1 == nr) = none
  | [], _ => rfl
  | (k, _) :: rest, hall => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true, bne_iff_ne] at hall
    simp only [List.find?, beq_eq_false_iff_ne.mpr hall.1]
    exact find?_none_of_all_ne nr rest hall.2

private theorem dispatch_traps_of_all_ne (table : List (BitVec 64 × Syscall.SyscallRel))
    (s s' : State) (nr : BitVec 64)
    (h : s.readReg64 Reg.x8 = nr)
    (hall : (table.map Prod.fst).all (· != nr) = true) :
    Syscall.dispatch table s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) := by
  dsimp only [Syscall.dispatch]
  rw [h, find?_none_of_all_ne nr table hall]

/-! ## `Syscall.stdioCli` Traps -/

/-- `Syscall.stdioCli` traps fail-closed on `__NR_mmap` (`222#64`). -/
theorem stdioCli_traps_mmap (s s' : State)
    (h : s.readReg64 Reg.x8 = 222#64) :
    Syscall.stdioCli s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.stdioTable s s' 222#64 h (by decide +kernel)

theorem stdioCli_traps_socket (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_SOCKET) :
    Syscall.stdioCli s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.stdioTable s s' SYS_SOCKET h (by decide +kernel)

/-! ## `Syscall.fileIo` Dispatches & Traps -/

theorem fileIo_dispatches_openat2 (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_OPENAT2) :
    Syscall.fileIo s s' = (s' = execOpenat2 s) := by
  dsimp only [Syscall.fileIo, Syscall.dispatch]; rw [h]; rfl

theorem fileIo_dispatches_statx (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_STATX) :
    Syscall.fileIo s s' = (s' = execStatx s) := by
  dsimp only [Syscall.fileIo, Syscall.dispatch]; rw [h]; rfl

theorem fileIo_dispatches_renameat2 (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_RENAMEAT2) :
    Syscall.fileIo s s' = (s' = execRenameat2 s) := by
  dsimp only [Syscall.fileIo, Syscall.dispatch]; rw [h]; rfl

theorem fileIo_dispatches_getdents64 (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_GETDENTS64) :
    Syscall.fileIo s s' = execGetdents64Rel s s' := by
  dsimp only [Syscall.fileIo, Syscall.dispatch]; rw [h]; rfl

theorem fileIo_dispatches_readlinkat (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_READLINKAT) :
    Syscall.fileIo s s' = execReadlinkatRel s s' := by
  dsimp only [Syscall.fileIo, Syscall.dispatch]; rw [h]; rfl

theorem fileIo_dispatches_renameat (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_RENAMEAT) :
    Syscall.fileIo s s' = (s' = execRenameat s) := by
  dsimp only [Syscall.fileIo, Syscall.dispatch]; rw [h]; rfl

theorem fileIo_dispatches_fsync (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_FSYNC) :
    Syscall.fileIo s s' = (s' = execFsync s) := by
  dsimp only [Syscall.fileIo, Syscall.dispatch]; rw [h]; rfl

theorem fileIo_dispatches_fchdir (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_FCHDIR) :
    Syscall.fileIo s s' = (s' = execFchdir s) := by
  dsimp only [Syscall.fileIo, Syscall.dispatch]; rw [h]; rfl

theorem fileIo_dispatches_umask (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_UMASK) :
    Syscall.fileIo s s' = (s' = execUmask s) := by
  dsimp only [Syscall.fileIo, Syscall.dispatch]; rw [h]; rfl

/-- `Syscall.fileIo` traps fail-closed on `__NR_mmap` (`222#64`). -/
theorem fileIo_traps_mmap (s s' : State)
    (h : s.readReg64 Reg.x8 = 222#64) :
    Syscall.fileIo s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.fileIoTable s s' 222#64 h (by decide +kernel)

theorem fileIo_traps_brk (s s' : State)
    (h : s.readReg64 Reg.x8 = 214#64) :
    Syscall.fileIo s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.fileIoTable s s' 214#64 h (by decide +kernel)

theorem fileIo_traps_socket (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_SOCKET) :
    Syscall.fileIo s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.fileIoTable s s' SYS_SOCKET h (by decide +kernel)

/-! ## `Syscall.poll` Dispatches & Traps -/

/-- `Syscall.poll` dispatches `SYS_PPOLL` (`73#64`) to `execPpollRel`. -/
theorem poll_dispatches_ppoll (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_PPOLL) :
    Syscall.poll s s' = execPpollRel s s' := by
  dsimp only [Syscall.poll, Syscall.dispatch]; rw [h]; rfl

theorem poll_traps_mmap (s s' : State)
    (h : s.readReg64 Reg.x8 = 222#64) :
    Syscall.poll s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.pollTable s s' 222#64 h (by decide +kernel)

theorem poll_traps_socket (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_SOCKET) :
    Syscall.poll s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.pollTable s s' SYS_SOCKET h (by decide +kernel)

/-! ## `Syscall.alloc` Dispatches & Traps -/

/-- `Syscall.alloc` dispatches `SYS_MREMAP` (`216#64`) to `execMremapRel`. -/
theorem alloc_dispatches_mremap (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_MREMAP) :
    Syscall.alloc s s' = execMremapRel s s' := by
  dsimp only [Syscall.alloc, Syscall.dispatch]; rw [h]; rfl

theorem alloc_traps_openat (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_OPENAT) :
    Syscall.alloc s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.allocTable s s' SYS_OPENAT h (by decide +kernel)

theorem alloc_traps_ppoll (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_PPOLL) :
    Syscall.alloc s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.allocTable s s' SYS_PPOLL h (by decide +kernel)

theorem alloc_traps_socket (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_SOCKET) :
    Syscall.alloc s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.allocTable s s' SYS_SOCKET h (by decide +kernel)

/-! ## `Syscall.net` Dispatches & Traps -/

theorem net_dispatches_socket (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_SOCKET) :
    Syscall.net s s' = (s' = execSocket s) := by
  dsimp only [Syscall.net, Syscall.dispatch]; rw [h]; rfl

theorem net_dispatches_connect (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_CONNECT) :
    Syscall.net s s' = execConnectRel s s' := by
  dsimp only [Syscall.net, Syscall.dispatch]; rw [h]; rfl

theorem net_dispatches_sendto (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_SENDTO) :
    Syscall.net s s' = execSendtoRel s s' := by
  dsimp only [Syscall.net, Syscall.dispatch]; rw [h]; rfl

theorem net_dispatches_recvfrom (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_RECVFROM) :
    Syscall.net s s' = execRecvfromRel s s' := by
  dsimp only [Syscall.net, Syscall.dispatch]; rw [h]; rfl

theorem net_dispatches_setsockopt (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_SETSOCKOPT) :
    Syscall.net s s' = (s' = execSetsockopt s) := by
  dsimp only [Syscall.net, Syscall.dispatch]; rw [h]; rfl

theorem net_dispatches_getsockopt (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_GETSOCKOPT) :
    Syscall.net s s' = execGetsockoptRel s s' := by
  dsimp only [Syscall.net, Syscall.dispatch]; rw [h]; rfl

theorem net_dispatches_shutdown (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_SHUTDOWN) :
    Syscall.net s s' = execShutdownRel s s' := by
  dsimp only [Syscall.net, Syscall.dispatch]; rw [h]; rfl

theorem net_traps_mmap (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_MMAP) :
    Syscall.net s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.netTable s s' SYS_MMAP h (by decide +kernel)

theorem net_traps_openat (s s' : State)
    (h : s.readReg64 Reg.x8 = SYS_OPENAT) :
    Syscall.net s s' = (s' = s.setStatus (.Exception "unmodeled syscall (svc)")) :=
  dispatch_traps_of_all_ne Syscall.netTable s s' SYS_OPENAT h (by decide +kernel)

end Arm64.Testing.Regression.SyscallFamilies
