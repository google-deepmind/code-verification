/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.RadixMemVm
public import BugInjection.Proofs.Spec.CliExec.RadixMemMmap
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState

/-!
# Closure-Free Linux Syscall Evaluators (`FastSyscalls`)

Defines closure-free `FastState` evaluators for the Linux AArch64 syscalls exercised by
`libsignal-cli` under `Program.pureMem`: `fcntl` (`25`), `openat` (`56`), `close` (`57`),
`read` (`63`), `write` (`64`), `fstat` (`80`), `exit` / `exit_group` (`93` / `94`),
`set_tid_address` (`96`), `futex` (`98`), `getpid` / `gettid` (`172` / `178`), `brk` (`214`),
`munmap` (`215`), `mremap` (`216`), `mmap` (`222`), and `mprotect` (`226`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastSyscalls

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm
open Symbolic.BugInjection.Proofs.CliExec.FastFs
open Symbolic.BugInjection.Proofs.CliExec.FastState

/-- Update `fs.brk` after forcing `newBrk` via `withForcedBV`. -/
def fastSetBrk (fs : FastState) (newBrk : BitVec 64) : FastState :=
  withForcedBV newBrk fun bk' =>
    fs.withFields fun rg sp pc ps m tp fp bs _ ph ffs orcl oi ex tr st sg =>
      ⟨rg, sp, pc, ps, m, tp, fp, bs, bk', ph, ffs, orcl, oi, ex, tr, st, sg⟩

theorem fastSetBrk_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (newBrk : BitVec 64) :
    (fastSetBrk fs newBrk).Agrees (s.setBrk newBrk) := by
  simp only [fastSetBrk, withForcedBV_eq, FastState.withFields_eq, CpuState.setBrk]
  exact ⟨h.regs, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr,
    h.brkStart, rfl, h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails,
    h.trace, h.status, h.sigAltStack⟩

/-- Update `fs.physMemAvail` after forcing `newPhys` via `withForcedNat`. -/
def fastSetPhysMemAvail (fs : FastState) (newPhys : Nat) : FastState :=
  RadixMemAux.withForcedNat newPhys fun ph' =>
    fs.withFields fun rg sp pc ps m tp fp bs bk _ ffs orcl oi ex tr st sg =>
      ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph', ffs, orcl, oi, ex, tr, st, sg⟩

theorem fastSetPhysMemAvail_agrees {fs : FastState} {s : State} (h : fs.Agrees s) (newPhys : Nat) :
    (fastSetPhysMemAvail fs newPhys).Agrees (s.setPhysMemAvail newPhys) := by
  simp only [fastSetPhysMemAvail, RadixMemAux.withForcedNat_eq, FastState.withFields_eq,
    CpuState.setPhysMemAvail]
  exact ⟨h.regs, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr,
    h.brkStart, h.brk, rfl, h.fs, h.oracle, h.oracleIdx, h.exclFails,
    h.trace, h.status, h.sigAltStack⟩

/-- Increment `fs.oracleIdx` with forced `Nat` evaluation, as in `CpuState.nextOracle`. -/
def fastNextOracle (fs : FastState) : FastState :=
  RadixMemAux.withForcedNat (fs.oracleIdx + 1) fun oi' =>
    fs.withFields fun rg sp pc ps m tp fp bs bk ph ffs orcl _ ex tr st sg =>
      ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi', ex, tr, st, sg⟩

theorem fastNextOracle_agrees {fs : FastState} {s : State} (h : fs.Agrees s) :
    (fastNextOracle fs).Agrees s.nextOracle := by
  simp only [fastNextOracle, RadixMemAux.withForcedNat_eq, FastState.withFields_eq,
    CpuState.nextOracle]
  exact ⟨h.regs, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr,
    h.brkStart, h.brk, h.physMemAvail, h.fs, h.oracle,
    by simpa only [CpuState.oracleIdx] using congrArg (· + 1) h.oracleIdx, h.exclFails,
    h.trace, h.status, h.sigAltStack⟩

/-- Drop the head of `fs.exclFails`, as in `CpuState.stepExclOracle`. -/
def fastStepExclOracle (fs : FastState) : FastState :=
  fs.withFields fun rg sp pc ps m tp fp bs bk ph ffs orcl oi ex tr st sg =>
    ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, orcl, oi, ex.tail, tr, st, sg⟩

theorem fastStepExclOracle_agrees {fs : FastState} {s : State} (h : fs.Agrees s) :
    (fastStepExclOracle fs).Agrees s.stepExclOracle := by
  simp only [fastStepExclOracle, FastState.withFields_eq, CpuState.stepExclOracle, h.exclFails]
  exact ⟨h.regs, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr,
    h.brkStart, h.brk, h.physMemAvail, h.fs, h.oracle, h.oracleIdx, rfl,
    h.trace, h.status, h.sigAltStack⟩

def fastFileBytes (ffs : FastFs) (path : String) : List (BitVec 8) :=
  match ffs.files path with
  | some (.file bs) => bs
  | _ => []

theorem fastFileBytes_eq {ffs : FastFs} {sfs : FsState} (h : ffs.Agrees sfs) (path : String) :
    fastFileBytes ffs path = sfs.fileBytes path := by
  unfold fastFileBytes FsState.fileBytes
  rw [FastFs.files_eq h path]
  rcases sfs.files path with _ | ⟨_ | _⟩ <;> rfl

def fastWritePos (ffs : FastFs) (desc : FdEntry) : Nat :=
  if desc.append then (fastFileBytes ffs desc.path).length else desc.offset

theorem fastWritePos_eq {ffs : FastFs} {sfs : FsState} (h : ffs.Agrees sfs) (desc : FdEntry) :
    fastWritePos ffs desc = sfs.writePos desc := by
  unfold fastWritePos FsState.writePos
  rw [fastFileBytes_eq h desc.path]

def fastFdBytes (ffs : FastFs) (desc : FdEntry) : List (BitVec 8) :=
  match desc.kind with
  | .stdio => ffs.stdin
  | .localFile => match ffs.files desc.path with | some (.file bs) => bs | _ => []
  | .localDir | .custom _ => []

theorem fastFdBytes_eq {ffs : FastFs} {sfs : FsState} (h : ffs.Agrees sfs) (desc : FdEntry) :
    fastFdBytes ffs desc = sfs.fdBytes desc := by
  unfold fastFdBytes FsState.fdBytes
  cases desc.kind with
  | stdio => exact h.2.1
  | localFile =>
    dsimp
    rw [FastFs.files_eq h desc.path]
    cases sfs.files desc.path with
    | none => rfl
    | some e => cases e <;> rfl
  | localDir => rfl
  | custom _ => rfl

/-- Lowest unused file descriptor in `[3, FsState.maxOpenFds)`. -/
def fastAllocFd (ffs : FastFs) : Option (BitVec 64) :=
  ((List.range (FsState.maxOpenFds - 3)).find? fun i =>
    ffs.getFd (BitVec.ofNat 64 (i + 3)) == none).map fun i => BitVec.ofNat 64 (i + 3)

theorem fastAllocFd_eq {ffs : FastFs} {sfs : FsState} (h : ffs.Agrees sfs) :
    fastAllocFd ffs = sfs.allocFd := by
  unfold fastAllocFd FsState.allocFd
  have hfn : (fun i => ffs.getFd (BitVec.ofNat 64 (i + 3)) == none) =
      (fun i => sfs.fds (BitVec.ofNat 64 (i + 3)) == none) := by
    funext i
    rw [FastFs.getFd_eq h]
  rw [hfn]

/-- `FastFs` counterpart of `Arm64.ancestorWalkErrno?`. -/
def fastAncestorWalkErrno? (ffs : FastFs) (rawPath : String) : Option (BitVec 64) :=
  let segs := (splitSlash rawPath).filter (!·.isEmpty)
  let rec walk (cur : FsPath) : List String → Option (BitVec 64)
    | [] => none
    | seg :: rest =>
      if seg.length > NAME_MAX then some ENAMETOOLONG
      else
        let cur' := if seg == "." then cur else cur ++ [seg]
        match ffs.getEntry cur' with
        | some .dir      => walk cur' rest
        | some (.file _) => some ENOTDIR
        | none           => some ENOENT
  match walk [] segs.dropLast with
  | some err => some err
  | none => if segs.getLast?.any (·.length > NAME_MAX) then some ENAMETOOLONG else none

/-- `FastFs` counterpart of `Arm64.strictAncestorWalkErrno?` over `segs.dropLast`. -/
def fastStrictAncestorWalkErrno? (ffs : FastFs) (rawPath : String) : Option (BitVec 64) :=
  fastAncestorWalkErrno?.walk ffs [] ((splitSlash rawPath).filter (!·.isEmpty)).dropLast

private theorem fastAncestorWalk_eq {ffs : FastFs} {sfs : FsState} (h : ffs.Agrees sfs)
    (cur : FsPath) (segs : List String) :
    fastAncestorWalkErrno?.walk ffs cur segs = ancestorWalkErrno?.walk sfs cur segs := by
  induction segs generalizing cur with
  | nil => rfl
  | cons seg rest ih =>
    unfold fastAncestorWalkErrno?.walk ancestorWalkErrno?.walk
    dsimp only
    split
    · rfl
    · rw [FastFs.getEntry_eq h]
      cases sfs.getEntry (if seg == "." then cur else cur ++ [seg]) with
      | none => rfl
      | some e =>
        cases e with
        | dir => exact ih _
        | file _ => rfl

theorem fastStrictAncestorWalkErrno?_eq {ffs : FastFs} {sfs : FsState} (h : ffs.Agrees sfs)
    (rawPath : String) :
    fastStrictAncestorWalkErrno? ffs rawPath = strictAncestorWalkErrno? sfs rawPath :=
  fastAncestorWalk_eq h [] _

theorem fastAncestorWalkErrno?_eq {ffs : FastFs} {sfs : FsState} (h : ffs.Agrees sfs)
    (rawPath : String) :
    fastAncestorWalkErrno? ffs rawPath = ancestorWalkErrno? sfs rawPath := by
  unfold fastAncestorWalkErrno? ancestorWalkErrno?
  dsimp only
  rw [fastAncestorWalk_eq h [] _]
  cases ancestorWalkErrno?.walk sfs [] ((splitSlash rawPath).filter (!·.isEmpty)).dropLast <;> rfl

/-- Closure-free counterpart of `Arm64.OpenVerdict` over `FastFs`. -/
inductive FastOpenVerdict where
  | opened (fd : BitVec 64) (ffs' : FastFs) (changedPath? : Option String)
  | errno  (err : BitVec 64)
  | trap   (msg : String)

def fastCheckOpenFlags (flags : BitVec 32) : Option FastOpenVerdict :=
  if (flags &&& ~~~OPENAT_KNOWN_MASK) != 0#32 || (flags &&& 3#32) == 3#32 then
    some (.trap "unmodeled openat flags")
  else if (flags &&& O_CREAT_W32) != 0#32 && (flags &&& O_DIRECTORY_W32) != 0#32 then
    some (.errno EINVAL)
  else
    none

/-- Working-directory `openat` decision tree over `FastFs`, corresponding to `Arm64.openatPure`. -/
def fastOpenatPure (ffs : FastFs) (dfd : BitVec 32) (rawPath : String) (flags : BitVec 32)
    (mode : BitVec 32 := 0o666#32) : FastOpenVerdict :=
  match fastCheckOpenFlags flags with
  | some v => v
  | none =>
    let acc : FdAccessMode :=
      if (flags &&& 3#32) == 0#32 then .rdonly
      else if (flags &&& 3#32) == 1#32 then .wronly
      else .rdwr
    let hasCreat   := (flags &&& O_CREAT_W32) != 0#32
    let hasExcl    := (flags &&& O_EXCL_W32) != 0#32
    let hasTrunc   := (flags &&& O_TRUNC_W32) != 0#32
    let hasAppend  := (flags &&& O_APPEND_W32) != 0#32
    let hasDir     := (flags &&& O_DIRECTORY_W32) != 0#32
    let hasCloexec := (flags &&& O_CLOEXEC_W32) != 0#32
    match resolveCwdPath dfd rawPath with
    | .trap msg => .trap msg
    | .errno err =>
      match fastAllocFd ffs with
      | none => .errno EMFILE
      | some _ => .errno err
    | .ok segs =>
      match fastAllocFd ffs with
      | none => .errno EMFILE
      | some fd =>
        match fastStrictAncestorWalkErrno? ffs rawPath with
        | some err => .errno err
        | none =>
          let isTrailDir := trailingDir rawPath
          let isTrailNormSlash := trailingNormSlash rawPath
          if hasCreat && isTrailNormSlash then .errno EISDIR
          else if ((splitSlash rawPath).filter (!·.isEmpty)).getLast?.any (·.length > NAME_MAX) then
            .errno ENAMETOOLONG
          else
            match ffs.getEntry segs with
            | some .dir =>
              if hasCreat && hasExcl && !isTrailNormSlash then .errno EEXIST
              else if acc != .rdonly || hasTrunc || hasCreat then .errno EISDIR
              else
                let ffs' := ffs.setFd fd
                  (some { path := rawPath, accMode := .rdonly, append := hasAppend,
                          cloexec := hasCloexec, offset := 0, kind := .localDir })
                .opened fd ffs' none
            | some (.file oldBytes) =>
              if isTrailDir || hasDir then .errno ENOTDIR
              else if hasCreat && hasExcl then .errno EEXIST
              else
                let bs' := if hasTrunc then [] else oldBytes
                let ffs' := (ffs.setEntry segs (some (.file bs'))).setFd fd
                  (some { path := rawPath, accMode := acc, append := hasAppend,
                          cloexec := hasCloexec, offset := 0 })
                .opened fd ffs' (if hasTrunc then some segs.toPathString else none)
            | none =>
              if !hasCreat then .errno ENOENT
              else if (mode &&& O_CREAT_OWNER_RW_MASK) != O_CREAT_OWNER_RW_MASK then
                .trap "unmodeled non-owner-rw O_CREAT mode"
              else
                let ffs' := (ffs.setEntry segs (some (.file []))).setFd fd
                  (some { path := rawPath, accMode := acc, append := hasAppend,
                          cloexec := hasCloexec, offset := 0 })
                .opened fd ffs' (some segs.toPathString)

def fastApplyOpenVerdict (fs : FastState) : FastOpenVerdict → Option FastState
  | .opened fd ffs' none     => some (((fs.setFs ffs').writeReg64 Reg.x0 fd).advancePC)
  | .opened fd ffs' (some p) =>
    some ((((fs.setFs ffs').appendTrace [.fileChanged p]).writeReg64 Reg.x0 fd).advancePC)
  | .errno err               => some ((fs.writeReg64 Reg.x0 (-err)).advancePC)
  | .trap _                  => none

/-- `SYS_FCNTL` (`25`) evaluator on `FastState`. -/
def fastExecFcntl (fs : FastState) : Option FastState :=
  let rawFd := fs.readReg32 Reg.x0
  let cmd   := fs.readReg32 Reg.x1
  let arg   := fs.readReg64 Reg.x2
  if rawFd.slt 0#32 then
    some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
  else
    let fd := rawFd.zeroExtend 64
    match fs.fs.getFd fd with
    | none =>
      if fd < 3#64 then none
      else some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
    | some desc =>
      if !(desc.kind == .localFile || desc.kind == .localDir) then none
      else if cmd == F_GETFD_W32 then
        some ((fs.writeReg64 Reg.x0 (if desc.cloexec then 1#64 else 0#64)).advancePC)
      else if cmd == F_SETFD_W32 then
        let ffs' := fs.fs.setFd fd (some { desc with cloexec := (arg &&& 1#64) != 0#64 })
        some (((fs.setFs ffs').writeReg64 Reg.x0 0#64).advancePC)
      else none

/-- `SYS_OPENAT` (`56`) evaluator on `FastState`. -/
def fastExecOpenat (fs : FastState) : Option FastState :=
  let dfd   := fs.readReg32 Reg.x0
  let fname := fs.readReg64 Reg.x1
  let flags := fs.readReg32 Reg.x2
  let mode  := fs.readReg32 Reg.x3
  match fastCheckOpenFlags flags with
  | some v => fastApplyOpenVerdict fs v
  | none =>
    match readCStringFast fs.mem fname with
    | .trap _ => none
    | .errno err =>
      match fastAllocFd fs.fs with
      | none => some ((fs.writeReg64 Reg.x0 (-EMFILE)).advancePC)
      | some _ => some ((fs.writeReg64 Reg.x0 (-err)).advancePC)
    | .ok rawPath => fastApplyOpenVerdict fs (fastOpenatPure fs.fs dfd rawPath flags mode)

/-- `SYS_CLOSE` (`57`) evaluator on `FastState`. -/
def fastExecClose (fs : FastState) : Option FastState :=
  let rawFd := fs.readReg32 Reg.x0
  if rawFd.slt 0#32 then
    some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
  else
    let fd := rawFd.zeroExtend 64
    match fs.fs.getFd fd with
    | none =>
      if fd < 3#64 then none
      else some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
    | some desc =>
      if desc.kind != .localFile && desc.kind != .localDir then none
      else some (((fs.setFs (fs.fs.setFd fd none)).writeReg64 Reg.x0 0#64).advancePC)

/-- `SYS_READ` (`63`) evaluator on `FastState`. -/
def fastExecRead (fs : FastState) : Option FastState :=
  let rawFd := fs.readReg32 Reg.x0
  let buf   := fs.readReg64 Reg.x1
  let count := fs.readReg64 Reg.x2
  if rawFd.slt 0#32 then
    some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
  else
    let fd := rawFd.zeroExtend 64
    match fs.fs.getFd fd with
    | none =>
      if fd < 3#64 then none
      else some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
    | some desc =>
      if desc.kind == .localDir then
        if !desc.accMode.canRead then
          some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
        else if decide (buf.toNat + count.toNat > USER_VA_LIMIT) then
          some ((fs.writeReg64 Reg.x0 EFAULT_RET).advancePC)
        else if decide (desc.offset + count.toNat > MAX_LFS_FILESIZE) then
          some ((fs.writeReg64 Reg.x0 (-EINVAL)).advancePC)
        else
          some ((fs.writeReg64 Reg.x0 (-EISDIR)).advancePC)
      else if !(desc.kind == .localFile || desc.kind == .stdio) then
        none
      else if !desc.accMode.canRead then
        some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
      else if decide (buf.toNat + count.toNat > USER_VA_LIMIT) then
        some ((fs.writeReg64 Reg.x0 EFAULT_RET).advancePC)
      else
        let pos := desc.offset
        if desc.kind == .localFile && decide (pos + count.toNat > MAX_LFS_FILESIZE) then
          some ((fs.writeReg64 Reg.x0 (-EINVAL)).advancePC)
        else
          let count' := min count.toNat MAX_RW_COUNT
          let fileBytes := fastFdBytes fs.fs desc
          let chunk := (fileBytes.drop pos).take count'
          if fs.mem.canWrite buf chunk.length then
            let fs1 := fs.setMem (fs.mem.writeBytes buf chunk)
            let fs2 := fs1.setFs (fs1.fs.setFd fd (some { desc with offset := pos + chunk.length }))
            some ((fs2.writeReg64 Reg.x0 (BitVec.ofNat 64 chunk.length)).advancePC)
          else if !fs.mem.canWrite buf 1 then
            some ((fs.writeReg64 Reg.x0 EFAULT_RET).advancePC)
          else
            none

/-- `SYS_WRITE` (`64`) evaluator on `FastState`. -/
def fastExecWrite (fs : FastState) : Option FastState :=
  let rawFd := fs.readReg32 Reg.x0
  let buf   := fs.readReg64 Reg.x1
  let count := fs.readReg64 Reg.x2
  if rawFd.slt 0#32 then
    some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
  else
    let fd32 := rawFd.zeroExtend 64
    if fd32 == 1#64 || fd32 == 2#64 then
      if decide (buf.toNat + count.toNat > USER_VA_LIMIT) then
        some ((fs.writeReg64 Reg.x0 EFAULT_RET).advancePC)
      else if count == 0#64 then
        some ((fs.writeReg64 Reg.x0 0#64).advancePC)
      else
        let count' := min count.toNat MAX_RW_COUNT
        if fs.mem.canRead buf count' then
          let events := TraceEvent.ofBytes (OutputStream.ofFd fd32) (fs.mem.readBytes buf count')
          some (((fs.appendTrace events).writeReg64 Reg.x0 (BitVec.ofNat 64 count')).advancePC)
        else if !fs.mem.allPerm (·.r) buf 1 then
          some ((fs.writeReg64 Reg.x0 EFAULT_RET).advancePC)
        else
          none
    else
      match fs.fs.getFd fd32 with
      | none =>
        if fd32 < 3#64 then none
        else some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
      | some desc =>
        if desc.kind == .localDir then
          some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
        else if desc.kind != .localFile then
          none
        else if !desc.accMode.canWrite then
          some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
        else if decide (buf.toNat + count.toNat > USER_VA_LIMIT) then
          some ((fs.writeReg64 Reg.x0 EFAULT_RET).advancePC)
        else if decide (desc.offset + count.toNat > MAX_LFS_FILESIZE) then
          some ((fs.writeReg64 Reg.x0 (-EINVAL)).advancePC)
        else if count == 0#64 then
          some ((fs.writeReg64 Reg.x0 0#64).advancePC)
        else
          let count' := min count.toNat MAX_RW_COUNT
          let oldBytes := fastFileBytes fs.fs desc.path
          let pos := fastWritePos fs.fs desc
          if decide (pos + count' > MAX_LFS_FILESIZE) then
            none
          else if decide (pos + count' > FS_SAFE_MAX_FILESIZE) then
            none
          else if fs.mem.canRead buf count' then
            let data := fs.mem.readBytes buf count'
            let newBytes := writeFileBytes oldBytes pos data
            let ffs' := (fs.fs.setFile desc.path (some (.file newBytes))).setFd fd32
              (some { desc with offset := pos + count' })
            let events := TraceEvent.ofBytes (OutputStream.ofFd fd32) data
            some ((((fs.setFs ffs').appendTrace events).writeReg64
              Reg.x0 (BitVec.ofNat 64 count')).advancePC)
          else if !fs.mem.allPerm (·.r) buf 1 then
            some ((fs.writeReg64 Reg.x0 EFAULT_RET).advancePC)
          else
            none

/-- `SYS_FSTAT` (`80`) evaluator on `FastState`. -/
def fastExecFstat (fs : FastState) : Option FastState :=
  let rawFd   := fs.readReg32 Reg.x0
  let statbuf := fs.readReg64 Reg.x1
  if rawFd.slt 0#32 then
    some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
  else
    let fd := rawFd.zeroExtend 64
    match fs.fs.getFd fd with
    | none =>
      if fd < 3#64 then none
      else some ((fs.writeReg64 Reg.x0 (-EBADF)).advancePC)
    | some desc =>
      if desc.kind != .localFile && desc.kind != .localDir then
        none
      else
        let entry := if desc.kind == .localDir then .dir else (fs.fs.files desc.path).getD (.file [])
        if !fs.mem.canWrite statbuf 128 then
          some ((fs.writeReg64 Reg.x0 EFAULT_RET).advancePC)
        else
          some (((fs.setMem (fs.mem.writeBytes statbuf (encodeLinuxStat entry))).writeReg64
            Reg.x0 0#64).advancePC)

/-- `SYS_FUTEX` (`98`, `FUTEX_WAKE` / `FUTEX_WAKE_PRIVATE`) evaluator on `FastState`. -/
def fastExecFutex (fs : FastState) : Option FastState :=
  let uaddr := fs.readReg64 Reg.x0
  let op    := fs.readReg32 Reg.x1
  if (op &&& 0xffffff7f#32) != FUTEX_WAKE then
    none
  else if uaddr.toNat % 4 != 0 then
    some ((fs.writeReg64 Reg.x0 (-EINVAL)).advancePC)
  else if !decide (uaddr.toNat + 4 ≤ USER_VA_LIMIT) then
    some ((fs.writeReg64 Reg.x0 EFAULT_RET).advancePC)
  else if (op &&& FUTEX_PRIVATE_FLAG) != 0#32 || fs.mem.canWrite uaddr 4 then
    some ((fs.writeReg64 Reg.x0 0#64).advancePC)
  else if !fs.mem.allPerm (·.r) uaddr 4 then
    some ((fs.writeReg64 Reg.x0 EFAULT_RET).advancePC)
  else
    none

/-- `SYS_BRK` (`214`) evaluator on `FastState`. -/
def fastExecBrk (fs : FastState) : Option FastState :=
  let addr := fs.readReg64 Reg.x0
  if addr == 0#64 || addr.ult fs.brkStart then
    some ((fs.writeReg64 Reg.x0 fs.brk).advancePC)
  else
    let oldPage := Arm64.pageAlignUp fs.brk.toNat
    let newPage := Arm64.pageAlignUp addr.toNat
    if newPage == oldPage then
      some (((fastSetBrk fs addr).writeReg64 Reg.x0 addr).advancePC)
    else if decide (newPage < oldPage) then
      let shrinkBase := BitVec.ofNat 64 newPage
      let shrinkBytes := oldPage - newPage
      if fs.mem.canMap shrinkBase shrinkBytes then
        some ((fs.writeReg64 Reg.x0 fs.brk).advancePC)
      else if !fs.mem.allPerm (fun p => !p.frozen) shrinkBase shrinkBytes then
        none
      else if !decide (oldPage ≤ USER_VA_LIMIT) then
        none
      else
        let reclaimed := fs.mem.countRw shrinkBase shrinkBytes
        let mem := fs.mem.unmapNonFrozen shrinkBase shrinkBytes
        some (((((fastSetBrk fs addr).setMem mem |>
          fun st => fastSetPhysMemAvail st (fs.physMemAvail + reclaimed)).writeReg64
            Reg.x0 addr)).advancePC)
    else
      let growBytes := newPage - oldPage
      if !decide (newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT) ||
          !fs.mem.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP) then
        some ((fs.writeReg64 Reg.x0 fs.brk).advancePC)
      else if !decide (growBytes ≤ fs.physMemAvail) then
        some (fs.setStatus .OutOfMemory)
      else
        let mem := fs.mem.mapZero (BitVec.ofNat 64 oldPage) growBytes
        some (((((fastSetBrk fs addr).setMem mem |>
          fun st => fastSetPhysMemAvail st (fs.physMemAvail - growBytes)).writeReg64
            Reg.x0 addr)).advancePC)

/-- `SYS_MUNMAP` (`215`) evaluator on `FastState`. -/
def fastExecMunmap (fs : FastState) : Option FastState :=
  let addr := untaggedAddr (fs.readReg64 Reg.x0)
  let len := (fs.readReg64 Reg.x1).toNat
  let size := Arm64.pageAlignUp len
  if addr.toNat % PAGE_SIZE != 0 || len == 0 || !decide (addr.toNat + size ≤ 2 ^ 48) then
    some ((fs.writeReg64 Reg.x0 (-EINVAL)).advancePC)
  else if !fs.mem.allPerm (fun p => !p.frozen) addr size then
    none
  else
    let reclaimed := fs.mem.countRw addr size
    some (((fastSetPhysMemAvail (fs.setMem (fs.mem.unmapNonFrozen addr size))
      (fs.physMemAvail + reclaimed)).writeReg64 Reg.x0 0#64).advancePC)

/-- `SYS_MREMAP` (`216`) evaluator on `FastState`. -/
def fastExecMremap (fs : FastState) : Option FastState :=
  let oldAddr := untaggedAddr (fs.readReg64 Reg.x0)
  let oldLen := (fs.readReg64 Reg.x1).toNat
  let newLen := (fs.readReg64 Reg.x2).toNat
  let flags := fs.readReg64 Reg.x3
  if flags != MREMAP_MAYMOVE then
    none
  else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 ||
      !decide (newLen ≤ USER_VA_LIMIT) then
    some ((fs.writeReg64 Reg.x0 (-EINVAL)).advancePC)
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
    none
  else if fs.oracle.mremapRefusal fs.oracleIdx == some .enomem then
    some (((fastNextOracle fs).writeReg64 Reg.x0 (-ENOMEM)).advancePC)
  else
    let oldAligned := Arm64.pageAlignUp oldLen
    let newAligned := Arm64.pageAlignUp newLen
    if !decide (oldAddr.toNat + oldAligned ≤ USER_VA_LIMIT) then
      none
    else if !fs.mem.allPerm (fun p => !p.frozen) oldAddr oldAligned then
      none
    else if fs.mem.canMap oldAddr oldAligned then
      some (((fastNextOracle fs).writeReg64 Reg.x0 EFAULT_RET).advancePC)
    else if !fs.mem.allPerm (· == some Perm.rw) oldAddr oldAligned then
      none
    else if !fs.mem.allAnon oldAddr oldAligned then
      none
    else if fs.oracle.mremapRefusal fs.oracleIdx == some .efault then
      some (((fastNextOracle fs).writeReg64 Reg.x0 EFAULT_RET).advancePC)
    else
      let fmUnmapped := fs.mem.unmapNonFrozen oldAddr oldAligned
      match sanitizeMmapAddrFast fmUnmapped (fs.oracle.mmap fs.oracleIdx) newAligned with
      | none =>
        some (((fastNextOracle fs).writeReg64 Reg.x0 (-ENOMEM)).advancePC)
      | some newBase =>
        if !decide (newAligned ≤ fs.physMemAvail + oldAligned) then
          some (fs.setStatus .OutOfMemory)
        else
          let fm' := fs.mem.remapRw oldAddr oldAligned newBase newAligned
          let st1 := fastSetPhysMemAvail (fs.setMem fm') (fs.physMemAvail + oldAligned - newAligned)
          some (((fastNextOracle st1).writeReg64 Reg.x0 newBase).advancePC)

/-- `SYS_MMAP` (`222`) evaluator on `FastState`. -/
def fastExecMmap (fs : FastState) : Option FastState :=
  let len := (fs.readReg64 Reg.x1).toNat
  let prot := fs.readReg64 Reg.x2
  let flags := fs.readReg64 Reg.x3
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
      (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      fs.readReg64 Reg.x5 != 0#64 then
    none
  else if len == 0 then
    some ((fs.writeReg64 Reg.x0 (-EINVAL)).advancePC)
  else if flags == MMAP_FLAGS_PRIVATE_ANON_FIXED then
    let addr := fs.readReg64 Reg.x0
    let size := Arm64.pageAlignUp len
    if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
        !decide (addr.toNat + size ≤ 2 ^ 48) then
      none
    else if !fs.mem.allPerm (fun p => !p.frozen) addr size then
      none
    else
      let reclaimed := fs.mem.countRw addr size
      if prot == MMAP_PROT_NONE then
        let fm' := ((fs.mem.unmapNonFrozen addr size).mapZero addr size).setPermNonFrozen
          addr size Perm.protNone
        some (((fastSetPhysMemAvail (fs.setMem fm') (fs.physMemAvail + reclaimed)).writeReg64
          Reg.x0 addr).advancePC)
      else if !decide (size ≤ fs.physMemAvail + reclaimed) then
        some (fs.setStatus .OutOfMemory)
      else
        let fm' := (fs.mem.unmapNonFrozen addr size).mapZero addr size
        some (((fastSetPhysMemAvail (fs.setMem fm')
          (fs.physMemAvail + reclaimed - size)).writeReg64 Reg.x0 addr).advancePC)
  else
    let size := Arm64.pageAlignUp len
    match sanitizeMmapAddrFast fs.mem (fs.oracle.mmap fs.oracleIdx) size with
    | some base =>
      if prot == MMAP_PROT_NONE then
        let fm' := (fs.mem.mapZero base size).setPermNonFrozen base size Perm.protNone
        some (((fastNextOracle (fs.setMem fm')).writeReg64 Reg.x0 base).advancePC)
      else if !decide (size ≤ fs.physMemAvail) then
        some (fs.setStatus .OutOfMemory)
      else
        let fm' := fs.mem.mapZero base size
        let st1 := fastSetPhysMemAvail (fs.setMem fm') (fs.physMemAvail - size)
        some (((fastNextOracle st1).writeReg64 Reg.x0 base).advancePC)
    | none =>
      some (fs.setStatus .OutOfMemory)

/-- `SYS_MPROTECT` (`226`) evaluator on `FastState`. -/
def fastExecMprotect (fs : FastState) : Option FastState :=
  let addr := untaggedAddr (fs.readReg64 Reg.x0)
  let len := (fs.readReg64 Reg.x1).toNat
  let prot := fs.readReg64 Reg.x2
  let size := Arm64.pageAlignUp len
  if prot != MMAP_PROT_NONE && prot != MMAP_PROT_RW then
    none
  else if addr.toNat % PAGE_SIZE != 0 then
    some ((fs.writeReg64 Reg.x0 (-EINVAL)).advancePC)
  else if len == 0 then
    some ((fs.writeReg64 Reg.x0 0#64).advancePC)
  else if !decide (len ≤ 2 ^ 64 - PAGE_SIZE) || !decide (addr.toNat + size < 2 ^ 64) then
    some ((fs.writeReg64 Reg.x0 (-ENOMEM)).advancePC)
  else if !decide (addr.toNat + size ≤ 2 ^ 48) then
    none
  else if !fs.mem.allPerm (fun p => !p.frozen) addr size then
    none
  else if !fs.mem.allPerm (·.mapped) addr size then
    if fs.mem.canMap addr size then
      some ((fs.writeReg64 Reg.x0 (-ENOMEM)).advancePC)
    else
      none
  else if prot == MMAP_PROT_NONE then
    some (((fs.setMem (fs.mem.setPermNonFrozen addr size Perm.protNone)).writeReg64
      Reg.x0 0#64).advancePC)
  else
    let oldRw := fs.mem.countRw addr size
    let needed := size - oldRw
    if !decide (needed ≤ fs.physMemAvail) then
      some (fs.setStatus .OutOfMemory)
    else
      let fm' := fs.mem.setPermNonFrozen addr size Perm.rw
      some (((fastSetPhysMemAvail (fs.setMem fm') (fs.physMemAvail - needed)).writeReg64
        Reg.x0 0#64).advancePC)

/-- Dispatch `SVC #0` on `FastState` under `Arm64.Syscall.standard`. -/
def fastExecSyscallPlaced (fs : FastState) : Option FastState :=
  let nr := fs.readReg64 Reg.x8
  if nr == 25#64 then fastExecFcntl fs
  else if nr == 56#64 then fastExecOpenat fs
  else if nr == 57#64 then fastExecClose fs
  else if nr == 63#64 then fastExecRead fs
  else if nr == 64#64 then fastExecWrite fs
  else if nr == 80#64 then fastExecFstat fs
  else if nr == 93#64 || nr == 94#64 then some (fs.setStatus (.Exited (fs.readReg64 Reg.x0)))
  else if nr == 96#64 then some ((fs.writeReg64 Reg.x0 SIM_TID).advancePC)
  else if nr == 98#64 then fastExecFutex fs
  else if nr == 172#64 || nr == 178#64 then some ((fs.writeReg64 Reg.x0 SIM_TID).advancePC)
  else if nr == 214#64 then fastExecBrk fs
  else if nr == 215#64 then fastExecMunmap fs
  else if nr == 216#64 then fastExecMremap fs
  else if nr == 222#64 then fastExecMmap fs
  else if nr == 226#64 then fastExecMprotect fs
  else none

end Symbolic.BugInjection.Proofs.CliExec.FastSyscalls
