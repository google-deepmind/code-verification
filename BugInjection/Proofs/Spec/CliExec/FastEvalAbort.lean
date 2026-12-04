/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalAlu
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecBatched
public import BugInjection.Proofs.Spec.CliExec.SyscallSoundnessPlaced
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSound
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
import BugInjection.Proofs.Spec.CliExec.SyscallFsSound
import BugInjection.Proofs.Spec.CliExec.InstKeepsFrozen
import BugInjection.Proofs.Spec.CliExec.InitPlacedSound
import BugInjection.Proofs.Spec.CliExec.ElfRunDirectSound

/-!
# LSE/RCpc Atomic and Native `SIGABRT` Signal-Syscall Evaluators (`FastEvalAbort`)

Extends `PlacedExecCore.fastEvalInstPlaced` / `PlacedExecBatched.fastEvalInstPlacedB` without
invalidating cached non-LSE chunk `.olean`s:

1. Pure `FastState` evaluators for the 5 LSE/RCpc atomic opcodes (`.cas`, `.casp`, `.atomicRmw`,
   `.ldapr`, `.ldapurStlur`), combined into `fastEvalInstAbort` / `fastEvalInstAbortB` with
   `fastEvalInstAbort_eq_batched` and `fastEvalInstAbort_sound : EvalSoundPlaced fastEvalInstAbort`.
2. Standard LSE-capable chunk runners (`runElfChunkPlacedLseLHS`, `runElfChunkPlacedLseLHSB`,
   `runElfChunkPlacedLseLHS_eq_batched`, `ElfCkptReachablePlacedLse`,
   `cliRunElf_eq_of_ckpt_chain_lse`, `cliRunElf_of_elfFinalChunk_exited_lse`,
   `cliRunElf_of_elfFinalChunk_aborted_lse`) for bugs whose normal execution hits LSE atomics.
3. Lightweight signal-mask/pending state (`AbortSigState`) adding `rt_sigprocmask` (`135`),
   `tkill` (`130`), and `tgkill` (`131`) (`fastEvalInstAbortSig`) for native hook-free Rust
   `panic!` -> musl `abort()` -> `raise(SIGABRT)` -> `.Signaled 6#7` termination under
   `Program.pureMem`, together with signal-state preservation (`fastEvalInstAbort_sig_unchanged`)
   and `ElfImage.loadState` initial signal defaults (`loadState_sig_defaults`).
-/

namespace Symbolic.BugInjection.Proofs.CliExec.FastEvalAbort

public section

set_option autoImplicit false

open Arm64 (
  AtomicOp CpuProgram CpuState EFAULT_RET EINVAL ESRCH ExecStatus Instr LINUX_SIGABRT Mem Memory
  PID_MAX_LIMIT Program Reg SIGABRT_MASK SIG_DFL SIG_UNBLOCKABLE_MASK SYS_RT_SIGPROCMASK SYS_TGKILL
  SYS_TKILL State Step Steps Width MemWidth checkRegSPAligned evalAtomicOp evalSvc
  execBrk execClose execExit execFcntl execFstat execFutex execGetpid execInstWithSvc
  execMmap execMprotect execMremap execMunmap execOpenat execRead execRtSigprocmask
  execSetTidAddress execTgkill execTkill execWrite leBytes64
)
open Arm64.Process (ElfImage ProcessInputs ProcessOutcome)
open CryptoVerification.SignalSession (CliElfAddrs Inputs cliProcessInputs cliRun cliRunElf filesOf)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  BinTree btGet btGet_btSet_ne btGet_btSet_same btSet withForcedBV withForcedBV_eq
  withForcedBinTree withForcedBinTree_eq
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar (
  fastCheckRegSPAligned fastCheckRegSPAligned_eq writeSized2_setMem_agrees writeSized_setMem_agrees
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (
  FastProgPlaced FastReachablePlacedCore ICachePlacedSound PrebuiltElfPlaced StepEntryPlaced
  btSetStepPlaced checkFastAborted checkFastAborted_sound checkFastExited checkFastExited0
  checkFastExited0_sound checkFastExited_sound fastEvalInstPlaced fastRunChunkCachedPlacedCore
  fastRunChunkCachedPlacedCore_eq fastStepPlacedCore icachePlacedSound_empty
  initFastStateFromBasePlaced lookupStepEntryPlaced progPlacedDepth progPlacedWordBound
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecBatched (
  fastEvalInstPlacedB fastEvalInstPlaced_eq_batched
)
open Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced (
  EvalSoundPlaced fastEvalInstPlaced_sound
  syscall_standard_brk syscall_standard_close syscall_standard_exit syscall_standard_exitGroup
  syscall_standard_fcntl syscall_standard_fstat syscall_standard_futex syscall_standard_getpid
  syscall_standard_gettid syscall_standard_mmap syscall_standard_mprotect syscall_standard_mremap
  syscall_standard_munmap syscall_standard_openat syscall_standard_read
  syscall_standard_setTidAddress syscall_standard_write
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound (
  FastProgSoundPlaced cliRun_eq_some_of_signaled cliRun_eq_some_of_steps
  fastReachablePlacedCore_sound keepsFrozen_refl keepsFrozen_trans
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (
  ElfFullSpecPlaced MkCkpt ckptInit headerElfOfFullPlaced initFastStateFromBasePlaced_congr
  prebuiltOfFullPlaced runElfChunkPlacedRHS
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullValidElf)
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound (
  canWrite_congr_perm canWrite_split keepsFrozen_of_cells_eq keepsFrozen_writeBytes
  keepsFrozen_writeSized perm_writeSized_eq
)
open Symbolic.BugInjection.Proofs.CliExec.InstKeepsFrozen (cells_eq_of_keepsFrozen)
open Symbolic.BugInjection.Proofs.CliExec.ElfRunDirectSound (initFastStateFromBaseElf_sound_of_valid)

/-! ## 1. Pure `FastState` Evaluators for the 5 LSE/RCpc Atomic Opcodes -/

/-- Evaluator for `Instr.cas` (`CAS{A}{L}{B,H}`) on `FastState`, matching `execInstWithSvc`. -/
@[expose] def fastExecCas (sz : MemWidth) (rs rn rt : Reg) (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    if !sz.isAligned ea then
      none
    else if !(fs.mem.canRead ea sz.bytes && fs.mem.canWrite ea sz.bytes) then
      none
    else
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      let old := fs.mem.readSized sz false ea
      let rsv := fs.readReg64 rs
      let expected : BitVec 64 :=
        match sz with
        | .B8 => (rsv.truncate 8).zeroExtend 64
        | .H16 => (rsv.truncate 16).zeroExtend 64
        | .W32 => (rsv.truncate 32).zeroExtend 64
        | .X64 => rsv
      let fs1 :=
        if old == expected then fs.setMem (fs.mem.writeSized sz ea (fs.readReg64 rt)) else fs
      some (fs1.writeReg w rs old).advancePC

/-- Evaluator for `Instr.casp` (`CASP{A}{L}`) on `FastState`, matching `execInstWithSvc`. -/
@[expose] def fastExecCasp (sz : MemWidth) (rs rs2 rn rt rt2 : Reg) (fs : FastState) :
    Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
    if (ea &&& (step + step - 1#64)) != 0#64 then
      none
    else if !(fs.mem.canRead ea (2 * sz.bytes) && fs.mem.canWrite ea (2 * sz.bytes)) then
      none
    else
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      let old1 := fs.mem.readSized sz false ea
      let old2 := fs.mem.readSized sz false (ea + step)
      let cmp := old1 == (fs.readReg w rs) && old2 == (fs.readReg w rs2)
      let fs1 :=
        if cmp then
          fs.setMem ((fs.mem.writeSized sz ea (fs.readReg64 rt)).writeSized sz (ea + step)
            (fs.readReg64 rt2))
        else fs
      some ((fs1.writeReg w rs old1).writeReg w rs2 old2).advancePC

/-- Evaluator for `Instr.atomicRmw` (`LD<op>*`, `ST<op>*`, `SWP*`) on `FastState`, matching
`execInstWithSvc`. -/
@[expose] def fastExecAtomicRmw (op : AtomicOp) (sz : MemWidth) (rs rn rt : Reg)
    (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    if !sz.isAligned ea then
      none
    else if !(fs.mem.canRead ea sz.bytes && fs.mem.canWrite ea sz.bytes) then
      none
    else
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      let old := fs.mem.readSized sz false ea
      let new := evalAtomicOp op sz old (fs.readReg64 rs)
      some ((fs.setMem (fs.mem.writeSized sz ea new)).writeReg w rt old).advancePC

/-- Evaluator for `Instr.ldapr` (`LDAPR*`) on `FastState`, matching `execInstWithSvc`. -/
@[expose] def fastExecLdapr (sz : MemWidth) (rn rt : Reg) (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    if !sz.isAligned ea then
      none
    else if !fs.mem.canRead ea sz.bytes then
      none
    else
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      some (fs.writeReg w rt (fs.mem.readSized sz false ea)).advancePC

/-- Evaluator for `Instr.ldapurStlur` (`STLUR*` / `LDAPUR*` / `LDAPURS*`) on `FastState`,
matching `execInstWithSvc`. -/
@[expose] def fastExecLdapurStlur (sz : MemWidth) (opc : BitVec 2) (rn rt : Reg)
    (offset : BitVec 64) (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn + offset
    if !sz.isAligned ea then
      none
    else if opc == 0#2 then
      if !fs.mem.canWrite ea sz.bytes then
        none
      else
        some (fs.setMem (fs.mem.writeSized sz ea (fs.readReg64 rt))).advancePC
    else if !fs.mem.canRead ea sz.bytes then
      none
    else if opc == 1#2 then
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      some (fs.writeReg w rt (fs.mem.readSized sz false ea)).advancePC
    else if opc == 2#2 then
      some (fs.writeReg .W64 rt (fs.mem.readSized sz true ea)).advancePC
    else
      some (fs.writeReg .W32 rt (fs.mem.readSized sz true ea)).advancePC

/-- LSE/RCpc-extended instruction evaluator on `FastState`, delegating all other instructions to
`PlacedExecCore.fastEvalInstPlaced`. -/
@[expose] def fastEvalInstAbort (inst : Arm64.Instr) (fs : FastState) : Option FastState :=
  match inst with
  | .casp sz _acq _rel rs rs2 rn rt rt2 => fastExecCasp sz rs rs2 rn rt rt2 fs
  | .ldapurStlur sz opc rn rt offset => fastExecLdapurStlur sz opc rn rt offset fs
  | _ => fastEvalInstPlaced inst fs

/-- Cache-line-batched counterpart of `fastEvalInstAbort`, delegating all other instructions to
`PlacedExecBatched.fastEvalInstPlacedB`. -/
@[expose] def fastEvalInstAbortB (inst : Arm64.Instr) (fs : FastState) : Option FastState :=
  match inst with
  | .casp sz _acq _rel rs rs2 rn rt rt2 => fastExecCasp sz rs rs2 rn rt rt2 fs
  | .ldapurStlur sz opc rn rt offset => fastExecLdapurStlur sz opc rn rt offset fs
  | _ => fastEvalInstPlacedB inst fs

theorem fastEvalInstAbort_eq_batched :
    fastEvalInstAbort = fastEvalInstAbortB := by
  funext inst fs
  cases inst with
  | casp _ _ _ _ _ _ _ _ => rfl
  | ldapurStlur _ _ _ _ _ => rfl
  | _ =>
    dsimp only [fastEvalInstAbort, fastEvalInstAbortB]
    exact congrFun (congrFun fastEvalInstPlaced_eq_batched _) fs

theorem fastEvalInstAbort_of_placed {inst : Arm64.Instr} {fs fs' : FastState}
    (h : fastEvalInstPlaced inst fs = some fs') :
    fastEvalInstAbort inst fs = some fs' := by
  cases inst with
  | casp _ _ _ _ _ _ _ _ => nomatch h
  | ldapurStlur _ _ _ _ _ => nomatch h
  | _ => exact h

/-! ## 2. Soundness (`Agrees` + `KeepsFrozen`) for the 5 LSE/RCpc Opcodes -/

private theorem state_writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl

private theorem state_writeReg_mem (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem :=
  state_writeReg64_mem s r _

private theorem state_advancePC_mem (s : State) : s.advancePC.mem = s.mem := rfl

private theorem state_setMem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl

private theorem fastExecCas_branch {c : Bool} {fs1 fs2 : FastState} {s1 s2 : State}
    {w : Width} {rs : Reg} {old : BitVec 64}
    (ht : fs1.Agrees s1 ∧ s2.mem.KeepsFrozen s1.mem)
    (hf : fs2.Agrees s2 ∧ s2.mem.KeepsFrozen s2.mem) :
    (((if c = true then fs1 else fs2).writeReg w rs old).advancePC).Agrees
      (((if c = true then s1 else s2).writeReg w rs old).advancePC) ∧
    s2.mem.KeepsFrozen (((if c = true then s1 else s2).writeReg w rs old).advancePC).mem := by
  cases c
  · exact ⟨FastState.advancePC_agrees (FastState.writeReg_agrees hf.1 w rs old),
      by rw [state_advancePC_mem, state_writeReg_mem]; exact hf.2⟩
  · exact ⟨FastState.advancePC_agrees (FastState.writeReg_agrees ht.1 w rs old),
      by rw [state_advancePC_mem, state_writeReg_mem]; exact ht.2⟩

private theorem fastExecCasp_branch {c : Bool} {fs1 fs2 : FastState} {s1 s2 : State}
    {w : Width} {rs rs2 : Reg} {old1 old2 : BitVec 64}
    (ht : fs1.Agrees s1 ∧ s2.mem.KeepsFrozen s1.mem)
    (hf : fs2.Agrees s2 ∧ s2.mem.KeepsFrozen s2.mem) :
    ((((if c = true then fs1 else fs2).writeReg w rs old1).writeReg w rs2 old2).advancePC).Agrees
      ((((if c = true then s1 else s2).writeReg w rs old1).writeReg w rs2 old2).advancePC) ∧
    s2.mem.KeepsFrozen
      ((((if c = true then s1 else s2).writeReg w rs old1).writeReg w rs2 old2).advancePC).mem := by
  cases c
  · exact ⟨FastState.advancePC_agrees
      (FastState.writeReg_agrees (FastState.writeReg_agrees hf.1 w rs old1) w rs2 old2),
      by rw [state_advancePC_mem, state_writeReg_mem, state_writeReg_mem]; exact hf.2⟩
  · exact ⟨FastState.advancePC_agrees
      (FastState.writeReg_agrees (FastState.writeReg_agrees ht.1 w rs old1) w rs2 old2),
      by rw [state_advancePC_mem, state_writeReg_mem, state_writeReg_mem]; exact ht.2⟩

private theorem fastExecCas_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    (heval : fastExecCas sz rs rn rt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.cas sz acq rel rs rn rt) s) ∧
      s.mem.KeepsFrozen (execInstWithSvc svc (.cas sz acq rel rs rn rt) s).mem := by
  unfold fastExecCas at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn] at heval
  simp only [execInstWithSvc]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hal : sz.isAligned (s.readReg64 rn)
    · simp [hal] at heval
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      rw [FastMem.canRead_eq h.mem, FastMem.canWrite_eq h.mem] at heval
      cases hcr : s.mem.canRead (s.readReg64 rn) sz.bytes
      · simp [hcr] at heval
      · cases hcw : s.mem.canWrite (s.readReg64 rn) sz.bytes
        · simp [hcr, hcw] at heval
        · simp only [hcr, hcw, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          rw [FastMem.readSized_eq h.mem, FastState.readReg64_eq h rs,
              FastState.readReg64_eq h rt] at heval
          injection heval with heval; subst heval
          exact fastExecCas_branch
            ⟨writeSized_setMem_agrees h sz _ _,
              by rw [state_setMem_mem]; exact keepsFrozen_writeSized hcw⟩
            ⟨h, keepsFrozen_refl s.mem⟩

private theorem fastExecCasp_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {sz : MemWidth} {acq rel : Bool} {rs rs2 rn rt rt2 : Reg}
    (heval : fastExecCasp sz rs rs2 rn rt rt2 fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.casp sz acq rel rs rs2 rn rt rt2) s) ∧
      s.mem.KeepsFrozen (execInstWithSvc svc (.casp sz acq rel rs rs2 rn rt rt2) s).mem := by
  unfold fastExecCasp at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn] at heval
  simp only [execInstWithSvc]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hal :
        (((s.readReg64 rn) &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64)
    · simp only [hal, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      rw [FastMem.canRead_eq h.mem, FastMem.canWrite_eq h.mem] at heval
      cases hcr : s.mem.canRead (s.readReg64 rn) (2 * sz.bytes)
      · simp [hcr] at heval
      · cases hcw : s.mem.canWrite (s.readReg64 rn) (2 * sz.bytes)
        · simp [hcr, hcw] at heval
        · simp only [hcr, hcw, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          rw [FastMem.readSized_eq h.mem, FastMem.readSized_eq h.mem,
              FastState.readReg_eq h _ rs, FastState.readReg_eq h _ rs2,
              FastState.readReg64_eq h rt, FastState.readReg64_eq h rt2] at heval
          injection heval with heval; subst heval
          refine fastExecCasp_branch ⟨writeSized2_setMem_agrees h sz _ _ _ _, ?_⟩
            ⟨h, keepsFrozen_refl s.mem⟩
          rw [state_setMem_mem]
          have hcw' : s.mem.canWrite (s.readReg64 rn) (sz.bytes + sz.bytes) = true := by
            simpa only [Nat.two_mul] using hcw
          obtain ⟨hcw1, hcw2⟩ := canWrite_split hcw'
          have hkf1 := keepsFrozen_writeSized (val := s.readReg64 rt) hcw1
          have hcw2' :
              (s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)).canWrite
                (s.readReg64 rn + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
            rw [canWrite_congr_perm (perm_writeSized_eq s.mem sz (s.readReg64 rn) (s.readReg64 rt))]
            exact hcw2
          exact keepsFrozen_trans hkf1 (keepsFrozen_writeSized (val := s.readReg64 rt2) hcw2')
    · simp [hal] at heval

private theorem fastExecAtomicRmw_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {op : AtomicOp} {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    (heval : fastExecAtomicRmw op sz rs rn rt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.atomicRmw op sz acq rel rs rn rt) s) ∧
      s.mem.KeepsFrozen (execInstWithSvc svc (.atomicRmw op sz acq rel rs rn rt) s).mem := by
  unfold fastExecAtomicRmw at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn] at heval
  simp only [execInstWithSvc]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hal : sz.isAligned (s.readReg64 rn)
    · simp [hal] at heval
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      rw [FastMem.canRead_eq h.mem, FastMem.canWrite_eq h.mem] at heval
      cases hcr : s.mem.canRead (s.readReg64 rn) sz.bytes
      · simp [hcr] at heval
      · cases hcw : s.mem.canWrite (s.readReg64 rn) sz.bytes
        · simp [hcr, hcw] at heval
        · simp only [hcr, hcw, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          rw [FastMem.readSized_eq h.mem, FastState.readReg64_eq h rs] at heval
          injection heval with heval; subst heval
          refine ⟨FastState.advancePC_agrees
            (FastState.writeReg_agrees (writeSized_setMem_agrees h sz _ _) _ rt _), ?_⟩
          rw [state_advancePC_mem, state_writeReg_mem, state_setMem_mem]
          exact keepsFrozen_writeSized hcw

private theorem fastExecLdapr_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {sz : MemWidth} {rn rt : Reg}
    (heval : fastExecLdapr sz rn rt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.ldapr sz rn rt) s) ∧
      s.mem.KeepsFrozen (execInstWithSvc svc (.ldapr sz rn rt) s).mem := by
  unfold fastExecLdapr at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn] at heval
  simp only [execInstWithSvc]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hal : sz.isAligned (s.readReg64 rn)
    · simp [hal] at heval
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      rw [FastMem.canRead_eq h.mem] at heval
      cases hcr : s.mem.canRead (s.readReg64 rn) sz.bytes
      · simp [hcr] at heval
      · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        rw [FastMem.readSized_eq h.mem] at heval
        injection heval with heval; subst heval
        refine ⟨FastState.advancePC_agrees (FastState.writeReg_agrees h _ rt _), ?_⟩
        rw [state_advancePC_mem, state_writeReg_mem]
        exact keepsFrozen_refl s.mem

private theorem fastExecLdapurStlur_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {sz : MemWidth} {opc : BitVec 2} {rn rt : Reg} {offset : BitVec 64}
    (heval : fastExecLdapurStlur sz opc rn rt offset fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.ldapurStlur sz opc rn rt offset) s) ∧
      s.mem.KeepsFrozen (execInstWithSvc svc (.ldapurStlur sz opc rn rt offset) s).mem := by
  unfold fastExecLdapurStlur at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn] at heval
  simp only [execInstWithSvc]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hal : sz.isAligned (s.readReg64 rn + offset)
    · simp [hal] at heval
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      cases hop0 : (opc == 0#2)
      · simp only [hop0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        rw [FastMem.canRead_eq h.mem] at heval
        cases hcr : s.mem.canRead (s.readReg64 rn + offset) sz.bytes
        · simp [hcr] at heval
        · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          cases hop1 : (opc == 1#2)
          · simp only [hop1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            cases hop2 : (opc == 2#2)
            · simp only [hop2, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              rw [FastMem.readSized_eq h.mem] at heval
              injection heval with heval; subst heval
              refine ⟨FastState.advancePC_agrees (FastState.writeReg_agrees h .W32 rt _), ?_⟩
              rw [state_advancePC_mem, state_writeReg_mem]
              exact keepsFrozen_refl s.mem
            · simp only [hop2, ↓reduceIte] at heval ⊢
              rw [FastMem.readSized_eq h.mem] at heval
              injection heval with heval; subst heval
              refine ⟨FastState.advancePC_agrees (FastState.writeReg_agrees h .W64 rt _), ?_⟩
              rw [state_advancePC_mem, state_writeReg_mem]
              exact keepsFrozen_refl s.mem
          · simp only [hop1, ↓reduceIte] at heval ⊢
            rw [FastMem.readSized_eq h.mem] at heval
            injection heval with heval; subst heval
            refine ⟨FastState.advancePC_agrees (FastState.writeReg_agrees h _ rt _), ?_⟩
            rw [state_advancePC_mem, state_writeReg_mem]
            exact keepsFrozen_refl s.mem
      · simp only [hop0, ↓reduceIte] at heval ⊢
        rw [FastMem.canWrite_eq h.mem] at heval
        cases hcw : s.mem.canWrite (s.readReg64 rn + offset) sz.bytes
        · simp [hcw] at heval
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          rw [FastState.readReg64_eq h rt] at heval
          injection heval with heval; subst heval
          refine ⟨FastState.advancePC_agrees (writeSized_setMem_agrees h sz _ _), ?_⟩
          rw [state_advancePC_mem, state_setMem_mem]
          exact keepsFrozen_writeSized hcw

/-- `EvalSoundPlaced` contract (`Agrees` + `KeepsFrozen`) for `fastEvalInstAbort`. -/
theorem fastEvalInstAbort_sound : EvalSoundPlaced fastEvalInstAbort := by
  intro prog hsvc inst fs fs' s hag heval
  cases inst with
  | casp sz acq rel rs rs2 rn rt rt2 =>
    simpa only [CpuProgram.evalInst] using fastExecCasp_sound hag (evalSvc prog.svc) heval
  | ldapurStlur sz opc rn rt offset =>
    simpa only [CpuProgram.evalInst] using fastExecLdapurStlur_sound hag (evalSvc prog.svc) heval
  | _ => exact fastEvalInstPlaced_sound hsvc hag heval

/-! ## 3. Standard LSE-Capable Chunk Runners (for Non-Abort Calls Using LSE Atomics) -/

abbrev fastRunChunkCachedPlacedLse : FastProgPlaced → Nat → FastState → Option FastState :=
  fastRunChunkCachedPlacedCore fastEvalInstAbort

abbrev fastRunChunkCachedPlacedLseB : FastProgPlaced → Nat → FastState → Option FastState :=
  fastRunChunkCachedPlacedCore fastEvalInstAbortB

theorem fastRunChunkCachedPlacedLse_eq_batched (fp : FastProgPlaced) (k : Nat) (fs : FastState) :
    fastRunChunkCachedPlacedLse fp k fs = fastRunChunkCachedPlacedLseB fp k fs := by
  unfold fastRunChunkCachedPlacedLse fastRunChunkCachedPlacedLseB
  rw [fastEvalInstAbort_eq_batched]

/-- LSE-capable counterpart of `ElfFullSpecPlacedCore.runElfChunkPlacedLHS`. -/
@[expose] def runElfChunkPlacedLseLHS (fs : ElfFullSpecPlaced) (inp : Inputs) (k : Nat)
    (src : MkCkpt) : Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlaced (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 => fastRunChunkCachedPlacedLse pb.prog k (src pb fs0)

/-- Cache-line-batched counterpart of `runElfChunkPlacedLseLHS`. -/
@[expose] def runElfChunkPlacedLseLHSB (fs : ElfFullSpecPlaced) (inp : Inputs) (k : Nat)
    (src : MkCkpt) : Option FastState :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlaced (headerElfOfFullPlaced fs) pb inp with
  | none => none
  | some fs0 => fastRunChunkCachedPlacedLseB pb.prog k (src pb fs0)

theorem runElfChunkPlacedLseLHS_eq_batched (fs : ElfFullSpecPlaced) (inp : Inputs) (k : Nat)
    (src : MkCkpt) :
    runElfChunkPlacedLseLHS fs inp k src = runElfChunkPlacedLseLHSB fs inp k src := by
  unfold runElfChunkPlacedLseLHS runElfChunkPlacedLseLHSB
  dsimp only
  cases initFastStateFromBasePlaced (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs) inp with
  | none => rfl
  | some fs0 => exact fastRunChunkCachedPlacedLse_eq_batched _ k _

/-- LSE-capable final `.exited 0` chunk checker. -/
@[expose] def checkElfFinalChunkPlacedExited0Lse (fs : ElfFullSpecPlaced) (inp : Inputs)
    (k : Nat) (src : MkCkpt) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlaced (headerElfOfFullPlaced fs) pb inp with
  | none => false
  | some fs0 =>
    match fastRunChunkCachedPlacedLse pb.prog k (src pb fs0) with
    | none => false
    | some fsf => checkFastExited0 fsf outStdout outFiles

/-- LSE-capable final `.exited code` chunk checker. -/
@[expose] def checkElfFinalChunkPlacedExitedLse (fs : ElfFullSpecPlaced) (inp : Inputs)
    (k : Nat) (src : MkCkpt) (code : BitVec 64) (outStdout : List (BitVec 8))
    (outFiles : List (String × List (BitVec 8))) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlaced (headerElfOfFullPlaced fs) pb inp with
  | none => false
  | some fs0 =>
    match fastRunChunkCachedPlacedLse pb.prog k (src pb fs0) with
    | none => false
    | some fsf => checkFastExited fsf code outStdout outFiles

/-- LSE-capable reachability from `fs0` to `dst (prebuiltOfFullPlaced fs) fs0`. -/
@[expose] def ElfCkptReachablePlacedLse (fs : ElfFullSpecPlaced) (inp : Inputs) (dst : MkCkpt) :
    Prop :=
  ∀ fs0 : FastState,
    initFastStateFromBasePlaced (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs) inp =
      some fs0 →
    FastReachablePlacedCore fastEvalInstAbort (prebuiltOfFullPlaced fs).prog fs0
      (dst (prebuiltOfFullPlaced fs) fs0)

theorem ElfCkptReachablePlacedLse.init {fs : ElfFullSpecPlaced} {inp : Inputs} :
    ElfCkptReachablePlacedLse fs inp ckptInit := by
  intro fs0 _
  exact .refl fs0

theorem ElfCkptReachablePlacedLse.step {fs : ElfFullSpecPlaced} {inp : Inputs} {src dst : MkCkpt}
    {k : Nat}
    (hprev : ElfCkptReachablePlacedLse fs inp src)
    (hchunk : runElfChunkPlacedLseLHS fs inp k src = runElfChunkPlacedRHS fs inp dst) :
    ElfCkptReachablePlacedLse fs inp dst := by
  intro fs0 hinit
  have h1 := hprev fs0 hinit
  unfold runElfChunkPlacedLseLHS runElfChunkPlacedRHS at hchunk
  dsimp only at hchunk
  rw [hinit] at hchunk
  dsimp only at hchunk
  exact .trans h1 (.pow2 k (fastRunChunkCachedPlacedCore_eq hchunk))

private theorem reach_of_elfFinalChunkLse_aux
    {addrs : CliElfAddrs} {elf : ElfImage} {fs : ElfFullSpecPlaced} {inp : Inputs}
    {k : Nat} {src : MkCkpt} {checkF : FastState → Bool}
    (hv : ElfFullValidElf addrs elf fs)
    (hreach : ElfCkptReachablePlacedLse fs inp src)
    (hok : (let pb := prebuiltOfFullPlaced fs
            match initFastStateFromBasePlaced (headerElfOfFullPlaced fs) pb inp with
            | none => false
            | some fs0 =>
              match fastRunChunkCachedPlacedLse pb.prog k (src pb fs0) with
              | none => false
              | some fsf => checkF fsf) = true) :
    ∃ (fs0 fsf : FastState),
      initFastStateFromBasePlaced elf (prebuiltOfFullPlaced fs) inp = some fs0 ∧
      FastReachablePlacedCore fastEvalInstAbort (prebuiltOfFullPlaced fs).prog fs0 fsf ∧
      checkF fsf = true := by
  dsimp only at hok
  cases hinit_h : initFastStateFromBasePlaced (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs) inp with
  | none => rw [hinit_h] at hok; nomatch hok
  | some fs0 =>
    rw [hinit_h] at hok
    dsimp only at hok
    have hinit_e : initFastStateFromBasePlaced elf (prebuiltOfFullPlaced fs) inp = some fs0 := by
      rw [initFastStateFromBasePlaced_congr (e1 := elf) (e2 := headerElfOfFullPlaced fs)
        (prebuiltOfFullPlaced fs) inp
        hv.entry_eq hv.phdrVaddr_eq hv.phent_eq hv.phnum_eq hv.brkStart_eq,
        hinit_h]
    cases hrun : fastRunChunkCachedPlacedLse (prebuiltOfFullPlaced fs).prog k
        (src (prebuiltOfFullPlaced fs) fs0) with
    | none => rw [hrun] at hok; nomatch hok
    | some fsf =>
      rw [hrun] at hok
      exact ⟨fs0, fsf, hinit_e,
        .trans (hreach fs0 hinit_h) (.pow2 k (fastRunChunkCachedPlacedCore_eq hrun)), hok⟩

/-- Direct-ELF exit soundness for an LSE-capable checkpoint chain terminating with `.exited code`. -/
theorem cliRunElf_of_elfFinalChunk_exited_lse
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp fastInp : Inputs} {k : Nat} {src : MkCkpt}
    {code : BitVec 64} {realStdout fastStdout : List (BitVec 8)}
    {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfCkptReachablePlacedLse fs fastInp src)
    (hok : checkElfFinalChunkPlacedExitedLse fs fastInp k src code fastStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited (code.toNat % 256) realStdout (filesOf outFiles)) := by
  subst hinp hstd
  obtain ⟨fs0, fsf, hinit, htot, hchk⟩ := reach_of_elfFinalChunkLse_aux hv hreach hok
  obtain ⟨s0, hload, hag0, hfp⟩ := initFastStateFromBaseElf_sound_of_valid hv hinit
  obtain ⟨sf, hsteps, hagf, _⟩ :=
    fastReachablePlacedCore_sound htot fastEvalInstAbort_sound hfp hag0 (keepsFrozen_refl _)
  obtain ⟨hst, hout⟩ := checkFastExited_sound hagf hchk
  exact cliRun_eq_some_of_steps hload hsteps hst hout

/-- Direct-ELF `.exited 0` soundness for an LSE-capable checkpoint chain. -/
theorem cliRunElf_eq_of_ckpt_chain_lse
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp fastInp : Inputs} {k : Nat} {src : MkCkpt}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfCkptReachablePlacedLse fs fastInp src)
    (hok : checkElfFinalChunkPlacedExited0Lse fs fastInp k src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_of_elfFinalChunk_exited_lse hv hinp hstd hreach hok

/-- Alias matching `ElfRunDirectSound.cliRunElf_of_elfFinalChunk`. -/
theorem cliRunElf_of_elfFinalChunk_lse
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp fastInp : Inputs} {k : Nat} {src : MkCkpt}
    {realStdout fastStdout : List (BitVec 8)} {outFiles : List (String × List (BitVec 8))}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : realInp = fastInp)
    (hstd : realStdout = fastStdout)
    (hreach : ElfCkptReachablePlacedLse fs fastInp src)
    (hok : checkElfFinalChunkPlacedExited0Lse fs fastInp k src fastStdout outFiles = true) :
    cliRunElf elf addrs realInp =
      some (.exited 0 realStdout (filesOf outFiles)) :=
  cliRunElf_eq_of_ckpt_chain_lse hv hinp hstd hreach hok

/-! ## 4. Signal-State Preservation & Native `SIGABRT` (`rt_sigprocmask`, `tkill`, `tgkill`) -/

/-- Agreement of the three signal-delivery state fields (`sigMask`, `sigPending`, `sigActions`)
not stored on `FastState`. -/
@[expose] def SigEq (s1 s2 : State) : Prop :=
  s1.sigMask = s2.sigMask ∧ s1.sigPending = s2.sigPending ∧ s1.sigActions = s2.sigActions

theorem SigEq.refl (s : State) : SigEq s s := ⟨rfl, rfl, rfl⟩

theorem SigEq.trans {s1 s2 s3 : State} (h1 : SigEq s1 s2) (h2 : SigEq s2 s3) : SigEq s1 s3 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

/-- `ElfImage.loadState` initializes `sigMask = 0`, `sigPending = 0`, and `sigActions = fun _ => {}`. -/
theorem loadState_sig_defaults {elf : ElfImage} {pinputs : ProcessInputs} {s0 : State}
    (hload : elf.loadState pinputs = .ok s0) :
    s0.sigMask = 0#64 ∧ s0.sigPending = 0#64 ∧ s0.sigActions = fun _ => {} := by
  unfold ElfImage.loadState at hload
  dsimp only [bind, Except.bind, pure, Except.pure] at hload
  split at hload; · cases hload
  split at hload; · cases hload
  split at hload; · cases hload
  cases hstk : Arm64.Process.buildInitialStack elf pinputs with
  | error e => rw [hstk] at hload; cases hload
  | ok p =>
    rw [hstk] at hload
    cases hload
    exact ⟨rfl, rfl, rfl⟩

private theorem sigEq_writeReg64 {s0 s : State} {r : Reg} {v : BitVec 64} (h : SigEq s s0) :
    SigEq (s.writeReg64 r v) s0 := by
  cases r with
  | gpr idx => simp only [CpuState.writeReg64]; split <;> exact h
  | sp => exact h
  | xzr => exact h

private theorem sigEq_writeReg32 {s0 s : State} {r : Reg} {v : BitVec 32} (h : SigEq s s0) :
    SigEq (s.writeReg32 r v) s0 := sigEq_writeReg64 h

private theorem sigEq_writeReg {s0 s : State} {w : Width} {r : Reg} {v : BitVec 64}
    (h : SigEq s s0) : SigEq (s.writeReg w r v) s0 := sigEq_writeReg64 h

private theorem sigEq_writeVReg128 {s0 s : State} {idx : BitVec 5} {v : BitVec 128}
    (h : SigEq s s0) : SigEq (s.writeVReg128 idx v) s0 := h

private theorem sigEq_writeVReg64 {s0 s : State} {idx : BitVec 5} {v : BitVec 64}
    (h : SigEq s s0) : SigEq (s.writeVReg64 idx v) s0 := h

private theorem sigEq_writeVReg32 {s0 s : State} {idx : BitVec 5} {v : BitVec 32}
    (h : SigEq s s0) : SigEq (s.writeVReg32 idx v) s0 := h

private theorem sigEq_setPC {s0 s : State} {pc : BitVec 64} (h : SigEq s s0) :
    SigEq (s.setPC pc) s0 := h

private theorem sigEq_advancePC {s0 s : State} (h : SigEq s s0) :
    SigEq s.advancePC s0 := h

private theorem sigEq_setPState {s0 s : State} {ps : Arm64.PState} (h : SigEq s s0) :
    SigEq (s.setPState ps) s0 := h

private theorem sigEq_setFpsr {s0 s : State} {f : BitVec 32} (h : SigEq s s0) :
    SigEq (s.setFpsr f) s0 := h

private theorem sigEq_orFpsr {s0 s : State} {f : BitVec 32} (h : SigEq s s0) :
    SigEq (s.orFpsr f) s0 := h

private theorem sigEq_setDit {s0 s : State} {d : Bool} (h : SigEq s s0) :
    SigEq (s.setDit d) s0 := h

private theorem sigEq_setMem {s0 s : State} {m : Memory} (h : SigEq s s0) :
    SigEq (s.setMem m) s0 := h

private theorem sigEq_setStatus {s0 s : State} {st : ExecStatus} (h : SigEq s s0) :
    SigEq (s.setStatus st) s0 := h

private theorem sigEq_setBrk {s0 s : State} {b : BitVec 64} (h : SigEq s s0) :
    SigEq (s.setBrk b) s0 := h

private theorem sigEq_setPhysMemAvail {s0 s : State} {n : Nat} (h : SigEq s s0) :
    SigEq (s.setPhysMemAvail n) s0 := h

private theorem sigEq_setFs {s0 s : State} {ffs : Arm64.FsState} (h : SigEq s s0) :
    SigEq (s.setFs ffs) s0 := h

private theorem sigEq_nextOracle {s0 s : State} (h : SigEq s s0) :
    SigEq s.nextOracle s0 := h

private theorem sigEq_stepExclOracle {s0 s : State} (h : SigEq s s0) :
    SigEq s.stepExclOracle s0 := h

private theorem sigEq_appendTrace {s0 s : State} {evs : List Arm64.TraceEvent} (h : SigEq s s0) :
    SigEq (s.appendTrace evs) s0 := h

private theorem sigEq_ite {s0 : State} {c : Prop} [Decidable c] {a b : State}
    (ha : SigEq a s0) (hb : SigEq b s0) : SigEq (if c then a else b) s0 := by
  split <;> assumption

private theorem sigEq_optPState {s0 s : State} {ops : Option Arm64.PState} (h : SigEq s s0) :
    SigEq (match ops with | some ps => s.setPState ps | none => s) s0 := by
  cases ops <;> exact h

private theorem sigEq_optWb {s0 s : State} {wb : Option (Reg × BitVec 64)} (h : SigEq s s0) :
    SigEq (match wb with | some (b, v) => s.writeReg64 b v | none => s) s0 := by
  rcases wb with _ | ⟨b, v⟩
  · exact h
  · exact sigEq_writeReg64 h

private theorem sigEq_simdLoadRegs (sz : Arm64.SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {s s0 : State},
      SigEq s s0 → SigEq (Arm64.simdLoadRegs sz m k vt ea s) s0
  | 0, _, _, _, _, h => h
  | k + 1, _vt, _ea, _, _, h => sigEq_simdLoadRegs sz m k _ _ (sigEq_writeVReg128 h)

private theorem sigEq_applySimdResult {s s0 : State} {rd : BitVec 5}
    {r : Except String (BitVec 128)} (h : SigEq s s0) :
    SigEq (Arm64.applySimdResult s rd r) s0 := by
  cases r <;> exact h

private theorem sigEq_applySimdSatResult {s s0 : State} {rd : BitVec 5}
    {r : Except String (BitVec 128)} {sf : Option (BitVec 32)} (h : SigEq s s0) :
    SigEq (Arm64.applySimdSatResult s rd r sf) s0 := by
  cases r <;> cases sf <;> exact h

private theorem sigEq_of_fields {s1 s2 : State}
    (h1 : s1.sigMask = s2.sigMask) (h2 : s1.sigPending = s2.sigPending)
    (h3 : s1.sigActions = s2.sigActions) : SigEq s1 s2 := ⟨h1, h2, h3⟩

private theorem sigEq_dite {c : Prop} [Decidable c] {a : c → State} {b : ¬c → State} {s0 : State}
    (ha : ∀ h, SigEq (a h) s0) (hb : ∀ h, SigEq (b h) s0) :
    SigEq (if h : c then a h else b h) s0 := by
  by_cases h : c <;> simp [h, ha, hb]

private theorem sigEq_applyOpenVerdict {s s0 : State} {v : Arm64.OpenVerdict} (h : SigEq s s0) :
    SigEq (Arm64.applyOpenVerdict s v) s0 := by
  cases v with
  | opened _ _ ch => cases ch <;> exact h
  | errno _ => exact h
  | trap _ => exact h

private theorem sigEq_evalSvc {svc : State → State} {s : State} (h : SigEq (svc s) s) :
    SigEq (evalSvc svc s) s :=
  h

local macro "sig_zeta" : tactic =>
  `(tactic| dsimp (config := { zeta := true, beta := true, iota := true, eta := false, proj := false, failIfUnchanged := false }) only)

local macro "prove_sigEq" : tactic =>
  `(tactic| (sig_zeta; repeat (first
      | with_reducible exact SigEq.refl _
      | with_reducible exact sigEq_of_fields rfl rfl rfl
      | with_reducible assumption
      | with_reducible apply sigEq_advancePC
      | with_reducible apply sigEq_setPC
      | with_reducible apply sigEq_writeReg64
      | with_reducible apply sigEq_writeReg32
      | with_reducible apply sigEq_writeReg
      | with_reducible apply sigEq_writeVReg128
      | with_reducible apply sigEq_writeVReg64
      | with_reducible apply sigEq_writeVReg32
      | with_reducible apply sigEq_setPState
      | with_reducible apply sigEq_setFpsr
      | with_reducible apply sigEq_orFpsr
      | with_reducible apply sigEq_setDit
      | with_reducible apply sigEq_setMem
      | with_reducible apply sigEq_setStatus
      | with_reducible apply sigEq_setBrk
      | with_reducible apply sigEq_setPhysMemAvail
      | with_reducible apply sigEq_setFs
      | with_reducible apply sigEq_nextOracle
      | with_reducible apply sigEq_stepExclOracle
      | with_reducible apply sigEq_appendTrace
      | with_reducible apply sigEq_simdLoadRegs
      | with_reducible apply sigEq_applySimdResult
      | with_reducible apply sigEq_applySimdSatResult
      | with_reducible apply sigEq_applyOpenVerdict
      | with_reducible apply sigEq_ite
      | with_reducible apply sigEq_dite)))

section NonSignalPreservation

attribute [local irreducible]
  SigEq
  CpuState.writeReg64 CpuState.writeReg32 CpuState.writeReg CpuState.writeVReg128 CpuState.writeVReg64
  CpuState.writeVReg32 CpuState.setPC CpuState.advancePC CpuState.setPState CpuState.setFpsr CpuState.orFpsr
  CpuState.setDit CpuState.setMem CpuState.setStatus CpuState.setBrk CpuState.setPhysMemAvail CpuState.setFs
  CpuState.nextOracle CpuState.stepExclOracle CpuState.appendTrace
  CpuState.readReg64 CpuState.readReg32 CpuState.readReg CpuState.readVReg128 CpuState.readVReg64 CpuState.readVReg32
  Arm64.simdLoadRegs Arm64.applySimdResult Arm64.applySimdSatResult Arm64.applyOpenVerdict
  Arm64.evalAddSub Arm64.evalLogical Arm64.evalBitfield
  Arm64.evalAddrMode Arm64.checkAddrSPAligned Arm64.checkRegSPAligned
  Arm64.evalAtomicOp Arm64.evalCrc32 Arm64.evalPmull
  Arm64.evalSimdThreeSameExt Arm64.evalSimdThreeSameExtSatFlags
  Arm64.evalSimdThreeDiff
  Arm64.evalAesOp Arm64.evalCryptoSha2Reg Arm64.evalCryptoSha3Reg Arm64.evalCryptoSha512Reg2
  Arm64.evalCryptoSha512Reg3 Arm64.evalCryptoSha3FourReg Arm64.evalCryptoXar
  Mem.canRead Mem.canWrite Mem.readSized Mem.writeSized Mem.readSimdSized
  Mem.writeSimdSized Mem.readBytes Mem.writeBytes Mem.allPerm Mem.allAnon
  Mem.canMap Mem.countRw Mem.unmapNonFrozen Mem.mapZero Mem.setPermNonFrozen
  Mem.remapRw Arm64.readCString Arm64.openatPure Arm64.checkOpenFlags
  Arm64.sanitizeMmapAddr Arm64.encodeLinuxStat Arm64.pageAlignUp Arm64.untaggedAddr
  Arm64.FsState.allocFd Arm64.FsState.fdBytes Arm64.FsState.writePos Arm64.FsState.fileBytes
  Arm64.TraceEvent.ofBytes

private theorem execAddSubImm_sigEq (w : Width) (op : Arm64.AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) (s : State) :
    SigEq (Arm64.execAddSubImm w op rd rn imm12 shift12 s) s := by
  unfold Arm64.execAddSubImm; prove_sigEq; split <;> prove_sigEq

private theorem execAddSubShift_sigEq (w : Width) (op : Arm64.AddSubOp) (rd rn rm : Reg)
    (sh : Arm64.ShiftType) (amt : Nat) (s : State) :
    SigEq (Arm64.execAddSubShift w op rd rn rm sh amt s) s := by
  unfold Arm64.execAddSubShift; prove_sigEq; split <;> prove_sigEq

private theorem execAddSubExt_sigEq (w : Width) (op : Arm64.AddSubOp) (rd rn rm : Reg)
    (ext : Arm64.ExtendType) (amt : Nat) (s : State) :
    SigEq (Arm64.execAddSubExt w op rd rn rm ext amt s) s := by
  unfold Arm64.execAddSubExt; prove_sigEq; split <;> prove_sigEq

private theorem execAddSubCarry_sigEq (w : Width) (op : Arm64.AddSubOp) (rd rn rm : Reg) (s : State) :
    SigEq (Arm64.execAddSubCarry w op rd rn rm s) s := by
  unfold Arm64.execAddSubCarry; prove_sigEq; split <;> prove_sigEq

private theorem execLogicalImm_sigEq (w : Width) (op : Arm64.LogicalOp) (rd rn : Reg)
    (mask : BitVec 64) (s : State) :
    SigEq (Arm64.execLogicalImm w op rd rn mask s) s := by
  unfold Arm64.execLogicalImm; prove_sigEq; split <;> prove_sigEq

private theorem execLogicalShift_sigEq (w : Width) (op : Arm64.LogicalOp) (rd rn rm : Reg)
    (sh : Arm64.ShiftType) (amt : Nat) (s : State) :
    SigEq (Arm64.execLogicalShift w op rd rn rm sh amt s) s := by
  unfold Arm64.execLogicalShift; prove_sigEq; split <;> prove_sigEq

private theorem execMoveWide_sigEq (w : Width) (op : Arm64.MoveWideOp) (rd : Reg)
    (imm16 : BitVec 16) (hw : Nat) (s : State) :
    SigEq (Arm64.execMoveWide w op rd imm16 hw s) s := by
  unfold Arm64.execMoveWide; prove_sigEq

private theorem execBitfield_sigEq (w : Width) (op : Arm64.BitfieldOp) (rd rn : Reg)
    (immr imms : Nat) (s : State) :
    SigEq (Arm64.execBitfield w op rd rn immr imms s) s := by
  unfold Arm64.execBitfield; prove_sigEq

private theorem execCondSelect_sigEq (w : Width) (op : Arm64.CondSelectOp) (rd rn rm : Reg)
    (cond : Arm64.CondCode) (s : State) :
    SigEq (Arm64.execCondSelect w op rd rn rm cond s) s := by
  unfold Arm64.execCondSelect; prove_sigEq

private theorem execCondCompare_sigEq (w : Width) (isSub isImm : Bool) (rn : Reg)
    (immVal : BitVec 64) (rm : Reg) (nzcv : BitVec 4) (cond : Arm64.CondCode) (s : State) :
    SigEq (Arm64.execCondCompare w isSub isImm rn immVal rm nzcv cond s) s := by
  unfold Arm64.execCondCompare; prove_sigEq
  · split <;> prove_sigEq
  · prove_sigEq

private theorem execDataProc1_sigEq (w : Width) (op : Arm64.DataProc1Op) (rd rn : Reg) (s : State) :
    SigEq (Arm64.execDataProc1 w op rd rn s) s := by
  unfold Arm64.execDataProc1; prove_sigEq

private theorem execDataProc2_sigEq (w : Width) (op : Arm64.DataProc2Op) (rd rn rm : Reg)
    (s : State) :
    SigEq (Arm64.execDataProc2 w op rd rn rm s) s := by
  unfold Arm64.execDataProc2; prove_sigEq

private theorem execDataProc3_sigEq (w : Width) (op : Arm64.DataProc3Op) (rd rn rm ra : Reg)
    (s : State) :
    SigEq (Arm64.execDataProc3 w op rd rn rm ra s) s := by
  unfold Arm64.execDataProc3; prove_sigEq

private theorem execLdr_sigEq (w : Width) (sz : MemWidth) (signed : Bool) (rt : Reg)
    (addr : Arm64.AddrMode) (s : State) :
    SigEq (Arm64.execLdr w sz signed rt addr s) s := by
  unfold Arm64.execLdr; prove_sigEq; cases (Arm64.evalAddrMode s addr).2 <;> prove_sigEq

private theorem execLdrLit_sigEq (w : Width) (sz : MemWidth) (signed : Bool) (rt : Reg)
    (offset : BitVec 64) (s : State) :
    SigEq (Arm64.execLdrLit w sz signed rt offset s) s := by
  unfold Arm64.execLdrLit; prove_sigEq

private theorem execStr_sigEq (sz : MemWidth) (rt : Reg) (addr : Arm64.AddrMode) (s : State) :
    SigEq (Arm64.execStr sz rt addr s) s := by
  unfold Arm64.execStr; prove_sigEq; cases (Arm64.evalAddrMode s addr).2 <;> prove_sigEq

private theorem execLdp_sigEq (w : Width) (signed : Bool) (rt1 rt2 : Reg)
    (addr : Arm64.AddrMode) (s : State) :
    SigEq (Arm64.execLdp w signed rt1 rt2 addr s) s := by
  unfold Arm64.execLdp; prove_sigEq; cases (Arm64.evalAddrMode s addr).2 <;> prove_sigEq

private theorem execStp_sigEq (w : Width) (rt1 rt2 : Reg) (addr : Arm64.AddrMode) (s : State) :
    SigEq (Arm64.execStp w rt1 rt2 addr s) s := by
  unfold Arm64.execStp; prove_sigEq; cases (Arm64.evalAddrMode s addr).2 <;> prove_sigEq

private theorem execInstWithSvc_nonSvc_sigEq (svc : State → State) (inst : Instr) (s : State)
    (hne : inst ≠ .system false 0#16) :
    SigEq (execInstWithSvc svc inst s) s := by
  cases inst with
  | addSubImm w op rd rn imm12 shift12 => exact execAddSubImm_sigEq w op rd rn imm12 shift12 s
  | addSubShift w op rd rn rm sh amt => exact execAddSubShift_sigEq w op rd rn rm sh amt s
  | addSubExt w op rd rn rm ext amt => exact execAddSubExt_sigEq w op rd rn rm ext amt s
  | addSubCarry w op rd rn rm => exact execAddSubCarry_sigEq w op rd rn rm s
  | logicalImm w op rd rn mask => exact execLogicalImm_sigEq w op rd rn mask s
  | logicalShift w op rd rn rm sh amt => exact execLogicalShift_sigEq w op rd rn rm sh amt s
  | moveWide w op rd imm16 hw => exact execMoveWide_sigEq w op rd imm16 hw s
  | bitfield w op rd rn immr imms => exact execBitfield_sigEq w op rd rn immr imms s
  | condSelect w op rd rn rm cond => exact execCondSelect_sigEq w op rd rn rm cond s
  | condCompareReg w isSub rn rm nzcv cond =>
    exact execCondCompare_sigEq w isSub false rn 0#64 rm nzcv cond s
  | condCompareImm w isSub rn imm5 nzcv cond =>
    exact execCondCompare_sigEq w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond s
  | dataProc1 w op rd rn => exact execDataProc1_sigEq w op rd rn s
  | dataProc2 w op rd rn rm => exact execDataProc2_sigEq w op rd rn rm s
  | dataProc3 w op rd rn rm ra => exact execDataProc3_sigEq w op rd rn rm ra s
  | ldr w sz signed rt addr => exact execLdr_sigEq w sz signed rt addr s
  | ldrLit w signed rt offset =>
    exact execLdrLit_sigEq w (if signed then .W32 else (w : MemWidth)) signed rt offset s
  | str sz rt addr => exact execStr_sigEq sz rt addr s
  | ldp w signed rt1 rt2 addr => exact execLdp_sigEq w signed rt1 rt2 addr s
  | stp w rt1 rt2 addr => exact execStp_sigEq w rt1 rt2 addr s
  | ldnp sz rn rt rt2 offset =>
    dsimp only [execInstWithSvc]
    exact execLdp_sigEq _ false rt rt2 (.Offset rn offset) s
  | stnp sz rn rt rt2 offset =>
    dsimp only [execInstWithSvc]
    exact execStp_sigEq _ rt rt2 (.Offset rn offset) s
  | ldrSimd _ _ addr =>
    dsimp only [execInstWithSvc]; prove_sigEq; cases (Arm64.evalAddrMode s addr).2 <;> prove_sigEq
  | strSimd _ _ addr =>
    dsimp only [execInstWithSvc]; prove_sigEq; cases (Arm64.evalAddrMode s addr).2 <;> prove_sigEq
  | ldpSimd _ _ _ addr =>
    dsimp only [execInstWithSvc]; prove_sigEq; cases (Arm64.evalAddrMode s addr).2 <;> prove_sigEq
  | stpSimd _ _ _ addr =>
    dsimp only [execInstWithSvc]; prove_sigEq; cases (Arm64.evalAddrMode s addr).2 <;> prove_sigEq
  | simdThreeSame _ u _ _ _ _ _ =>
    dsimp only [execInstWithSvc]; prove_sigEq
    · cases u <;> (split <;> prove_sigEq)
    · prove_sigEq
  | system isHalt imm =>
    dsimp only [execInstWithSvc]
    cases isHalt with
    | true => simp only [↓reduceIte]; prove_sigEq
    | false =>
      have hne0 : imm ≠ 0#16 := fun h => hne (by subst h; rfl)
      have hbeq : (imm == 0#16) = false := beq_eq_false_iff_ne.mpr hne0
      simp only [Bool.false_eq_true, ↓reduceIte, hbeq]
      prove_sigEq
  | _ =>
    dsimp only [execInstWithSvc]
    prove_sigEq

private theorem execFcntl_sigEq (s : State) : SigEq (execFcntl s) s := by
  unfold execFcntl; sig_zeta
  apply sigEq_ite; · prove_sigEq
  cases s.fs.fds ((s.readReg32 Reg.x0).zeroExtend 64) <;> prove_sigEq

private theorem execOpenat_sigEq (s : State) : SigEq (execOpenat s) s := by
  unfold execOpenat; sig_zeta
  cases Arm64.checkOpenFlags (s.readReg32 Reg.x2)
  · sig_zeta
    cases Arm64.readCString s.mem (s.readReg64 Reg.x1)
    · prove_sigEq
    · sig_zeta; cases s.fs.allocFd <;> prove_sigEq
    · prove_sigEq
  · prove_sigEq

private theorem execClose_sigEq (s : State) : SigEq (execClose s) s := by
  unfold execClose; sig_zeta
  apply sigEq_ite; · prove_sigEq
  cases s.fs.fds ((s.readReg32 Reg.x0).zeroExtend 64) <;> prove_sigEq

private theorem execRead_sigEq (s : State) : SigEq (execRead s) s := by
  unfold execRead Arm64.execReadCommon; sig_zeta
  apply sigEq_ite; · prove_sigEq
  cases s.fs.fds ((s.readReg32 Reg.x0).zeroExtend 64) <;> prove_sigEq

private theorem execWrite_sigEq (s : State) : SigEq (execWrite s) s := by
  unfold execWrite; sig_zeta
  apply sigEq_ite; · prove_sigEq
  apply sigEq_ite; · prove_sigEq
  cases s.fs.fds ((s.readReg32 Reg.x0).zeroExtend 64) <;> prove_sigEq

private theorem execFstat_sigEq (s : State) : SigEq (execFstat s) s := by
  unfold execFstat; sig_zeta
  apply sigEq_ite; · prove_sigEq
  cases s.fs.fds ((s.readReg32 Reg.x0).zeroExtend 64) <;> prove_sigEq

private theorem execExit_sigEq (s : State) : SigEq (execExit s) s := by
  unfold execExit; prove_sigEq

private theorem execSetTidAddress_sigEq (s : State) : SigEq (execSetTidAddress s) s := by
  unfold execSetTidAddress; prove_sigEq

private theorem execFutex_sigEq (s : State) : SigEq (execFutex s) s := by
  unfold execFutex; prove_sigEq

private theorem execGetpid_sigEq (s : State) : SigEq (execGetpid s) s := by
  unfold execGetpid; prove_sigEq

private theorem execBrk_sigEq (s : State) : SigEq (execBrk s) s := by
  unfold execBrk
  dsimp (config := { zeta := true, beta := false, iota := false, eta := false, proj := false }) only
  repeat (first
    | with_reducible exact SigEq.refl _
    | with_reducible apply sigEq_advancePC
    | with_reducible apply sigEq_writeReg64
    | with_reducible apply sigEq_setPhysMemAvail
    | with_reducible apply sigEq_setMem
    | with_reducible apply sigEq_setBrk
    | with_reducible apply sigEq_setStatus
    | with_reducible apply sigEq_ite)

private theorem execMunmap_sigEq (s : State) : SigEq (execMunmap s) s := by
  unfold execMunmap; prove_sigEq

private theorem execMremap_sigEq (s : State) : SigEq (execMremap s) s := by
  unfold execMremap; prove_sigEq; all_goals (cases Arm64.sanitizeMmapAddr _ _ _ <;> prove_sigEq)

private theorem execMmap_sigEq (s : State) : SigEq (execMmap s) s := by
  unfold execMmap; prove_sigEq; all_goals (cases Arm64.sanitizeMmapAddr _ _ _ <;> prove_sigEq)

private theorem execMprotect_sigEq (s : State) : SigEq (execMprotect s) s := by
  unfold execMprotect; prove_sigEq

end NonSignalPreservation

private theorem fastExecSyscallPlaced_sigEq {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (heval : PlacedExecCore.fastExecSyscallPlaced fs = some fs') :
    SigEq (Arm64.Syscall.standard s) s := by
  unfold PlacedExecCore.fastExecSyscallPlaced at heval
  rw [FastState.readReg64_eq hag Reg.x8] at heval
  dsimp only at heval
  by_cases h25 : (s.readReg64 Reg.x8 == 25#64) = true
  · rw [syscall_standard_fcntl h25]; exact execFcntl_sigEq s
  · simp only [h25, Bool.false_eq_true, ↓reduceIte] at heval
    by_cases h56 : (s.readReg64 Reg.x8 == 56#64) = true
    · rw [syscall_standard_openat h56]; exact execOpenat_sigEq s
    · simp only [h56, Bool.false_eq_true, ↓reduceIte] at heval
      by_cases h57 : (s.readReg64 Reg.x8 == 57#64) = true
      · rw [syscall_standard_close h57]; exact execClose_sigEq s
      · simp only [h57, Bool.false_eq_true, ↓reduceIte] at heval
        by_cases h63 : (s.readReg64 Reg.x8 == 63#64) = true
        · rw [syscall_standard_read h63]; exact execRead_sigEq s
        · simp only [h63, Bool.false_eq_true, ↓reduceIte] at heval
          by_cases h64 : (s.readReg64 Reg.x8 == 64#64) = true
          · rw [syscall_standard_write h64]; exact execWrite_sigEq s
          · simp only [h64, Bool.false_eq_true, ↓reduceIte] at heval
            by_cases h80 : (s.readReg64 Reg.x8 == 80#64) = true
            · rw [syscall_standard_fstat h80]; exact execFstat_sigEq s
            · simp only [h80, Bool.false_eq_true, ↓reduceIte] at heval
              by_cases h93 : (s.readReg64 Reg.x8 == 93#64) = true
              · rw [syscall_standard_exit h93]; exact execExit_sigEq s
              · by_cases h94 : (s.readReg64 Reg.x8 == 94#64) = true
                · rw [syscall_standard_exitGroup h94]; exact execExit_sigEq s
                · have h934f : ((s.readReg64 Reg.x8 == 93#64) ||
                      (s.readReg64 Reg.x8 == 94#64)) = false := by
                    simp [Bool.eq_false_iff.mpr h93, Bool.eq_false_iff.mpr h94]
                  simp only [h934f, Bool.false_eq_true, ↓reduceIte] at heval
                  by_cases h96 : (s.readReg64 Reg.x8 == 96#64) = true
                  · rw [syscall_standard_setTidAddress h96]; exact execSetTidAddress_sigEq s
                  · simp only [h96, Bool.false_eq_true, ↓reduceIte] at heval
                    by_cases h98 : (s.readReg64 Reg.x8 == 98#64) = true
                    · rw [syscall_standard_futex h98]; exact execFutex_sigEq s
                    · simp only [h98, Bool.false_eq_true, ↓reduceIte] at heval
                      by_cases h172 : (s.readReg64 Reg.x8 == 172#64) = true
                      · rw [syscall_standard_getpid h172]; exact execGetpid_sigEq s
                      · by_cases h178 : (s.readReg64 Reg.x8 == 178#64) = true
                        · rw [syscall_standard_gettid h178]; exact execGetpid_sigEq s
                        · have h1728f : ((s.readReg64 Reg.x8 == 172#64) ||
                              (s.readReg64 Reg.x8 == 178#64)) = false := by
                            simp [Bool.eq_false_iff.mpr h172, Bool.eq_false_iff.mpr h178]
                          simp only [h1728f, Bool.false_eq_true, ↓reduceIte] at heval
                          by_cases h214 : (s.readReg64 Reg.x8 == 214#64) = true
                          · rw [syscall_standard_brk h214]; exact execBrk_sigEq s
                          · simp only [h214, Bool.false_eq_true, ↓reduceIte] at heval
                            by_cases h215 : (s.readReg64 Reg.x8 == 215#64) = true
                            · rw [syscall_standard_munmap h215]; exact execMunmap_sigEq s
                            · simp only [h215, Bool.false_eq_true, ↓reduceIte] at heval
                              by_cases h216 : (s.readReg64 Reg.x8 == 216#64) = true
                              · rw [syscall_standard_mremap h216]; exact execMremap_sigEq s
                              · simp only [h216, Bool.false_eq_true, ↓reduceIte] at heval
                                by_cases h222 : (s.readReg64 Reg.x8 == 222#64) = true
                                · rw [syscall_standard_mmap h222]; exact execMmap_sigEq s
                                · simp only [h222, Bool.false_eq_true, ↓reduceIte] at heval
                                  by_cases h226 : (s.readReg64 Reg.x8 == 226#64) = true
                                  · rw [syscall_standard_mprotect h226]; exact execMprotect_sigEq s
                                  · simp only [h226, Bool.false_eq_true, ↓reduceIte] at heval
                                    nomatch heval

/-- Every instruction accepted by `fastEvalInstAbort` preserves `sigMask`, `sigPending`, and
`sigActions` on `Arm64.State`. -/
theorem fastEvalInstAbort_sig_unchanged
    {prog : Program} (hsvc : prog.svc = Arm64.Syscall.standard)
    {inst : Instr} {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (heval : fastEvalInstAbort inst fs = some fs') :
    SigEq (prog.evalInst inst s) s := by
  by_cases hsys : inst = .system false 0#16
  · subst hsys
    have hev_eq : prog.evalInst (.system false 0#16) s = evalSvc Arm64.Syscall.standard s := by
      simp only [CpuProgram.evalInst, hsvc, execInstWithSvc, Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true]
    rw [hev_eq]
    exact sigEq_evalSvc (fastExecSyscallPlaced_sigEq hag heval)
  · exact execInstWithSvc_nonSvc_sigEq (evalSvc prog.svc) inst s hsys

/-! ## 5. Signal-Tracking `AbortSigState` & `rt_sigprocmask` / `tkill` / `tgkill` -/

/-- `FastState` paired with the per-thread `sigMask` and `sigPending` words needed to step musl's
native `abort()` -> `raise(SIGABRT)` (`__block_app_sigs` / `tkill` / `__restore_sigs`) chain to
`.Signaled 6#7` under `Program.pureMem`. -/
structure AbortSigState where
  fs         : FastState
  sigMask    : BitVec 64 := 0#64
  sigPending : BitVec 64 := 0#64

/-- Extensional agreement of `AbortSigState` with `Arm64.State` under default signal dispositions
(`sigActions = fun _ => {}`). -/
@[expose] def AbortSigState.Agrees (st : AbortSigState) (s : State) : Prop :=
  st.fs.Agrees s ∧
  st.sigMask = s.sigMask ∧
  st.sigPending = s.sigPending ∧
  s.sigActions = fun _ => {}

/-- `SYS_RT_SIGPROCMASK` (`135`) on `AbortSigState` under default signal dispositions (`SIG_DFL`). -/
@[expose] def fastExecRtSigprocmask (st : AbortSigState) : Option AbortSigState :=
  let fs := st.fs
  let how        := fs.readReg32 Reg.x0
  let set        := fs.readReg64 Reg.x1
  let oldset     := fs.readReg64 Reg.x2
  let sigsetsize := fs.readReg64 Reg.x3
  if sigsetsize != 8#64 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else if set != 0#64 && !decide (set.toNat + 8 ≤ 2 ^ 64) then
    some { st with fs := (fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }
  else if set != 0#64 && !fs.mem.allPerm (·.r) set 8 then
    some { st with fs := (fs.writeReg64 Reg.x0 EFAULT_RET).advancePC }
  else if set != 0#64 && !fs.mem.canRead set 8 then
    none
  else if set != 0#64 && how != 0#32 && how != 1#32 && how != 2#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else
    let oldMask := st.sigMask
    let newMask :=
      if set == 0#64 then oldMask
      else
        let m := fs.mem.read64 set
        (if how == 0#32 then oldMask ||| m
         else if how == 1#32 then oldMask &&& ~~~m
         else m) &&& ~~~SIG_UNBLOCKABLE_MASK
    withForcedBV newMask fun mask' =>
      let fs2 :=
        if oldset == 0#64 then
          (fs.writeReg64 Reg.x0 0#64).advancePC
        else if !decide (oldset.toNat + 8 ≤ 2 ^ 64) || !fs.mem.canWrite oldset 8 then
          (fs.writeReg64 Reg.x0 EFAULT_RET).advancePC
        else
          ((fs.setMem (fs.mem.writeBytes oldset (leBytes64 oldMask))).writeReg64 Reg.x0 0#64).advancePC
      let deliverable := st.sigPending &&& ~~~mask'
      if deliverable == 0#64 then
        some { fs := fs2, sigMask := mask', sigPending := st.sigPending }
      else if deliverable == SIGABRT_MASK then
        withForcedBV (st.sigPending &&& ~~~SIGABRT_MASK) fun pend' =>
          some { fs := fs2.setStatus (.Signaled 6#7), sigMask := mask', sigPending := pend' }
      else
        none

/-- `SYS_TKILL` (`130`) on `AbortSigState` under default signal dispositions (`SIG_DFL`). -/
@[expose] def fastExecTkill (st : AbortSigState) : Option AbortSigState :=
  let fs := st.fs
  let tid := fs.readReg32 Reg.x0
  let sig := fs.readReg32 Reg.x1
  if tid.sle 0#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else if tid != 1#32 then
    if tid.toNat > PID_MAX_LIMIT then
      some { st with fs := (fs.writeReg64 Reg.x0 (-ESRCH)).advancePC }
    else
      none
  else if sig.slt 0#32 || sig.toNat > 64 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else if sig == 0#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 0#64).advancePC }
  else if sig == LINUX_SIGABRT then
    if (st.sigMask &&& SIGABRT_MASK) != 0#64 then
      withForcedBV (st.sigPending ||| SIGABRT_MASK) fun pend' =>
        some {
          fs := (fs.writeReg64 Reg.x0 0#64).advancePC
          sigMask := st.sigMask
          sigPending := pend'
        }
    else
      some { st with fs := fs.setStatus (.Signaled 6#7) }
  else
    none

/-- `SYS_TGKILL` (`131`) on `AbortSigState` under default signal dispositions (`SIG_DFL`). -/
@[expose] def fastExecTgkill (st : AbortSigState) : Option AbortSigState :=
  let fs := st.fs
  let tgid := fs.readReg32 Reg.x0
  let tid  := fs.readReg32 Reg.x1
  let sig  := fs.readReg32 Reg.x2
  if tid.sle 0#32 || tgid.sle 0#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else if tid != 1#32 then
    if tid.toNat > PID_MAX_LIMIT then
      some { st with fs := (fs.writeReg64 Reg.x0 (-ESRCH)).advancePC }
    else
      none
  else if tgid != 1#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-ESRCH)).advancePC }
  else if sig.slt 0#32 || sig.toNat > 64 then
    some { st with fs := (fs.writeReg64 Reg.x0 (-EINVAL)).advancePC }
  else if sig == 0#32 then
    some { st with fs := (fs.writeReg64 Reg.x0 0#64).advancePC }
  else if sig == LINUX_SIGABRT then
    if (st.sigMask &&& SIGABRT_MASK) != 0#64 then
      withForcedBV (st.sigPending ||| SIGABRT_MASK) fun pend' =>
        some {
          fs := (fs.writeReg64 Reg.x0 0#64).advancePC
          sigMask := st.sigMask
          sigPending := pend'
        }
    else
      some { st with fs := fs.setStatus (.Signaled 6#7) }
  else
    none

/-- Signal-tracking instruction evaluator on `AbortSigState` extending `fastEvalInstAbort` with
`tkill` (`130`), `tgkill` (`131`), and `rt_sigprocmask` (`135`). -/
@[expose] def fastEvalInstAbortSig (inst : Instr) (st : AbortSigState) : Option AbortSigState :=
  match inst with
  | .system false 0#16 =>
    let nr := st.fs.readReg64 Reg.x8
    if nr == SYS_TKILL then fastExecTkill st
    else if nr == SYS_TGKILL then fastExecTgkill st
    else if nr == SYS_RT_SIGPROCMASK then fastExecRtSigprocmask st
    else
      match fastEvalInstAbort (.system false 0#16) st.fs with
      | some fs' => some { st with fs := fs' }
      | none => none
  | _ =>
    match fastEvalInstAbort inst st.fs with
    | some fs' => some { st with fs := fs' }
    | none => none

/-- Cache-line-batched counterpart of `fastEvalInstAbortSig`. -/
@[expose] def fastEvalInstAbortSigB (inst : Instr) (st : AbortSigState) : Option AbortSigState :=
  match inst with
  | .system false 0#16 =>
    let nr := st.fs.readReg64 Reg.x8
    if nr == SYS_TKILL then fastExecTkill st
    else if nr == SYS_TGKILL then fastExecTgkill st
    else if nr == SYS_RT_SIGPROCMASK then fastExecRtSigprocmask st
    else
      match fastEvalInstAbortB (.system false 0#16) st.fs with
      | some fs' => some { st with fs := fs' }
      | none => none
  | _ =>
    match fastEvalInstAbortB inst st.fs with
    | some fs' => some { st with fs := fs' }
    | none => none

theorem fastEvalInstAbortSig_eq_batched :
    fastEvalInstAbortSig = fastEvalInstAbortSigB := by
  funext inst st
  unfold fastEvalInstAbortSig fastEvalInstAbortSigB
  rw [fastEvalInstAbort_eq_batched]

private theorem syscall_standard_tkill {s : State} (hx8 : (s.readReg64 Reg.x8 == SYS_TKILL) = true) :
    Arm64.Syscall.standard s = execTkill s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq hx8]; rfl

private theorem syscall_standard_tgkill {s : State} (hx8 : (s.readReg64 Reg.x8 == SYS_TGKILL) = true) :
    Arm64.Syscall.standard s = execTgkill s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq hx8]; rfl

private theorem syscall_standard_rtSigprocmask {s : State}
    (hx8 : (s.readReg64 Reg.x8 == SYS_RT_SIGPROCMASK) = true) :
    Arm64.Syscall.standard s = execRtSigprocmask s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq hx8]; rfl

private theorem fs_writeReg64_tpidr (fs : FastState) (r : Reg) (v : BitVec 64) :
    (fs.writeReg64 r v).tpidrEl0 = fs.tpidrEl0 := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  cases r <;> (simp only [FastState.writeReg64]; try (split <;> rfl); try rfl)

private theorem fs_advancePC_tpidr (fs : FastState) : fs.advancePC.tpidrEl0 = fs.tpidrEl0 := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp only [FastState.advancePC, FastState.setPC]; split <;> rfl

private theorem fs_setMem_tpidr (fs : FastState) (fm : FastMem) :
    (fs.setMem fm).tpidrEl0 = fs.tpidrEl0 := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases fm with ⟨_, _, _⟩; rfl

private theorem fs_setStatus_tpidr (fs : FastState) (st : ExecStatus) :
    (fs.setStatus st).tpidrEl0 = fs.tpidrEl0 := by
  simp [FastState.setStatus, RadixMemAux.withForcedExecStatus_eq, FastState.withFields_eq]

private theorem evalSvc_abortSig_of_agrees {svc : State → State} {st st' : AbortSigState} {s : State}
    (hag : st.fs.Agrees s)
    (hag' : st'.Agrees (svc s))
    (hkf : s.mem.KeepsFrozen (svc s).mem)
    (htpidr : st'.fs.tpidrEl0 = st.fs.tpidrEl0) :
    st'.Agrees (evalSvc svc s) ∧ s.mem.KeepsFrozen (evalSvc svc s).mem := by
  rcases hag' with ⟨hfs', hmask', hpend', hacts'⟩
  have hmem_ag : st'.fs.mem.Agrees (evalSvc svc s).mem := by
    intro a
    dsimp only [evalSvc]
    by_cases hf : (s.mem.perm a).frozen = true
    · simp only [hf, ↓reduceIte]
      exact (hfs'.mem a).trans (cells_eq_of_keepsFrozen hkf hf)
    · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
      exact hfs'.mem a
  have hkf_eval : s.mem.KeepsFrozen (evalSvc svc s).mem := by
    apply keepsFrozen_of_cells_eq
    intro a hf
    dsimp only [evalSvc]
    have hf' : (s.mem.perm a).frozen = true := hf
    simp only [hf', ↓reduceIte]
  exact ⟨⟨⟨hfs'.regs, hfs'.sp, hfs'.pc, hfs'.pstate, hmem_ag, htpidr.trans hag.tpidrEl0,
    hfs'.fpsr, hfs'.brkStart, hfs'.brk, hfs'.physMemAvail, hfs'.fs, hfs'.oracle,
    hfs'.oracleIdx, hfs'.exclFails, hfs'.trace, hfs'.status, hfs'.sigAltStack⟩,
    hmask', hpend', hacts'⟩, hkf_eval⟩

private theorem fastState_agrees_setSigMask {fs : FastState} {s : State} (h : fs.Agrees s)
    (m : BitVec 64) : fs.Agrees (s.setSigMask m) :=
  ⟨h.regs, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr, h.brkStart, h.brk,
    h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails, h.trace, h.status, h.sigAltStack⟩

private theorem fastState_agrees_setSigPending {fs : FastState} {s : State} (h : fs.Agrees s)
    (p : BitVec 64) : fs.Agrees (s.setSigPending p) :=
  ⟨h.regs, h.sp, h.pc, h.pstate, h.mem, h.tpidrEl0, h.fpsr, h.brkStart, h.brk,
    h.physMemAvail, h.fs, h.oracle, h.oracleIdx, h.exclFails, h.trace, h.status, h.sigAltStack⟩

private theorem fastExecTkill_sound {st st' : AbortSigState} {s : State}
    (hag : st.Agrees s) (heval : fastExecTkill st = some st') :
    st'.Agrees (execTkill s) ∧ s.mem.KeepsFrozen (execTkill s).mem ∧
      st'.fs.tpidrEl0 = st.fs.tpidrEl0 := by
  rcases hag with ⟨hfs, hmask, hpend, hacts⟩
  unfold fastExecTkill at heval
  unfold execTkill
  dsimp only at heval ⊢
  rw [FastState.readReg32_eq hfs Reg.x0, FastState.readReg32_eq hfs Reg.x1] at heval
  by_cases h1 : (s.readReg32 Reg.x0).sle 0#32 = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 (-EINVAL)),
      hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
      (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases h2 : (s.readReg32 Reg.x0 != 1#32) = true
    · simp only [h2, ↓reduceIte] at heval ⊢
      by_cases h3 : (s.readReg32 Reg.x0).toNat > PID_MAX_LIMIT
      · simp only [h3, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 (-ESRCH)),
          hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
          (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
      · simp only [h3, ↓reduceIte] at heval; nomatch heval
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases h4 : ((s.readReg32 Reg.x1).slt 0#32 || (s.readReg32 Reg.x1).toNat > 64) = true
      · simp only [h4, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 (-EINVAL)),
          hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
          (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
      · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases h5 : (s.readReg32 Reg.x1 == 0#32) = true
        · simp only [h5, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
          exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 0#64),
            hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
            (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
        · simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases h6 : (s.readReg32 Reg.x1 == LINUX_SIGABRT) = true
          · simp only [h6, ↓reduceIte] at heval ⊢
            by_cases h7 : ((s.sigMask &&& SIGABRT_MASK) != 0#64) = true
            · simp only [hmask, h7, ↓reduceIte, withForcedBV_eq, Option.some.injEq] at heval ⊢
              subst heval
              exact ⟨⟨FastState.advancePC_agrees
                (FastState.writeReg64_agrees (fastState_agrees_setSigPending hfs _) Reg.x0 0#64),
                rfl, congrArg (· ||| SIGABRT_MASK) hpend, hacts⟩,
                keepsFrozen_refl s.mem,
                (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
            · simp only [hmask, Bool.eq_false_iff.mpr h7, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at heval ⊢
              subst heval
              have hdisp : (s.getSigAction LINUX_SIGABRT).handler = SIG_DFL := by
                simp [CpuState.getSigAction, CpuState.sigActions] at hacts ⊢
                simp [hacts, SIG_DFL]
              simp only [hdisp, beq_self_eq_true, ↓reduceIte]
              exact ⟨⟨FastState.setStatus_agrees hfs (.Signaled 6#7), rfl, hpend, hacts⟩,
                keepsFrozen_refl s.mem, fs_setStatus_tpidr _ _⟩
          · simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte] at heval
            nomatch heval

private theorem fastExecTgkill_sound {st st' : AbortSigState} {s : State}
    (hag : st.Agrees s) (heval : fastExecTgkill st = some st') :
    st'.Agrees (execTgkill s) ∧ s.mem.KeepsFrozen (execTgkill s).mem ∧
      st'.fs.tpidrEl0 = st.fs.tpidrEl0 := by
  rcases hag with ⟨hfs, hmask, hpend, hacts⟩
  unfold fastExecTgkill at heval
  unfold execTgkill
  dsimp only at heval ⊢
  rw [FastState.readReg32_eq hfs Reg.x0, FastState.readReg32_eq hfs Reg.x1,
      FastState.readReg32_eq hfs Reg.x2] at heval
  by_cases h1 : ((s.readReg32 Reg.x1).sle 0#32 || (s.readReg32 Reg.x0).sle 0#32) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 (-EINVAL)),
      hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
      (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases h2 : (s.readReg32 Reg.x1 != 1#32) = true
    · simp only [h2, ↓reduceIte] at heval ⊢
      by_cases h3 : (s.readReg32 Reg.x1).toNat > PID_MAX_LIMIT
      · simp only [h3, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 (-ESRCH)),
          hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
          (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
      · simp only [h3, ↓reduceIte] at heval; nomatch heval
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases h2b : (s.readReg32 Reg.x0 != 1#32) = true
      · simp only [h2b, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 (-ESRCH)),
          hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
          (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
      · simp only [Bool.eq_false_iff.mpr h2b, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases h4 : ((s.readReg32 Reg.x2).slt 0#32 || (s.readReg32 Reg.x2).toNat > 64) = true
        · simp only [h4, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
          exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 (-EINVAL)),
            hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
            (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
        · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases h5 : (s.readReg32 Reg.x2 == 0#32) = true
          · simp only [h5, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
            exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 0#64),
              hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
              (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
          · simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            by_cases h6 : (s.readReg32 Reg.x2 == LINUX_SIGABRT) = true
            · simp only [h6, ↓reduceIte] at heval ⊢
              by_cases h7 : ((s.sigMask &&& SIGABRT_MASK) != 0#64) = true
              · simp only [hmask, h7, ↓reduceIte, withForcedBV_eq, Option.some.injEq] at heval ⊢
                subst heval
                exact ⟨⟨FastState.advancePC_agrees
                  (FastState.writeReg64_agrees (fastState_agrees_setSigPending hfs _) Reg.x0 0#64),
                  rfl, congrArg (· ||| SIGABRT_MASK) hpend, hacts⟩,
                  keepsFrozen_refl s.mem,
                  (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
              · simp only [hmask, Bool.eq_false_iff.mpr h7, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at heval ⊢
                subst heval
                have hdisp : (s.getSigAction LINUX_SIGABRT).handler = SIG_DFL := by
                  simp [CpuState.getSigAction, CpuState.sigActions] at hacts ⊢
                  simp [hacts, SIG_DFL]
                simp only [hdisp, beq_self_eq_true, ↓reduceIte]
                exact ⟨⟨FastState.setStatus_agrees hfs (.Signaled 6#7), rfl, hpend, hacts⟩,
                  keepsFrozen_refl s.mem, fs_setStatus_tpidr _ _⟩
            · simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte] at heval
              nomatch heval

private theorem fastExecRtSigprocmask_sound {st st' : AbortSigState} {s : State}
    (hag : st.Agrees s) (heval : fastExecRtSigprocmask st = some st') :
    st'.Agrees (execRtSigprocmask s) ∧ s.mem.KeepsFrozen (execRtSigprocmask s).mem ∧
      st'.fs.tpidrEl0 = st.fs.tpidrEl0 := by
  rcases hag with ⟨hfs, hmask, hpend, hacts⟩
  unfold fastExecRtSigprocmask at heval
  unfold execRtSigprocmask
  dsimp only at heval ⊢
  rw [FastState.readReg32_eq hfs Reg.x0, FastState.readReg64_eq hfs Reg.x1,
      FastState.readReg64_eq hfs Reg.x2, FastState.readReg64_eq hfs Reg.x3,
      FastMem.allPerm_eq hfs.mem, FastMem.canRead_eq hfs.mem] at heval
  set how := s.readReg32 Reg.x0
  set set := s.readReg64 Reg.x1
  set oldset := s.readReg64 Reg.x2
  set sigsetsize := s.readReg64 Reg.x3
  by_cases h1 : (sigsetsize != 8#64) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 (-EINVAL)),
      hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
      (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases h2 : (set != 0#64 && !decide (set.toNat + 8 ≤ 2 ^ 64)) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
      exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 EFAULT_RET),
        hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
        (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      by_cases h3 : (set != 0#64 && !s.mem.allPerm (·.r) set 8) = true
      · simp only [h3, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
        exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 EFAULT_RET),
          hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
          (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
      · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        by_cases h4 : (set != 0#64 && !s.mem.canRead set 8) = true
        · simp only [h4, ↓reduceIte] at heval; nomatch heval
        · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          by_cases h5 : (set != 0#64 && how != 0#32 && how != 1#32 && how != 2#32) = true
          · simp only [h5, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
            exact ⟨⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs Reg.x0 (-EINVAL)),
              hmask, hpend, hacts⟩, keepsFrozen_refl s.mem,
              (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
          · simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte] at heval ⊢
            rw [FastMem.read64_eq hfs.mem, hmask, withForcedBV_eq,
                FastMem.canWrite_eq hfs.mem] at heval
            set newMask : BitVec 64 :=
              if set == 0#64 then s.sigMask
              else
                let m := s.mem.read64 set
                (if how == 0#32 then s.sigMask ||| m
                 else if how == 1#32 then s.sigMask &&& ~~~m
                 else m) &&& ~~~SIG_UNBLOCKABLE_MASK
            set s1 : State :=
              if set == 0#64 then s
              else
                let m := s.mem.read64 set
                let nm :=
                  (if how == 0#32 then s.sigMask ||| m
                   else if how == 1#32 then s.sigMask &&& ~~~m
                   else m) &&& ~~~SIG_UNBLOCKABLE_MASK
                s.setSigMask nm
            have hs1_ag : st.fs.Agrees s1 := by
              dsimp only [s1]; split
              · exact hfs
              · exact fastState_agrees_setSigMask hfs _
            have hs1_mask : s1.sigMask = newMask := by
              dsimp only [s1, newMask]; split <;> rfl
            have hs1_pend : s1.sigPending = s.sigPending := by
              dsimp only [s1]; split <;> rfl
            have hs1_acts : s1.sigActions = fun _ => {} := by
              dsimp only [s1]; split <;> exact hacts
            have hs1_mem : s1.mem = s.mem := by
              dsimp only [s1]; split <;> rfl
            set fs2 : FastState :=
              if oldset == 0#64 then
                (st.fs.writeReg64 Reg.x0 0#64).advancePC
              else if !decide (oldset.toNat + 8 ≤ 2 ^ 64) || !s.mem.canWrite oldset 8 then
                (st.fs.writeReg64 Reg.x0 EFAULT_RET).advancePC
              else
                ((st.fs.setMem (st.fs.mem.writeBytes oldset (leBytes64 s.sigMask))).writeReg64
                  Reg.x0 0#64).advancePC
            set s2 : State :=
              if oldset == 0#64 then
                (s1.writeReg64 Reg.x0 0#64).advancePC
              else if !decide (oldset.toNat + 8 ≤ 2 ^ 64) || !s1.mem.canWrite oldset 8 then
                (s1.writeReg64 Reg.x0 EFAULT_RET).advancePC
              else
                ((s1.setMem (s1.mem.writeBytes oldset (leBytes64 s.sigMask))).writeReg64
                  Reg.x0 0#64).advancePC
            have hs2_props :
                fs2.Agrees s2 ∧ s2.sigMask = newMask ∧ s2.sigPending = s.sigPending ∧
                  (s2.sigActions = fun _ => {}) ∧ s.mem.KeepsFrozen s2.mem ∧
                  fs2.tpidrEl0 = st.fs.tpidrEl0 := by
              dsimp only [fs2, s2]
              rw [hs1_mem]
              by_cases ho0 : (oldset == 0#64) = true
              · simp only [ho0, ↓reduceIte]
                refine ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hs1_ag Reg.x0 0#64),
                  hs1_mask, hs1_pend, hs1_acts, ?_,
                  (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
                rw [state_advancePC_mem, state_writeReg64_mem, hs1_mem]
                exact keepsFrozen_refl s.mem
              · simp only [Bool.eq_false_iff.mpr ho0, Bool.false_eq_true, ↓reduceIte]
                by_cases hof : (!decide (oldset.toNat + 8 ≤ 2 ^ 64) || !s.mem.canWrite oldset 8) = true
                · simp only [hof, ↓reduceIte]
                  refine ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hs1_ag Reg.x0 EFAULT_RET),
                    hs1_mask, hs1_pend, hs1_acts, ?_,
                    (fs_advancePC_tpidr _).trans (fs_writeReg64_tpidr _ _ _)⟩
                  rw [state_advancePC_mem, state_writeReg64_mem, hs1_mem]
                  exact keepsFrozen_refl s.mem
                · simp only [Bool.eq_false_iff.mpr hof, Bool.false_eq_true, ↓reduceIte]
                  have hcw : s.mem.canWrite oldset 8 = true := by
                    cases hb : s.mem.canWrite oldset 8
                    · exfalso; exact hof (by simp [hb])
                    · rfl
                  have hwb_ag : (st.fs.mem.writeBytes oldset (leBytes64 s.sigMask)).Agrees
                      (s.mem.writeBytes oldset (leBytes64 s.sigMask)) :=
                    FastMem.writeBytes_agrees hfs.mem oldset (leBytes64 s.sigMask)
                  have hsm_ag : (st.fs.setMem (st.fs.mem.writeBytes oldset (leBytes64 s.sigMask))).Agrees
                      (s1.setMem (s.mem.writeBytes oldset (leBytes64 s.sigMask))) :=
                    FastState.setMem_agrees hs1_ag hwb_ag
                  refine ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hsm_ag Reg.x0 0#64),
                    hs1_mask, hs1_pend, hs1_acts, ?_,
                    (fs_advancePC_tpidr _).trans ((fs_writeReg64_tpidr _ _ _).trans (fs_setMem_tpidr _ _))⟩
                  rw [state_advancePC_mem, state_writeReg64_mem, state_setMem_mem]
                  have hlen : (leBytes64 s.sigMask).length = 8 := rfl
                  exact keepsFrozen_writeBytes (leBytes64 s.sigMask) (by rw [hlen]; exact hcw)
            rcases hs2_props with ⟨hs2_ag, hs2_mask, hs2_pend, hs2_acts, hs2_kf, hs2_tp⟩
            have hdeliv_eq : st.sigPending &&& ~~~newMask = s2.sigPending &&& ~~~s2.sigMask := by
              rw [hpend, hs2_pend, hs2_mask]
            rw [hdeliv_eq] at heval
            by_cases hd0 : (s2.sigPending &&& ~~~s2.sigMask == 0#64) = true
            · simp only [hd0, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
              exact ⟨⟨hs2_ag, hs2_mask.symm, hpend.trans hs2_pend.symm, hs2_acts⟩, hs2_kf, hs2_tp⟩
            · simp only [Bool.eq_false_iff.mpr hd0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
              by_cases hda : (s2.sigPending &&& ~~~s2.sigMask == SIGABRT_MASK) = true
              · simp only [hda, ↓reduceIte, withForcedBV_eq, Option.some.injEq] at heval ⊢
                subst heval
                have hdisp : ((s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)).getSigAction
                    LINUX_SIGABRT).handler = SIG_DFL := by
                  simp [CpuState.getSigAction, CpuState.setSigPending, CpuState.sigActions] at hs2_acts ⊢
                  simp [hs2_acts, SIG_DFL]
                simp only [hdisp, beq_self_eq_true, ↓reduceIte]
                refine ⟨⟨FastState.setStatus_agrees (fastState_agrees_setSigPending hs2_ag _)
                    (.Signaled 6#7),
                  hs2_mask.symm, congrArg (· &&& ~~~SIGABRT_MASK) (hpend.trans hs2_pend.symm),
                  hs2_acts⟩, hs2_kf, (fs_setStatus_tpidr _ _).trans hs2_tp⟩
              · simp only [Bool.eq_false_iff.mpr hda, Bool.false_eq_true, ↓reduceIte] at heval
                nomatch heval

/-- Single-step soundness of `fastEvalInstAbortSig` (`AbortSigState.Agrees` + `KeepsFrozen`). -/
theorem fastEvalInstAbortSig_sound
    {prog : Program} (hsvc : prog.svc = Arm64.Syscall.standard)
    {inst : Instr} {st st' : AbortSigState} {s : State}
    (hag : st.Agrees s) (heval : fastEvalInstAbortSig inst st = some st') :
    st'.Agrees (prog.evalInst inst s) ∧ s.mem.KeepsFrozen (prog.evalInst inst s).mem := by
  unfold fastEvalInstAbortSig at heval
  cases inst with
  | system isHalt imm =>
    cases isHalt with
    | true =>
      dsimp only at heval
      cases hf : fastEvalInstAbort (.system true imm) st.fs with
      | none => rw [hf] at heval; nomatch heval
      | some fs' =>
        rw [hf] at heval; injection heval with heq; subst heq
        obtain ⟨hag', hkf⟩ := fastEvalInstAbort_sound hsvc hag.1 hf
        obtain ⟨hm, hp, ha⟩ := fastEvalInstAbort_sig_unchanged hsvc hag.1 hf
        exact ⟨⟨hag', hag.2.1.trans hm.symm, hag.2.2.1.trans hp.symm, ha.trans hag.2.2.2⟩, hkf⟩
    | false =>
      by_cases h0 : imm = 0#16
      · subst h0
        dsimp only at heval
        have hev_eq : prog.evalInst (.system false 0#16) s = evalSvc Arm64.Syscall.standard s := by
          simp only [CpuProgram.evalInst, hsvc, execInstWithSvc, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true]
        rw [hev_eq]
        rw [FastState.readReg64_eq hag.1 Reg.x8] at heval
        by_cases htk : (s.readReg64 Reg.x8 == SYS_TKILL) = true
        · simp only [htk, ↓reduceIte] at heval
          obtain ⟨hag', hkf, htp⟩ := fastExecTkill_sound hag heval
          rw [← syscall_standard_tkill htk] at hag' hkf
          exact evalSvc_abortSig_of_agrees hag.1 hag' hkf htp
        · simp only [Bool.eq_false_iff.mpr htk, Bool.false_eq_true, ↓reduceIte] at heval
          by_cases htg : (s.readReg64 Reg.x8 == SYS_TGKILL) = true
          · simp only [htg, ↓reduceIte] at heval
            obtain ⟨hag', hkf, htp⟩ := fastExecTgkill_sound hag heval
            rw [← syscall_standard_tgkill htg] at hag' hkf
            exact evalSvc_abortSig_of_agrees hag.1 hag' hkf htp
          · simp only [Bool.eq_false_iff.mpr htg, Bool.false_eq_true, ↓reduceIte] at heval
            by_cases hsp : (s.readReg64 Reg.x8 == SYS_RT_SIGPROCMASK) = true
            · simp only [hsp, ↓reduceIte] at heval
              obtain ⟨hag', hkf, htp⟩ := fastExecRtSigprocmask_sound hag heval
              rw [← syscall_standard_rtSigprocmask hsp] at hag' hkf
              exact evalSvc_abortSig_of_agrees hag.1 hag' hkf htp
            · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at heval
              cases hf : fastEvalInstAbort (.system false 0#16) st.fs with
              | none => rw [hf] at heval; nomatch heval
              | some fs' =>
                rw [hf] at heval; injection heval with heq; subst heq
                rw [← hev_eq]
                obtain ⟨hag', hkf⟩ := fastEvalInstAbort_sound hsvc hag.1 hf
                obtain ⟨hm, hp, ha⟩ := fastEvalInstAbort_sig_unchanged hsvc hag.1 hf
                exact ⟨⟨hag', hag.2.1.trans hm.symm, hag.2.2.1.trans hp.symm, ha.trans hag.2.2.2⟩,
                  hkf⟩
      · have hneq : (imm == 0#16) = false := beq_eq_false_iff_ne.mpr h0
        dsimp only at heval
        split at heval
        · rename_i hEq; injection hEq with _ hEq; exact absurd hEq h0
        · cases hf : fastEvalInstAbort (.system false imm) st.fs with
          | none => rw [hf] at heval; nomatch heval
          | some fs' =>
            rw [hf] at heval; injection heval with heq; subst heq
            obtain ⟨hag', hkf⟩ := fastEvalInstAbort_sound hsvc hag.1 hf
            obtain ⟨hm, hp, ha⟩ := fastEvalInstAbort_sig_unchanged hsvc hag.1 hf
            exact ⟨⟨hag', hag.2.1.trans hm.symm, hag.2.2.1.trans hp.symm, ha.trans hag.2.2.2⟩, hkf⟩
  | _ =>
    dsimp only at heval
    cases hf : fastEvalInstAbort _ st.fs with
    | none => rw [hf] at heval; nomatch heval
    | some fs' =>
      rw [hf] at heval; injection heval with heq; subst heq
      obtain ⟨hag', hkf⟩ := fastEvalInstAbort_sound hsvc hag.1 hf
      obtain ⟨hm, hp, ha⟩ := fastEvalInstAbort_sig_unchanged hsvc hag.1 hf
      exact ⟨⟨hag', hag.2.1.trans hm.symm, hag.2.2.1.trans hp.symm, ha.trans hag.2.2.2⟩, hkf⟩

/-! ## 6. Cached `AbortSigState` Runners for Native-`SIGABRT` Final Chunks -/

/-- Single-step runner on `AbortSigState` populating instruction cache `ic`. -/
@[expose] def fastStepCachedPlacedAbortSig
    (evalS : Instr → AbortSigState → Option AbortSigState)
    (fp : FastProgPlaced) (ic : BinTree StepEntryPlaced) (st : AbortSigState) :
    Option (BinTree StepEntryPlaced × AbortSigState) :=
  match st.fs.status with
  | .Running =>
    let va := st.fs.pc.toNat
    if Nat.beq (Nat.mod va 4) 0 && Nat.blt (Nat.div va 4) progPlacedWordBound then
      let idx := Nat.div va 4
      match btGet progPlacedDepth ic idx with
      | some (.instr inst) =>
        match evalS inst st with
        | some st' => some (ic, st')
        | none => none
      | some .unmapped => none
      | none =>
        let e := lookupStepEntryPlaced fp idx
        withForcedBinTree (btSetStepPlaced ic idx e) fun ic' =>
          match e with
          | .instr inst =>
            match evalS inst st with
            | some st' => some (ic', st')
            | none => none
          | .unmapped => none
    else
      none
  | _ => none

/-- Execute up to `2 ^ k` steps on `AbortSigState` by recursive doubling, populating `ic`. -/
@[expose] def fastRunPow2CachedPlacedAbortSig
    (evalS : Instr → AbortSigState → Option AbortSigState) (fp : FastProgPlaced) :
    Nat → BinTree StepEntryPlaced → AbortSigState → Option (BinTree StepEntryPlaced × AbortSigState)
  | 0, ic, st =>
    match st.fs.status with
    | .Running => fastStepCachedPlacedAbortSig evalS fp ic st
    | _ => some (ic, st)
  | k + 1, ic, st =>
    match st.fs.status with
    | .Running =>
      match fastRunPow2CachedPlacedAbortSig evalS fp k ic st with
      | some (ic1, st1) => fastRunPow2CachedPlacedAbortSig evalS fp k ic1 st1
      | none => none
    | _ => some (ic, st)

/-- Single-step soundness + cache preservation for `fastStepCachedPlacedAbortSig`. -/
theorem fastStepCachedPlacedAbortSig_sound
    {fp : FastProgPlaced} {m0 : Memory} {ic ic' : BinTree StepEntryPlaced}
    {st st' : AbortSigState} {s : State}
    (hfp : FastProgSoundPlaced fp m0)
    (hic : ICachePlacedSound fp ic)
    (hag : st.Agrees s)
    (hkf : m0.KeepsFrozen s.mem)
    (hstep : fastStepCachedPlacedAbortSig fastEvalInstAbortSig fp ic st = some (ic', st')) :
    ICachePlacedSound fp ic' ∧
    ∃ s' : State,
      Step Program.pureMem s s' ∧
      st'.Agrees s' ∧
      m0.KeepsFrozen s'.mem := by
  unfold fastStepCachedPlacedAbortSig at hstep
  cases hst : st.fs.status <;> rw [hst] at hstep
  · dsimp only at hstep
    have hmod_eq : ∀ x, Nat.mod x 4 = x % 4 := fun _ => rfl
    have hdiv_eq : ∀ x, Nat.div x 4 = x / 4 := fun _ => rfl
    rw [hmod_eq, hdiv_eq] at hstep
    have h_run : s.status = .Running := hag.1.status.symm.trans hst
    split at hstep
    · rename_i hcond
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hcond
      rcases hcond with ⟨hmod4, hlt⟩
      have hmod4_s : s.pc.toNat % 4 = 0 := by rw [← hag.1.pc]; exact hmod4
      have hspec := hfp s.pc s.mem hkf hmod4_s
      rw [← hag.1.pc] at hspec
      cases hget : btGet progPlacedDepth ic (st.fs.pc.toNat / 4) with
      | some e =>
        rw [hget] at hstep
        have hlu := hic _ hlt e hget
        rw [hlu] at hspec
        cases e with
        | unmapped => nomatch hstep
        | instr inst =>
          dsimp only at hstep
          cases hev : fastEvalInstAbortSig inst st with
          | none => rw [hev] at hstep; nomatch hstep
          | some st1 =>
            rw [hev] at hstep
            injection hstep with hp; injection hp with h1 h2; subst h1 h2
            obtain ⟨hag', hkf1⟩ := fastEvalInstAbortSig_sound (prog := Program.pureMem) rfl hag hev
            rw [hag.1.pc] at hspec
            exact ⟨hic, Program.pureMem.evalInst inst s, Step.exec h_run hspec, hag',
              keepsFrozen_trans hkf hkf1⟩
      | none =>
        rw [hget] at hstep
        simp only [withForcedBinTree_eq] at hstep
        have hic_new : ICachePlacedSound fp (btSetStepPlaced ic (st.fs.pc.toNat / 4)
            (lookupStepEntryPlaced fp (st.fs.pc.toNat / 4))) := by
          intro j hj e' hgj
          have hbs : btSetStepPlaced ic (st.fs.pc.toNat / 4)
              (lookupStepEntryPlaced fp (st.fs.pc.toNat / 4)) =
              btSet progPlacedDepth ic (st.fs.pc.toNat / 4)
                (lookupStepEntryPlaced fp (st.fs.pc.toNat / 4)) := by
            cases lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) <;> rfl
          rw [hbs] at hgj
          by_cases hjeq : st.fs.pc.toNat / 4 = j
          · subst hjeq
            rw [btGet_btSet_same progPlacedDepth _ ic _ hj] at hgj
            injection hgj
          · rw [btGet_btSet_ne progPlacedDepth _ j ic _ hlt hj hjeq] at hgj
            exact hic j hj e' hgj
        cases he : lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) with
        | unmapped => rw [he] at hstep; nomatch hstep
        | instr inst =>
          rw [he] at hstep hspec hic_new
          dsimp only at hstep
          cases hev : fastEvalInstAbortSig inst st with
          | none => rw [hev] at hstep; nomatch hstep
          | some st1 =>
            rw [hev] at hstep
            injection hstep with hp; injection hp with h1 h2; subst h1 h2
            obtain ⟨hag', hkf1⟩ := fastEvalInstAbortSig_sound (prog := Program.pureMem) rfl hag hev
            rw [hag.1.pc] at hspec
            exact ⟨hic_new, Program.pureMem.evalInst inst s, Step.exec h_run hspec, hag',
              keepsFrozen_trans hkf hkf1⟩
    · nomatch hstep
  all_goals nomatch hstep

/-- Cache monotonicity for `fastStepCachedPlacedAbortSig`. -/
theorem fastStepCachedPlacedAbortSig_mono
    {evalS : Instr → AbortSigState → Option AbortSigState}
    {fp : FastProgPlaced} {ic ic' : BinTree StepEntryPlaced} {st st' : AbortSigState}
    (h : fastStepCachedPlacedAbortSig evalS fp ic st = some (ic', st')) :
    ∀ j < progPlacedWordBound,
      btGet progPlacedDepth ic' j = none →
      st.fs.pc.toNat / 4 ≠ j ∧ btGet progPlacedDepth ic j = none := by
  unfold fastStepCachedPlacedAbortSig at h
  cases hst : st.fs.status <;> rw [hst] at h
  · dsimp only at h
    split at h
    · rename_i hcond
      have hlt : st.fs.pc.toNat / 4 < progPlacedWordBound := by
        have := st.fs.pc.isLt; change st.fs.pc.toNat / 4 < 2 ^ 62; omega
      have hdiv : Nat.div st.fs.pc.toNat 4 = st.fs.pc.toNat / 4 := rfl
      rw [hdiv] at h
      cases hget : btGet progPlacedDepth ic (st.fs.pc.toNat / 4) with
      | some e =>
        rw [hget] at h
        have hic_eq : ic' = ic := by
          cases e with
          | instr inst =>
            dsimp only at h
            cases hev : evalS inst st <;> rw [hev] at h
            · nomatch h
            · injection h with hp; injection hp with h1 _; exact h1.symm
          | unmapped => nomatch h
        intro j _ hnone
        rw [hic_eq] at hnone
        refine ⟨fun heq => ?_, hnone⟩
        rw [heq] at hget; rw [hnone] at hget; nomatch hget
      | none =>
        rw [hget] at h
        simp only [withForcedBinTree_eq] at h
        have hic_eq : ic' = btSetStepPlaced ic (st.fs.pc.toNat / 4)
            (lookupStepEntryPlaced fp (st.fs.pc.toNat / 4)) := by
          cases he : lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) with
          | instr inst =>
            rw [he] at h
            dsimp only at h
            cases hev : evalS inst st <;> rw [hev] at h
            · nomatch h
            · injection h with hp; injection hp with h1 _; exact h1.symm
          | unmapped => rw [he] at h; nomatch h
        intro j hj hnone
        have hbs : btSetStepPlaced ic (st.fs.pc.toNat / 4)
            (lookupStepEntryPlaced fp (st.fs.pc.toNat / 4)) =
            btSet progPlacedDepth ic (st.fs.pc.toNat / 4)
              (lookupStepEntryPlaced fp (st.fs.pc.toNat / 4)) := by
          cases lookupStepEntryPlaced fp (st.fs.pc.toNat / 4) <;> rfl
        rw [hic_eq, hbs] at hnone
        by_cases heq : st.fs.pc.toNat / 4 = j
        · subst heq
          rw [btGet_btSet_same progPlacedDepth _ ic _ hj] at hnone
          nomatch hnone
        · rw [btGet_btSet_ne progPlacedDepth _ j ic _ hlt hj heq] at hnone
          exact ⟨heq, hnone⟩
    · nomatch h
  all_goals nomatch h

/-- Cache monotonicity for `fastRunPow2CachedPlacedAbortSig`. -/
theorem fastRunPow2CachedPlacedAbortSig_mono
    {evalS : Instr → AbortSigState → Option AbortSigState}
    {fp : FastProgPlaced} {k : Nat} {ic ic' : BinTree StepEntryPlaced} {st st' : AbortSigState}
    (h : fastRunPow2CachedPlacedAbortSig evalS fp k ic st = some (ic', st')) :
    ∀ j < progPlacedWordBound,
      btGet progPlacedDepth ic' j = none → btGet progPlacedDepth ic j = none := by
  induction k generalizing ic ic' st st' with
  | zero =>
    unfold fastRunPow2CachedPlacedAbortSig at h
    cases hst : st.fs.status <;> rw [hst] at h
    · intro j hj hnone
      exact (fastStepCachedPlacedAbortSig_mono h j hj hnone).2
    all_goals
      injection h with hp; injection hp with h1 _; subst h1
      intro _ _ hnone; exact hnone
  | succ n ih =>
    unfold fastRunPow2CachedPlacedAbortSig at h
    cases hst : st.fs.status <;> rw [hst] at h
    · dsimp only at h
      cases hmid : fastRunPow2CachedPlacedAbortSig evalS fp n ic st with
      | none => rw [hmid] at h; nomatch h
      | some p =>
        rcases p with ⟨ic1, st1⟩
        rw [hmid] at h
        intro j hj hnone
        exact ih hmid j hj (ih h j hj hnone)
    all_goals
      injection h with hp; injection hp with h1 _; subst h1
      intro _ _ hnone; exact hnone

/-- Final `.aborted` (empty-stdout `SIGABRT`) chunk checker using `fastEvalInstAbortSig`. -/
@[expose] def checkElfFinalChunkPlacedAbortedLse (fs : ElfFullSpecPlaced) (inp : Inputs)
    (k : Nat) (src : MkCkpt) : Bool :=
  let pb := prebuiltOfFullPlaced fs
  match initFastStateFromBasePlaced (headerElfOfFullPlaced fs) pb inp with
  | none => false
  | some fs0 =>
    match fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSig pb.prog k .empty
        { fs := src pb fs0, sigMask := 0#64, sigPending := 0#64 } with
    | none => false
    | some (_, stf) => checkFastAborted stf.fs

/-- Single-step soundness of `fastStepPlacedCore fastEvalInstAbort` with `SigEq` preservation. -/
theorem fastStepPlacedCore_abort_sound_sig
    {fp : FastProgPlaced} {m0 : Memory} {fs1 fs2 : FastState} {s1 : State}
    (hfp : FastProgSoundPlaced fp m0)
    (hag1 : fs1.Agrees s1) (hkf1 : m0.KeepsFrozen s1.mem)
    (hst1 : fastStepPlacedCore fastEvalInstAbort fp fs1 = some fs2) :
    ∃ s2 : State, Step Program.pureMem s1 s2 ∧ fs2.Agrees s2 ∧
      m0.KeepsFrozen s2.mem ∧ SigEq s2 s1 := by
  unfold fastStepPlacedCore at hst1
  cases hrun : fs1.status <;> rw [hrun] at hst1
  · dsimp only at hst1
    have hmod_eq : ∀ x, Nat.mod x 4 = x % 4 := fun _ => rfl
    have hdiv_eq : ∀ x, Nat.div x 4 = x / 4 := fun _ => rfl
    rw [hag1.pc, hmod_eq, hdiv_eq] at hst1
    have hsrun : s1.status = .Running := hag1.status.symm.trans hrun
    split at hst1
    · rename_i hcond
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hcond
      have hspec := hfp s1.pc s1.mem hkf1 hcond.1
      cases hget : lookupStepEntryPlaced fp (s1.pc.toNat / 4) with
      | unmapped => rw [hget] at hst1; nomatch hst1
      | instr inst =>
        rw [hget] at hst1 hspec
        obtain ⟨hag2, hkf2⟩ := fastEvalInstAbort_sound (prog := Program.pureMem) rfl hag1 hst1
        have hsig2 := fastEvalInstAbort_sig_unchanged (prog := Program.pureMem) rfl hag1 hst1
        exact ⟨Program.pureMem.evalInst inst s1, Step.exec hsrun hspec, hag2,
          keepsFrozen_trans hkf1 hkf2, hsig2⟩
    · nomatch hst1
  all_goals nomatch hst1

private theorem fastReachablePlacedAbort_sig_sound
    {fp : FastProgPlaced} {m0 : Memory} {fs0 fsf : FastState} {s0 : State}
    (hreach : FastReachablePlacedCore fastEvalInstAbort fp fs0 fsf)
    (hfp : FastProgSoundPlaced fp m0)
    (hag : fs0.Agrees s0)
    (hkf : m0.KeepsFrozen s0.mem) :
    ∃ sf : State,
      Steps Program.pureMem s0 sf ∧
      fsf.Agrees sf ∧
      m0.KeepsFrozen sf.mem ∧
      SigEq sf s0 := by
  have hstep_sig : ∀ {fs1 fs2 : FastState} {s1 : State},
      fs1.Agrees s1 → m0.KeepsFrozen s1.mem →
      fastStepPlacedCore fastEvalInstAbort fp fs1 = some fs2 →
      ∃ s2 : State, Step Program.pureMem s1 s2 ∧ fs2.Agrees s2 ∧
        m0.KeepsFrozen s2.mem ∧ SigEq s2 s1 :=
    fun hag1 hkf1 hst1 => fastStepPlacedCore_abort_sound_sig hfp hag1 hkf1 hst1
  have hsteps_sig : ∀ {fuel : Nat} {fs1 fs2 : FastState} {s1 : State},
      fs1.Agrees s1 → m0.KeepsFrozen s1.mem →
      PlacedExecCore.fastRunStepsPlacedCore fastEvalInstAbort fuel fp fs1 = some fs2 →
      ∃ s2 : State, Steps Program.pureMem s1 s2 ∧ fs2.Agrees s2 ∧
        m0.KeepsFrozen s2.mem ∧ SigEq s2 s1 := by
    intro fuel
    induction fuel with
    | zero =>
      intro _ _ s1 hag1 hkf1 hrun
      injection hrun with hrun; subst hrun
      exact ⟨s1, .refl s1, hag1, hkf1, SigEq.refl s1⟩
    | succ n ih =>
      intro fs1 fs2 s1 hag1 hkf1 hrun
      unfold PlacedExecCore.fastRunStepsPlacedCore at hrun
      cases hst1 : fs1.status <;> rw [hst1] at hrun
      · dsimp only at hrun
        cases hst : fastStepPlacedCore fastEvalInstAbort fp fs1 with
        | none => rw [hst] at hrun; nomatch hrun
        | some fsm =>
          rw [hst] at hrun
          obtain ⟨sm, hsem1, hagm, hkfm, hsigm⟩ := hstep_sig hag1 hkf1 hst
          obtain ⟨sf, hsems, hagf, hkff, hsigf⟩ := ih hagm hkfm hrun
          exact ⟨sf, .step hsem1 hsems, hagf, hkff, hsigf.trans hsigm⟩
      all_goals
        injection hrun with hrun; subst hrun
        exact ⟨s1, .refl s1, hag1, hkf1, SigEq.refl s1⟩
  have hpow2_sig : ∀ {k : Nat} {fs1 fs2 : FastState} {s1 : State},
      fs1.Agrees s1 → m0.KeepsFrozen s1.mem →
      PlacedExecCore.fastRunPow2PlacedCore fastEvalInstAbort fp k fs1 = some fs2 →
      ∃ s2 : State, Steps Program.pureMem s1 s2 ∧ fs2.Agrees s2 ∧
        m0.KeepsFrozen s2.mem ∧ SigEq s2 s1 := by
    intro k
    induction k with
    | zero =>
      intro fs1 fs2 s1 hag1 hkf1 hrun
      unfold PlacedExecCore.fastRunPow2PlacedCore at hrun
      cases hst1 : fs1.status <;> rw [hst1] at hrun
      · obtain ⟨s2, hsem, hag2, hkf2, hsig2⟩ := hstep_sig hag1 hkf1 hrun
        exact ⟨s2, .step hsem (.refl s2), hag2, hkf2, hsig2⟩
      all_goals
        injection hrun with hrun; subst hrun
        exact ⟨s1, .refl s1, hag1, hkf1, SigEq.refl s1⟩
    | succ n ih =>
      intro fs1 fs2 s1 hag1 hkf1 hrun
      unfold PlacedExecCore.fastRunPow2PlacedCore at hrun
      cases hst1 : fs1.status <;> rw [hst1] at hrun
      · dsimp only at hrun
        cases hmid : PlacedExecCore.fastRunPow2PlacedCore fastEvalInstAbort fp n fs1 with
        | none => rw [hmid] at hrun; nomatch hrun
        | some fsm =>
          rw [hmid] at hrun
          obtain ⟨sm, hst1, hagm, hkfm, hsigm⟩ := ih hag1 hkf1 hmid
          obtain ⟨sf, hst2, hagf, hkff, hsigf⟩ := ih hagm hkfm hrun
          have htrans : ∀ {a b c : State}, Steps Program.pureMem a b → Steps Program.pureMem b c →
              Steps Program.pureMem a c := by
            intro a b c hab hbc; induction hab with | refl => exact hbc | step hs _ ih => exact .step hs (ih hbc)
          exact ⟨sf, htrans hst1 hst2, hagf, hkff, hsigf.trans hsigm⟩
      all_goals
        injection hrun with hrun; subst hrun
        exact ⟨s1, .refl s1, hag1, hkf1, SigEq.refl s1⟩
  induction hreach generalizing s0 with
  | refl _ => exact ⟨s0, .refl s0, hag, hkf, SigEq.refl s0⟩
  | chunk _ hrun => exact hsteps_sig hag hkf hrun
  | pow2 _ hrun => exact hpow2_sig hag hkf hrun
  | trans _ _ ih1 ih2 =>
    obtain ⟨sm, hst1, hagm, hkfm, hsigm⟩ := ih1 hag hkf
    obtain ⟨sf, hst2, hagf, hkff, hsigf⟩ := ih2 hagm hkfm
    have htrans : ∀ {a b c : State}, Steps Program.pureMem a b → Steps Program.pureMem b c →
        Steps Program.pureMem a c := by
      intro a b c hab hbc; induction hab with | refl => exact hbc | step hs _ ih => exact .step hs (ih hbc)
    exact ⟨sf, htrans hst1 hst2, hagf, hkff, hsigf.trans hsigm⟩

private theorem fastRunPow2CachedPlacedAbortSig_steps_sound
    {fp : FastProgPlaced} {m0 : Memory} {k : Nat}
    {ic ic' : BinTree StepEntryPlaced} {st stf : AbortSigState} {s : State}
    (hfp : FastProgSoundPlaced fp m0)
    (hic : ICachePlacedSound fp ic)
    (hag : st.Agrees s)
    (hkf : m0.KeepsFrozen s.mem)
    (hrun : fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSig fp k ic st = some (ic', stf)) :
    ICachePlacedSound fp ic' ∧
    ∃ sf : State, Steps Program.pureMem s sf ∧ stf.Agrees sf ∧ m0.KeepsFrozen sf.mem := by
  induction k generalizing ic ic' st stf s with
  | zero =>
    unfold fastRunPow2CachedPlacedAbortSig at hrun
    cases hst : st.fs.status <;> rw [hst] at hrun
    · obtain ⟨hic', s', hsem, hag', hkf'⟩ :=
        fastStepCachedPlacedAbortSig_sound hfp hic hag hkf hrun
      exact ⟨hic', s', .step hsem (.refl s'), hag', hkf'⟩
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, s, .refl s, hag, hkf⟩
  | succ n ih =>
    unfold fastRunPow2CachedPlacedAbortSig at hrun
    cases hst : st.fs.status <;> rw [hst] at hrun
    · dsimp only at hrun
      cases hmid : fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSig fp n ic st with
      | none => rw [hmid] at hrun; nomatch hrun
      | some p =>
        rcases p with ⟨ic1, st1⟩
        rw [hmid] at hrun
        obtain ⟨hic1, s1, hst1, hag1, hkf1⟩ := ih hic hag hkf hmid
        obtain ⟨hic2, sf, hst2, hagf, hkff⟩ := ih hic1 hag1 hkf1 hrun
        have htrans : ∀ {a b c : State}, Steps Program.pureMem a b → Steps Program.pureMem b c →
            Steps Program.pureMem a c := by
          intro a b c hab hbc; induction hab with | refl => exact hbc | step hs _ ih => exact .step hs (ih hbc)
        exact ⟨hic2, sf, htrans hst1 hst2, hagf, hkff⟩
    all_goals
      injection hrun with hp; injection hp with h1 h2; subst h1 h2
      exact ⟨hic, s, .refl s, hag, hkf⟩

/-- Direct-ELF `.aborted` (empty-stdout `SIGABRT`) soundness for an LSE-capable checkpoint chain
using `fastEvalInstAbortSig` on the final chunk. -/
theorem cliRunElf_of_elfFinalChunk_aborted_lse
    {elf : ElfImage} {addrs : CliElfAddrs}
    {fs : ElfFullSpecPlaced} {realInp fastInp : Inputs} {k : Nat} {src : MkCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hinp : realInp = fastInp)
    (hreach : ElfCkptReachablePlacedLse fs fastInp src)
    (hok : checkElfFinalChunkPlacedAbortedLse fs fastInp k src = true) :
    cliRunElf elf addrs realInp = some .aborted := by
  subst hinp
  unfold checkElfFinalChunkPlacedAbortedLse at hok
  dsimp only at hok
  cases hinit_h : initFastStateFromBasePlaced (headerElfOfFullPlaced fs) (prebuiltOfFullPlaced fs)
      realInp with
  | none => rw [hinit_h] at hok; nomatch hok
  | some fs0 =>
    rw [hinit_h] at hok
    dsimp only at hok
    have hinit_e : initFastStateFromBasePlaced elf (prebuiltOfFullPlaced fs) realInp = some fs0 := by
      rw [initFastStateFromBasePlaced_congr (e1 := elf) (e2 := headerElfOfFullPlaced fs)
        (prebuiltOfFullPlaced fs) realInp
        hv.entry_eq hv.phdrVaddr_eq hv.phent_eq hv.phnum_eq hv.brkStart_eq,
        hinit_h]
    cases hrun : fastRunPow2CachedPlacedAbortSig fastEvalInstAbortSig (prebuiltOfFullPlaced fs).prog
        k .empty { fs := src (prebuiltOfFullPlaced fs) fs0, sigMask := 0#64, sigPending := 0#64 } with
    | none => rw [hrun] at hok; nomatch hok
    | some p =>
      rcases p with ⟨ic', stf⟩
      rw [hrun] at hok
      dsimp only at hok
      obtain ⟨s0, hload, hag0, hfp⟩ := initFastStateFromBaseElf_sound_of_valid hv hinit_e
      obtain ⟨hm0, hp0, ha0⟩ := loadState_sig_defaults hload
      obtain ⟨sm, hst1, hagm, hkfm, hsigm⟩ :=
        fastReachablePlacedAbort_sig_sound (hreach fs0 hinit_h) hfp hag0 (keepsFrozen_refl _)
      have hagm_sig : AbortSigState.Agrees
          { fs := src (prebuiltOfFullPlaced fs) fs0, sigMask := 0#64, sigPending := 0#64 } sm :=
        ⟨hagm, (hsigm.1.trans hm0).symm, (hsigm.2.1.trans hp0).symm, hsigm.2.2.trans ha0⟩
      obtain ⟨_, sf, hst2, hagf_sig, _⟩ :=
        fastRunPow2CachedPlacedAbortSig_steps_sound hfp
          (icachePlacedSound_empty _) hagm_sig hkfm hrun
      obtain ⟨hst, hout⟩ := checkFastAborted_sound hagf_sig.1 hok
      have htrans : ∀ {a b c : State}, Steps Program.pureMem a b → Steps Program.pureMem b c →
          Steps Program.pureMem a c := by
        intro a b c hab hbc; induction hab with | refl => exact hbc | step hs _ ih => exact .step hs (ih hbc)
      exact cliRun_eq_some_of_signaled hload (htrans hst1 hst2) hst hout

end

end Symbolic.BugInjection.Proofs.CliExec.FastEvalAbort
