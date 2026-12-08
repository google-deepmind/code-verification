/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmap
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMem
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBrk
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallRead
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallWrite
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallOpenat
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallFs
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAbort
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallSig

import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall

open Arm64 (State Reg SIM_TID
  SYS_FCNTL SYS_OPENAT SYS_CLOSE SYS_READ SYS_WRITE SYS_FSTAT
  SYS_EXIT SYS_EXIT_GROUP SYS_SET_TID_ADDRESS SYS_FUTEX SYS_GETPID SYS_GETTID
  SYS_BRK SYS_MUNMAP SYS_MMAP
  SYS_TKILL SYS_TGKILL SYS_SIGALTSTACK SYS_RT_SIGACTION SYS_RT_SIGPROCMASK
  execFcntl execOpenat execClose execRead execWrite execFstat
  execExit execSetTidAddress execFutex execGetpid execBrk execMunmap execMmapRel
  execTkill execTgkill execSigaltstack execRtSigaction execRtSigprocmask)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (RelocState getGprTag setGprTag RelocAgrees)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (CellsHavePerm TagsBounded
  regTagBounded_concrete tagsBounded_setGprTag readReg64_concrete
  relocAgrees_advancePC relocAgrees_writeX0_concrete relocAgrees_setStatus)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed (keepsFrozen_refl_mem
  writeReg64_mem advancePC_mem setStatus_mem)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmap (relocExecMmap relocExecMmap_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMem (relocExecMunmap relocExecMunmap_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBrk (relocExecBrk relocExecBrk_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallRead (relocExecRead relocExecRead_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallWrite (relocExecWrite relocExecWrite_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallOpenat (relocExecOpenat relocExecOpenat_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallFs (relocExecFcntl relocExecClose
  relocExecFstat relocExecFutex relocExecFcntl_sound relocExecClose_sound
  relocExecFstat_sound relocExecFutex_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAbort (RelocAbortSigState
  relocExecTkill relocExecTgkill relocExecRtSigprocmask
  relocExecTkill_sound relocExecTgkill_sound relocExecRtSigprocmask_sound)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallSig (relocExecSigaltstack
  relocExecRtSigaction relocExecSigaltstack_sound relocExecRtSigaction_sound)

public section

export BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (CellsHavePerm TagsBounded)
export BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAbort
  (RelocAbortSigState RelocAbortSigState.Agrees)

/-- Relocatable `SVC #0` syscall dispatcher on `RelocState` under `Arm64.Syscall.standard`. -/
@[expose] def relocExecSyscall (st : RelocState) : Option RelocState :=
  if getGprTag st.rm Reg.x8 != .concrete then none
  else
    let nr := st.fs.readReg64 Reg.x8
    if nr == SYS_WRITE then relocExecWrite st
    else if nr == SYS_READ then relocExecRead st
    else if nr == SYS_MMAP then relocExecMmap st
    else if nr == SYS_MUNMAP then relocExecMunmap st
    else if nr == SYS_BRK then relocExecBrk st
    else if nr == SYS_OPENAT then relocExecOpenat st
    else if nr == SYS_CLOSE then relocExecClose st
    else if nr == SYS_FSTAT then relocExecFstat st
    else if nr == SYS_FCNTL then relocExecFcntl st
    else if nr == SYS_FUTEX then relocExecFutex st
    else if nr == SYS_EXIT || nr == SYS_EXIT_GROUP then
      if getGprTag st.rm Reg.x0 != .concrete then none
      else some { st with fs := st.fs.setStatus (.Exited (st.fs.readReg64 Reg.x0)) }
    else if nr == SYS_SET_TID_ADDRESS || nr == SYS_GETPID || nr == SYS_GETTID then
      some { fs := (st.fs.writeReg64 Reg.x0 SIM_TID).advancePC,
             rm := setGprTag st.rm Reg.x0 .concrete }
    else none

/-- Signal-tracking `SVC #0` syscall dispatcher on `RelocAbortSigState`, extending
`relocExecSyscall` with `tkill` (`130`), `tgkill` (`131`), `sigaltstack` (`132`),
`rt_sigaction` (`134`), and `rt_sigprocmask` (`135`). -/
@[expose] def relocExecSyscallAbortSig (ast : RelocAbortSigState) : Option RelocAbortSigState :=
  if getGprTag ast.st.rm Reg.x8 != .concrete then none
  else
    let nr := ast.st.fs.readReg64 Reg.x8
    if nr == SYS_TKILL then relocExecTkill ast
    else if nr == SYS_TGKILL then relocExecTgkill ast
    else if nr == SYS_SIGALTSTACK then relocExecSigaltstack ast
    else if nr == SYS_RT_SIGACTION then relocExecRtSigaction ast
    else if nr == SYS_RT_SIGPROCMASK then relocExecRtSigprocmask ast
    else
      match relocExecSyscall ast.st with
      | some st' => some { ast with st := st' }
      | none => none

private theorem std_fcntl {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_FCNTL) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execFcntl s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_openat {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_OPENAT) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execOpenat s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_close {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_CLOSE) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execClose s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_read {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_READ) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execRead s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_write {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_WRITE) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execWrite s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_fstat {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_FSTAT) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execFstat s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_exit {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_EXIT) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execExit s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_exitGroup {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_EXIT_GROUP) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execExit s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_setTidAddress {s s' : State}
    (h : (s.readReg64 Reg.x8 == SYS_SET_TID_ADDRESS) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execSetTidAddress s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_futex {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_FUTEX) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execFutex s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_getpid {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_GETPID) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execGetpid s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_gettid {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_GETTID) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execGetpid s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_brk {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_BRK) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execBrk s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_munmap {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_MUNMAP) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execMunmap s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_mmap {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_MMAP) = true) :
    Arm64.Syscall.standard s s' ↔ execMmapRel s s' := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_tkill {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_TKILL) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execTkill s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_tgkill {s s' : State} (h : (s.readReg64 Reg.x8 == SYS_TGKILL) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execTgkill s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_sigaltstack {s s' : State}
    (h : (s.readReg64 Reg.x8 == SYS_SIGALTSTACK) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execSigaltstack s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_rtSigaction {s s' : State}
    (h : (s.readReg64 Reg.x8 == SYS_RT_SIGACTION) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execRtSigaction s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem std_rtSigprocmask {s s' : State}
    (h : (s.readReg64 Reg.x8 == SYS_RT_SIGPROCMASK) = true) :
    Arm64.Syscall.standard s s' ↔ s' = execRtSigprocmask s := by
  unfold Arm64.Syscall.standard Arm64.Syscall.dispatch; rw [eq_of_beq h]; rfl

private theorem lift_det_sig {st' : RelocState} {env : Nat → BitVec 64} {s sDet : State}
    (hiff : ∀ s', Arm64.Syscall.standard s s' ↔ s' = sDet)
    (h : RelocAgrees st' env sDet ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
      s.mem.KeepsFrozen sDet.mem ∧
      sDet.sigMask = s.sigMask ∧ sDet.sigPending = s.sigPending ∧ sDet.sigActions = s.sigActions) :
    (∃ s', Arm64.Syscall.standard s s') ∧
    ∀ s', Arm64.Syscall.standard s s' →
      ∃ env', RelocAgrees st' env' s' ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
        s.mem.KeepsFrozen s'.mem ∧
        s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.sigActions = s.sigActions :=
  ⟨⟨sDet, (hiff sDet).mpr rfl⟩, fun s' hs' => by
    rw [(hiff s').mp hs']; exact ⟨env, h⟩⟩

private theorem lift_det_abort {ast' : RelocAbortSigState} {env : Nat → BitVec 64} {s sDet : State}
    (hiff : ∀ s', Arm64.Syscall.standard s s' ↔ s' = sDet)
    (h : ast'.Agrees env sDet ∧ CellsHavePerm ast'.st.fs.mem ∧ TagsBounded ast'.st.rm ∧
      s.mem.KeepsFrozen sDet.mem) :
    (∃ s', Arm64.Syscall.standard s s') ∧
    ∀ s', Arm64.Syscall.standard s s' →
      ∃ env', ast'.Agrees env' s' ∧ CellsHavePerm ast'.st.fs.mem ∧ TagsBounded ast'.st.rm ∧
        s.mem.KeepsFrozen s'.mem :=
  ⟨⟨sDet, (hiff sDet).mpr rfl⟩, fun s' hs' => by
    rw [(hiff s').mp hs']; exact ⟨env, h⟩⟩

/-- Demonic relational soundness of `relocExecSyscall` against `Arm64.Syscall.standard`,
additionally recording that signal mask, pending mask, and dispositions are preserved. -/
theorem relocExecSyscall_sound_sig
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecSyscall st = some st') :
    (∃ s', Arm64.Syscall.standard s s') ∧
    ∀ s', Arm64.Syscall.standard s s' →
      ∃ env', RelocAgrees st' env' s' ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
        s.mem.KeepsFrozen s'.mem ∧
        s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.sigActions = s.sigActions := by
  unfold relocExecSyscall at heval
  by_cases hx8 : (getGprTag st.rm Reg.x8 != .concrete) = true
  · simp only [hx8, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hx8, Bool.false_eq_true, ↓reduceIte] at heval
  have hx8c : getGprTag st.rm Reg.x8 = .concrete := by
    cases h : getGprTag st.rm Reg.x8 <;> simp [h] at hx8 ⊢
  rw [← readReg64_concrete hag hx8c] at heval
  by_cases hwr : (s.readReg64 Reg.x8 == SYS_WRITE) = true
  · simp only [hwr, ↓reduceIte] at heval
    exact lift_det_sig (fun _ => std_write hwr) (relocExecWrite_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hwr, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hrd : (s.readReg64 Reg.x8 == SYS_READ) = true
  · simp only [hrd, ↓reduceIte] at heval
    exact lift_det_sig (fun _ => std_read hrd) (relocExecRead_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hrd, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hmm : (s.readReg64 Reg.x8 == SYS_MMAP) = true
  · simp only [hmm, ↓reduceIte] at heval
    obtain ⟨⟨s0, hs0⟩, hall⟩ := relocExecMmap_sound hag hclean htb heval
    exact ⟨⟨s0, (std_mmap hmm).mpr hs0⟩, fun s' hs' => hall s' ((std_mmap hmm).mp hs')⟩
  simp only [Bool.eq_false_iff.mpr hmm, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hmu : (s.readReg64 Reg.x8 == SYS_MUNMAP) = true
  · simp only [hmu, ↓reduceIte] at heval
    exact lift_det_sig (fun _ => std_munmap hmu) (relocExecMunmap_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hmu, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hbk : (s.readReg64 Reg.x8 == SYS_BRK) = true
  · simp only [hbk, ↓reduceIte] at heval
    exact lift_det_sig (fun _ => std_brk hbk) (relocExecBrk_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hbk, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hop : (s.readReg64 Reg.x8 == SYS_OPENAT) = true
  · simp only [hop, ↓reduceIte] at heval
    exact lift_det_sig (fun _ => std_openat hop) (relocExecOpenat_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hop, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hcl : (s.readReg64 Reg.x8 == SYS_CLOSE) = true
  · simp only [hcl, ↓reduceIte] at heval
    exact lift_det_sig (fun _ => std_close hcl) (relocExecClose_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hcl, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hfs : (s.readReg64 Reg.x8 == SYS_FSTAT) = true
  · simp only [hfs, ↓reduceIte] at heval
    exact lift_det_sig (fun _ => std_fstat hfs) (relocExecFstat_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hfs, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hfc : (s.readReg64 Reg.x8 == SYS_FCNTL) = true
  · simp only [hfc, ↓reduceIte] at heval
    exact lift_det_sig (fun _ => std_fcntl hfc) (relocExecFcntl_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hfc, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hfx : (s.readReg64 Reg.x8 == SYS_FUTEX) = true
  · simp only [hfx, ↓reduceIte] at heval
    exact lift_det_sig (fun _ => std_futex hfx) (relocExecFutex_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hfx, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hex : (s.readReg64 Reg.x8 == SYS_EXIT || s.readReg64 Reg.x8 == SYS_EXIT_GROUP) = true
  · simp only [hex, ↓reduceIte] at heval
    by_cases hx0 : (getGprTag st.rm Reg.x0 != .concrete) = true
    · simp only [hx0, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hx0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
    subst heval
    have hx0c : getGprTag st.rm Reg.x0 = .concrete := by
      cases h : getGprTag st.rm Reg.x0 <;> simp [h] at hx0 ⊢
    have hiff : ∀ s', Arm64.Syscall.standard s s' ↔ s' = execExit s := fun _ => by
      rcases Bool.or_eq_true _ _ |>.mp hex with h1 | h2
      · exact std_exit h1
      · exact std_exitGroup h2
    refine lift_det_sig (env := env) hiff ⟨?_, by rw [setStatus_mem]; exact hclean, htb,
      keepsFrozen_refl_mem _, rfl, rfl, rfl⟩
    unfold execExit; rw [readReg64_concrete hag hx0c]
    exact relocAgrees_setStatus hag (.Exited (st.fs.readReg64 Reg.x0))
  simp only [Bool.eq_false_iff.mpr hex, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases htid : (s.readReg64 Reg.x8 == SYS_SET_TID_ADDRESS ||
      s.readReg64 Reg.x8 == SYS_GETPID || s.readReg64 Reg.x8 == SYS_GETTID) = true
  · simp only [htid, ↓reduceIte, Option.some.injEq] at heval; subst heval
    have hiff : ∀ s', Arm64.Syscall.standard s s' ↔ s' = (s.writeReg64 Reg.x0 SIM_TID).advancePC :=
      fun _ => by
        rcases Bool.or_eq_true _ _ |>.mp htid with h12 | h3
        · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
          · exact std_setTidAddress h1
          · exact std_getpid h2
        · exact std_gettid h3
    have hag' := relocAgrees_advancePC (relocAgrees_writeX0_concrete hag SIM_TID)
    dsimp only at hag'
    exact lift_det_sig hiff ⟨hag', by rw [advancePC_mem, writeReg64_mem]; exact hclean,
      tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _),
      keepsFrozen_refl_mem _, rfl, rfl, rfl⟩
  · simp only [Bool.eq_false_iff.mpr htid, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval

/-- Demonic relational soundness of `relocExecSyscall` against `Arm64.Syscall.standard`. -/
theorem relocExecSyscall_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecSyscall st = some st') :
    (∃ s', Arm64.Syscall.standard s s') ∧
    ∀ s', Arm64.Syscall.standard s s' →
      ∃ env', RelocAgrees st' env' s' ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
        s.mem.KeepsFrozen s'.mem := by
  obtain ⟨hex, hall⟩ := relocExecSyscall_sound_sig hag hclean htb heval
  refine ⟨hex, fun s' hs' => ?_⟩
  obtain ⟨env', h1, h2, h3, h4, _⟩ := hall s' hs'
  exact ⟨env', h1, h2, h3, h4⟩

/-- Demonic relational soundness of `relocExecSyscallAbortSig` against `Arm64.Syscall.standard`. -/
theorem relocExecSyscallAbortSig_sound
    {st st' : RelocAbortSigState} {env : Nat → BitVec 64} {s : State}
    (hag : st.Agrees env s) (hclean : CellsHavePerm st.st.fs.mem) (htb : TagsBounded st.st.rm)
    (heval : relocExecSyscallAbortSig st = some st') :
    (∃ s', Arm64.Syscall.standard s s') ∧
    ∀ s', Arm64.Syscall.standard s s' →
      ∃ env', st'.Agrees env' s' ∧ CellsHavePerm st'.st.fs.mem ∧ TagsBounded st'.st.rm ∧
        s.mem.KeepsFrozen s'.mem := by
  unfold relocExecSyscallAbortSig at heval
  by_cases hx8 : (getGprTag st.st.rm Reg.x8 != .concrete) = true
  · simp only [hx8, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hx8, Bool.false_eq_true, ↓reduceIte] at heval
  have hx8c : getGprTag st.st.rm Reg.x8 = .concrete := by
    cases h : getGprTag st.st.rm Reg.x8 <;> simp [h] at hx8 ⊢
  rw [← readReg64_concrete hag.1 hx8c] at heval
  by_cases htk : (s.readReg64 Reg.x8 == SYS_TKILL) = true
  · simp only [htk, ↓reduceIte] at heval
    exact lift_det_abort (fun _ => std_tkill htk) (relocExecTkill_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr htk, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases htg : (s.readReg64 Reg.x8 == SYS_TGKILL) = true
  · simp only [htg, ↓reduceIte] at heval
    exact lift_det_abort (fun _ => std_tgkill htg) (relocExecTgkill_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr htg, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hss : (s.readReg64 Reg.x8 == SYS_SIGALTSTACK) = true
  · simp only [hss, ↓reduceIte] at heval
    exact lift_det_abort (fun _ => std_sigaltstack hss)
      (relocExecSigaltstack_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hss, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hsa : (s.readReg64 Reg.x8 == SYS_RT_SIGACTION) = true
  · simp only [hsa, ↓reduceIte] at heval
    exact lift_det_abort (fun _ => std_rtSigaction hsa)
      (relocExecRtSigaction_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hsa, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hsp : (s.readReg64 Reg.x8 == SYS_RT_SIGPROCMASK) = true
  · simp only [hsp, ↓reduceIte] at heval
    exact lift_det_abort (fun _ => std_rtSigprocmask hsp)
      (relocExecRtSigprocmask_sound hag hclean htb heval)
  simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at heval
  cases hsub : relocExecSyscall st.st with
  | none => rw [hsub] at heval; nomatch heval
  | some rst' =>
    rw [hsub] at heval; injection heval with heq; subst heq
    obtain ⟨hex, hall⟩ := relocExecSyscall_sound_sig hag.1 hclean htb hsub
    refine ⟨hex, fun s' hs' => ?_⟩
    obtain ⟨env', hag', hcl', htb', hkf', hmask, hpend, hacts⟩ := hall s' hs'
    exact ⟨env', ⟨hag', hag.2.1.trans hmask.symm, hag.2.2.1.trans hpend.symm,
      hacts.trans hag.2.2.2⟩, hcl', htb', hkf'⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscall
