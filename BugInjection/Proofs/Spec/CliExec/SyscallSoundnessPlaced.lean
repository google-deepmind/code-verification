/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Mathlib.Tactic.Set
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.RadixMemVm
public import BugInjection.Proofs.Spec.CliExec.RadixMemMmap
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalAlu
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
public import BugInjection.Proofs.Spec.CliExec.FastEvalSimd
public import BugInjection.Proofs.Spec.CliExec.FastEval
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.SyscallFsSound
public import BugInjection.Proofs.Spec.CliExec.InstKeepsFrozen

/-!
# `Program.pureMem` Syscall and Instruction Evaluator Soundness (`SyscallSoundnessPlaced`)

Proves deterministic `InstStepDet` + `FastState.Agrees` + `Mem.KeepsFrozen` soundness of
`PlacedExecCore.fastExecSyscallPlaced` and `PlacedExecCore.fastEvalInstPlaced` against
`Arm64.Syscall.standard` (`evalSvcRel`) and `Arm64.execInstPure`. Non-deterministic relational
syscalls (non-`MAP_FIXED` `SYS_mmap`, `SYS_mremap`, `getrandom`, `clock_gettime`,
`sched_getaffinity`) return `none` in `FastSyscalls` so every accepted step is provably
deterministic (`StepDet Program.pureMem`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound
open Symbolic.BugInjection.Proofs.CliExec.InstKeepsFrozen

/-- Instruction-evaluator soundness contract (`InstStepDet` + `Agrees` + `KeepsFrozen`) against
`Arm64.Syscall.standard` and `Arm64.execInstPure`. -/
def EvalSoundPlaced (evalF : Arm64.Instr → FastState → Option FastState) : Prop :=
  ∀ {prog : Arm64.Program}, prog.svc = Arm64.Syscall.standard →
    ∀ {inst : Arm64.Instr} {fs fs' : FastState} {s : Arm64.State},
      fs.Agrees s → evalF inst fs = some fs' →
        ∃ s' : Arm64.State,
          FastEvalScalar.InstStepDet prog inst s s' ∧
          fs'.Agrees s' ∧
          s.mem.KeepsFrozen s'.mem

/-! ## `wrapSvcState` & `Syscall.standard` Dispatch Lemmas -/

private theorem wrapSvcState_agrees_of_agrees {sRaw s : State} {fs fs' : FastState}
    (hag : fs.Agrees s)
    (hag' : fs'.Agrees sRaw)
    (hkf : s.mem.KeepsFrozen sRaw.mem)
    (htpidr : fs'.tpidrEl0 = fs.tpidrEl0) :
    fs'.Agrees (wrapSvcState s sRaw) ∧ s.mem.KeepsFrozen (wrapSvcState s sRaw).mem := by
  have hmem_ag : fs'.mem.Agrees (wrapSvcState s sRaw).mem := by
    intro a
    dsimp only [wrapSvcState]
    by_cases hf : (s.mem.perm a).frozen = true
    · simp only [hf, ↓reduceIte]
      exact (hag'.mem a).trans (cells_eq_of_keepsFrozen hkf hf)
    · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte]
      exact hag'.mem a
  have hkf_eval : s.mem.KeepsFrozen (wrapSvcState s sRaw).mem := by
    apply keepsFrozen_of_cells_eq
    intro a hf
    dsimp only [wrapSvcState]
    have hf' : (s.mem.perm a).frozen = true := hf
    simp only [hf', ↓reduceIte]
  exact ⟨⟨hag'.regs, hag'.sp, hag'.pc, hag'.pstate, hmem_ag, htpidr.trans hag.tpidrEl0,
    hag'.fpsr, hag'.brkStart, hag'.brk, hag'.physMemAvail, hag'.fs,
    hag'.exclFails, hag'.trace, hag'.status, hag'.sigAltStack⟩, hkf_eval⟩

theorem syscall_standard_fcntl {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 25#64) = true) :
    Syscall.standard s s' ↔ s' = execFcntl s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_openat {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 56#64) = true) :
    Syscall.standard s s' ↔ s' = execOpenat s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_close {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 57#64) = true) :
    Syscall.standard s s' ↔ s' = execClose s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_read {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 63#64) = true) :
    Syscall.standard s s' ↔ s' = execRead s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_write {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 64#64) = true) :
    Syscall.standard s s' ↔ s' = execWrite s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_fstat {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 80#64) = true) :
    Syscall.standard s s' ↔ s' = execFstat s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_exit {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 93#64) = true) :
    Syscall.standard s s' ↔ s' = execExit s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_exitGroup {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 94#64) = true) :
    Syscall.standard s s' ↔ s' = execExit s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_setTidAddress {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 96#64) = true) :
    Syscall.standard s s' ↔ s' = execSetTidAddress s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_futex {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 98#64) = true) :
    Syscall.standard s s' ↔ s' = execFutex s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_getpid {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 172#64) = true) :
    Syscall.standard s s' ↔ s' = execGetpid s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_gettid {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 178#64) = true) :
    Syscall.standard s s' ↔ s' = execGetpid s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_brk {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 214#64) = true) :
    Syscall.standard s s' ↔ s' = execBrk s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_munmap {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 215#64) = true) :
    Syscall.standard s s' ↔ s' = execMunmap s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_mremap {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 216#64) = true) :
    Syscall.standard s s' ↔ execMremapRel s s' := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_mmap {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 222#64) = true) :
    Syscall.standard s s' ↔ execMmapRel s s' := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

theorem syscall_standard_mprotect {s s' : State} (hx8 : (s.readReg64 Reg.x8 == 226#64) = true) :
    Syscall.standard s s' ↔ s' = execMprotect s := by
  unfold Syscall.standard Syscall.dispatch; rw [eq_of_beq hx8]; rfl

/-! ## Virtual-Memory `KeepsFrozen` & Syscall Soundness -/

theorem keepsFrozen_mapZero (m : Memory) (base : BitVec 64) (len : Nat) :
    m.KeepsFrozen (m.mapZero base len) := by
  apply keepsFrozen_of_cells_eq
  intro a hf
  unfold Mem.mapZero
  dsimp only
  unfold Mem.Frozen at hf
  cases hp : m.perm a with
  | none => simp [hp] at hf
  | some _ => simp [Option.mapped]

theorem keepsFrozen_unmapNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    m.KeepsFrozen (m.unmapNonFrozen base len) := by
  apply keepsFrozen_of_cells_eq
  intro a hf
  unfold Mem.unmapNonFrozen
  dsimp only
  have hf' : (m.perm a).frozen = true := hf
  simp [hf']

theorem keepsFrozen_setPermNonFrozen (m : Memory) (base : BitVec 64) (len : Nat) (p : Perm) :
    m.KeepsFrozen (m.setPermNonFrozen base len p) := by
  apply keepsFrozen_of_cells_eq
  intro a hf
  unfold Mem.setPermNonFrozen
  dsimp only
  have hf' : (m.perm a).frozen = true := hf
  simp [hf']

theorem keepsFrozen_remapRw (m : Memory) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) :
    m.KeepsFrozen (m.remapRw oldBase oldSize newBase newSize) := by
  apply keepsFrozen_of_cells_eq
  intro a hf
  unfold Mem.remapRw
  dsimp only
  have hf' : (m.perm a).frozen = true := hf
  simp [hf']

theorem fastExecBrk_sound {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (h : fastExecBrk fs = some fs') :
    fs'.Agrees (execBrk s) ∧ s.mem.KeepsFrozen (execBrk s).mem := by
  unfold fastExecBrk at h
  unfold execBrk
  rw [FastState.readReg64_eq hag Reg.x0, hag.brkStart, hag.brk, hag.physMemAvail] at h
  set addr := s.readReg64 Reg.x0
  by_cases hc : (addr == 0#64 || addr.ult s.brkStart) = true
  · simp only [hc, ↓reduceIte] at h ⊢
    injection h with h; subst h
    exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 s.brk),
      keepsFrozen_refl s.mem⟩
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    set oldPage := Arm64.pageAlignUp s.brk.toNat
    set newPage := Arm64.pageAlignUp addr.toNat
    by_cases heq : (newPage == oldPage) = true
    · simp only [heq, ↓reduceIte] at h ⊢
      injection h with h; subst h
      exact ⟨FastState.advancePC_agrees
        (FastState.writeReg64_agrees (fastSetBrk_agrees hag addr) Reg.x0 addr),
        keepsFrozen_refl s.mem⟩
    · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hlt : newPage < oldPage
      · simp only [decide_eq_true hlt, ↓reduceIte] at h
        simp only [hlt, ↓reduceIte]
        rw [FastMem.canMap_eq hag.mem, FastMem.allPerm_eq hag.mem, FastMem.countRw_eq hag.mem] at h
        set shrinkBase := BitVec.ofNat 64 newPage
        set shrinkBytes := oldPage - newPage
        by_cases hcm : s.mem.canMap shrinkBase shrinkBytes = true
        · simp only [hcm, ↓reduceIte] at h ⊢
          injection h with h; subst h
          exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 s.brk),
            keepsFrozen_refl s.mem⟩
        · simp only [Bool.eq_false_iff.mpr hcm, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hfr : (!s.mem.allPerm (fun p => !p.frozen) shrinkBase shrinkBytes) = true
          · simp only [hfr, ↓reduceIte] at h; nomatch h
          · simp only [Bool.eq_false_iff.mpr hfr, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hold_lim : oldPage ≤ USER_VA_LIMIT
            · simp only [decide_eq_true hold_lim, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              injection h with h; subst h
              have hm' := FastState.setMem_agrees (fastSetBrk_agrees hag addr)
                (FastMem.unmapNonFrozen_agrees hag.mem shrinkBase shrinkBytes)
              exact ⟨FastState.advancePC_agrees
                (FastState.writeReg64_agrees (fastSetPhysMemAvail_agrees hm' _) Reg.x0 addr),
                keepsFrozen_unmapNonFrozen s.mem shrinkBase shrinkBytes⟩
            · simp only [decide_eq_false hold_lim, Bool.not_false, ↓reduceIte] at h
              nomatch h
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte] at h
        simp only [hlt, ↓reduceIte]
        rw [FastMem.canMap_eq hag.mem] at h
        set growBytes := newPage - oldPage
        by_cases hg1 : ((!decide (newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT)) ||
            (!s.mem.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP))) = true
        · simp only [hg1, ↓reduceIte] at h ⊢
          injection h with h; subst h
          exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 s.brk),
            keepsFrozen_refl s.mem⟩
        · simp only [Bool.eq_false_iff.mpr hg1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hoom : (!decide (growBytes ≤ s.physMemAvail)) = true
          · simp only [hoom, ↓reduceIte] at h ⊢
            injection h with h; subst h
            exact ⟨FastState.setStatus_agrees hag .OutOfMemory, keepsFrozen_refl s.mem⟩
          · simp only [Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte] at h ⊢
            injection h with h; subst h
            have hm' := FastState.setMem_agrees (fastSetBrk_agrees hag addr)
              (FastMem.mapZero_agrees hag.mem (BitVec.ofNat 64 oldPage) growBytes)
            exact ⟨FastState.advancePC_agrees
              (FastState.writeReg64_agrees (fastSetPhysMemAvail_agrees hm' _) Reg.x0 addr),
              keepsFrozen_mapZero s.mem (BitVec.ofNat 64 oldPage) growBytes⟩

theorem fastExecMunmap_sound {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (h : fastExecMunmap fs = some fs') :
    fs'.Agrees (execMunmap s) ∧ s.mem.KeepsFrozen (execMunmap s).mem := by
  unfold fastExecMunmap at h
  unfold execMunmap
  rw [FastState.readReg64_eq hag Reg.x0, FastState.readReg64_eq hag Reg.x1, hag.physMemAvail] at h
  set addr := untaggedAddr (s.readReg64 Reg.x0)
  set len := (s.readReg64 Reg.x1).toNat
  by_cases hc : (addr.toNat % PAGE_SIZE != 0 || len == 0 || !decide (addr.toNat + pageAlignUp len ≤ 2 ^ 48)) = true
  · simp only [hc, ↓reduceIte] at h ⊢
    injection h with h; subst h
    exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EINVAL)),
      keepsFrozen_refl s.mem⟩
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [FastMem.allPerm_eq hag.mem, FastMem.countRw_eq hag.mem] at h
    by_cases hnf : (!s.mem.allPerm (fun p => !p.frozen) addr (pageAlignUp len)) = true
    · simp only [hnf, ↓reduceIte] at h; nomatch h
    · simp only [Bool.eq_false_iff.mpr hnf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      injection h with h; subst h
      have hm' := FastState.setMem_agrees hag
        (FastMem.unmapNonFrozen_agrees hag.mem addr (pageAlignUp len))
      exact ⟨FastState.advancePC_agrees
        (FastState.writeReg64_agrees (fastSetPhysMemAvail_agrees hm' _) Reg.x0 0#64),
        keepsFrozen_unmapNonFrozen s.mem addr (pageAlignUp len)⟩

theorem fastExecMremap_sound {fs fs' : FastState} {s : State}
    (_hag : fs.Agrees s) (h : fastExecMremap fs = some fs') :
    ∃ sRaw : State, (∀ s', execMremapRel s s' ↔ s' = sRaw) ∧
      fs'.Agrees sRaw ∧ s.mem.KeepsFrozen sRaw.mem :=
  nomatch h

theorem fastExecMmap_sound {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (h : fastExecMmap fs = some fs') :
    ∃ sRaw : State, (∀ s', execMmapRel s s' ↔ s' = sRaw) ∧
      fs'.Agrees sRaw ∧ s.mem.KeepsFrozen sRaw.mem := by
  unfold fastExecMmap at h
  rw [FastState.readReg64_eq hag Reg.x0, FastState.readReg64_eq hag Reg.x1,
      FastState.readReg64_eq hag Reg.x2, FastState.readReg64_eq hag Reg.x3,
      FastState.readReg64_eq hag Reg.x5, hag.physMemAvail] at h
  set len := (s.readReg64 Reg.x1).toNat
  set prot := s.readReg64 Reg.x2
  set flags := s.readReg64 Reg.x3
  by_cases hf1 : ((prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
      (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64) = true
  · simp only [hf1, ↓reduceIte] at h; nomatch h
  · simp only [Bool.eq_false_iff.mpr hf1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hf2 : (len == 0) = true
    · simp only [hf2, ↓reduceIte] at h
      injection h with h; subst h
      refine ⟨(s.writeReg64 Reg.x0 (-EINVAL)).advancePC, ?_,
        FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EINVAL)),
        keepsFrozen_refl s.mem⟩
      intro s'
      unfold execMmapRel
      dsimp only
      change (if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE ||
          flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
            flags != MMAP_FLAGS_PRIVATE_ANON_FIXED ||
          s.readReg64 Reg.x5 != 0#64) = true then _
        else if (len == 0) = true then _ else _) ↔ _
      simp only [Bool.eq_false_iff.mpr hf1, hf2, Bool.false_eq_true, ↓reduceIte]
    · simp only [Bool.eq_false_iff.mpr hf2, Bool.false_eq_true, ↓reduceIte] at h
      set addr := s.readReg64 Reg.x0
      set size := Arm64.pageAlignUp len
      by_cases hfixed : (flags == MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
      · simp only [hfixed, ↓reduceIte] at h
        by_cases hf3 : (addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
            !decide (addr.toNat + size ≤ 2 ^ 48)) = true
        · simp only [hf3, ↓reduceIte] at h; nomatch h
        · simp only [Bool.eq_false_iff.mpr hf3, Bool.false_eq_true, ↓reduceIte] at h
          rw [FastMem.allPerm_eq hag.mem, FastMem.countRw_eq hag.mem] at h
          by_cases hf4 : (!s.mem.allPerm (fun p => !p.frozen) addr size) = true
          · simp only [hf4, ↓reduceIte] at h; nomatch h
          · simp only [Bool.eq_false_iff.mpr hf4, Bool.false_eq_true, ↓reduceIte] at h
            have hdet : ∀ s', execMmapRel s s' ↔
                s' = execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size)
                  (s.mem.countRw addr size) := by
              intro s'
              unfold execMmapRel
              dsimp only
              change (if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE ||
                  flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
                    flags != MMAP_FLAGS_PRIVATE_ANON_FIXED ||
                  s.readReg64 Reg.x5 != 0#64) = true then _
                else if (len == 0) = true then _
                else if (flags == MMAP_FLAGS_PRIVATE_ANON_FIXED) = true then
                  if (addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
                      !decide (addr.toNat + size ≤ 2 ^ 48)) = true then _
                  else if (!s.mem.allPerm (fun p => !p.frozen) addr size) = true then _
                  else _
                else _) ↔ _
              simp only [Bool.eq_false_iff.mpr hf1, Bool.eq_false_iff.mpr hf2, hfixed,
                Bool.eq_false_iff.mpr hf3, Bool.eq_false_iff.mpr hf4, Bool.false_eq_true, ↓reduceIte]
              exact Iff.rfl
            refine ⟨execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size)
              (s.mem.countRw addr size), hdet, ?_⟩
            unfold execMmapAt
            have hunm_ag := FastMem.unmapNonFrozen_agrees hag.mem addr size
            have hmz_ag := FastMem.mapZero_agrees hunm_ag addr size
            have hkf_mz := keepsFrozen_trans (keepsFrozen_unmapNonFrozen s.mem addr size)
              (keepsFrozen_mapZero _ addr size)
            by_cases hprot0 : (prot == MMAP_PROT_NONE) = true
            · simp only [hprot0, ↓reduceIte] at h ⊢
              injection h with h; subst h
              have hsp_ag := FastMem.setPermNonFrozen_agrees hmz_ag addr size Perm.protNone
              have hm' := FastState.setMem_agrees hag hsp_ag
              have hkf_pn := keepsFrozen_trans hkf_mz
                (keepsFrozen_setPermNonFrozen _ addr size Perm.protNone)
              by_cases hrec : (s.mem.countRw addr size == 0) = true
              · have hrec0 : s.mem.countRw addr size = 0 := eq_of_beq hrec
                simp only [hrec, ↓reduceIte]
                have hphys : (fastSetPhysMemAvail (fs.setMem
                    (((fs.mem.unmapNonFrozen addr size).mapZero addr size).setPermNonFrozen
                      addr size Perm.protNone)) (s.physMemAvail + s.mem.countRw addr size)).Agrees
                    (s.setMem (((s.mem.unmapNonFrozen addr size).mapZero addr size).setPermNonFrozen
                      addr size Perm.protNone)) := by
                  have hpa := fastSetPhysMemAvail_agrees hm' (s.physMemAvail + s.mem.countRw addr size)
                  rw [hrec0, Nat.add_zero] at hpa ⊢
                  exact ⟨hpa.regs, hpa.sp, hpa.pc, hpa.pstate, hpa.mem, hpa.tpidrEl0, hpa.fpsr,
                    hpa.brkStart, hpa.brk, hpa.physMemAvail, hpa.fs, hpa.exclFails, hpa.trace,
                    hpa.status, hpa.sigAltStack⟩
                exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hphys Reg.x0 addr),
                  hkf_pn⟩
              · simp only [Bool.eq_false_iff.mpr hrec, Bool.false_eq_true, ↓reduceIte]
                exact ⟨FastState.advancePC_agrees
                  (FastState.writeReg64_agrees (fastSetPhysMemAvail_agrees hm' _) Reg.x0 addr),
                  hkf_pn⟩
            · simp only [Bool.eq_false_iff.mpr hprot0, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hoom : (!decide (size ≤ s.physMemAvail + s.mem.countRw addr size)) = true
              · simp only [hoom, ↓reduceIte] at h ⊢
                injection h with h; subst h
                exact ⟨FastState.setStatus_agrees hag .OutOfMemory, keepsFrozen_refl s.mem⟩
              · simp only [Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte] at h ⊢
                injection h with h; subst h
                have hm' := FastState.setMem_agrees hag hmz_ag
                exact ⟨FastState.advancePC_agrees
                  (FastState.writeReg64_agrees (fastSetPhysMemAvail_agrees hm' _) Reg.x0 addr),
                  hkf_mz⟩
      · simp only [Bool.eq_false_iff.mpr hfixed, Bool.false_eq_true, ↓reduceIte] at h
        nomatch h

theorem fastExecMprotect_sound {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (h : fastExecMprotect fs = some fs') :
    fs'.Agrees (execMprotect s) ∧ s.mem.KeepsFrozen (execMprotect s).mem := by
  unfold fastExecMprotect at h
  unfold execMprotect
  rw [FastState.readReg64_eq hag Reg.x0, FastState.readReg64_eq hag Reg.x1,
      FastState.readReg64_eq hag Reg.x2, hag.physMemAvail] at h
  set addr := untaggedAddr (s.readReg64 Reg.x0)
  set len := (s.readReg64 Reg.x1).toNat
  set prot := s.readReg64 Reg.x2
  by_cases hf1 : (prot != MMAP_PROT_NONE && prot != MMAP_PROT_RW) = true
  · simp only [hf1, ↓reduceIte] at h; nomatch h
  · have hnotrx : (prot == MMAP_PROT_RX) = false := by
      have hf1' : (prot != MMAP_PROT_NONE && prot != MMAP_PROT_RW) = false :=
        Bool.eq_false_iff.mpr hf1
      simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hf1'
      rcases hf1' with hprot | hprot <;> rw [hprot] <;> decide
    simp only [Bool.eq_false_iff.mpr hf1, Bool.false_and, Bool.false_eq_true, hnotrx, ↓reduceIte] at h ⊢
    by_cases hf2 : (addr.toNat % PAGE_SIZE != 0) = true
    · simp only [hf2, ↓reduceIte] at h ⊢
      injection h with h; subst h
      exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EINVAL)),
        keepsFrozen_refl s.mem⟩
    · simp only [Bool.eq_false_iff.mpr hf2, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hf3 : (len == 0) = true
      · simp only [hf3, ↓reduceIte] at h ⊢
        injection h with h; subst h
        exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 0#64),
          keepsFrozen_refl s.mem⟩
      · simp only [Bool.eq_false_iff.mpr hf3, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hwrap : (!decide (len ≤ 2 ^ 64 - PAGE_SIZE) ||
            !decide (addr.toNat + pageAlignUp len < 2 ^ 64)) = true
        · simp only [hwrap, ↓reduceIte] at h ⊢
          injection h with h; subst h
          exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-ENOMEM)),
            keepsFrozen_refl s.mem⟩
        · simp only [Bool.eq_false_iff.mpr hwrap, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hf4 : (!decide (addr.toNat + pageAlignUp len ≤ 2 ^ 48)) = true
          · simp only [hf4, ↓reduceIte] at h; nomatch h
          · simp only [Bool.eq_false_iff.mpr hf4, Bool.false_eq_true, ↓reduceIte] at h ⊢
            rw [FastMem.allPerm_eq hag.mem, FastMem.allPerm_eq hag.mem,
                FastMem.canMap_eq hag.mem, FastMem.countRw_eq hag.mem] at h
            by_cases hf5 : (!s.mem.allPerm (fun p => !p.frozen) addr (pageAlignUp len)) = true
            · simp only [hf5, ↓reduceIte] at h; nomatch h
            · simp only [Bool.eq_false_iff.mpr hf5, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hf6 : (!s.mem.allPerm (·.mapped) addr (pageAlignUp len)) = true
              · simp only [hf6, ↓reduceIte] at h ⊢
                by_cases hcm : s.mem.canMap addr (pageAlignUp len) = true
                · simp only [hcm, ↓reduceIte] at h ⊢
                  injection h with h; subst h
                  exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-ENOMEM)),
                    keepsFrozen_refl s.mem⟩
                · simp only [Bool.eq_false_iff.mpr hcm, Bool.false_eq_true, ↓reduceIte] at h
                  nomatch h
              · simp only [Bool.eq_false_iff.mpr hf6, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hprot0 : (prot == MMAP_PROT_NONE) = true
                · simp only [hprot0, ↓reduceIte] at h ⊢
                  injection h with h; subst h
                  have hm' := FastState.setMem_agrees hag
                    (FastMem.setPermNonFrozen_agrees hag.mem addr (pageAlignUp len) Perm.protNone)
                  exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hm' Reg.x0 0#64),
                    keepsFrozen_setPermNonFrozen s.mem addr (pageAlignUp len) Perm.protNone⟩
                · simp only [Bool.eq_false_iff.mpr hprot0, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  by_cases hoom : (!decide (pageAlignUp len - s.mem.countRw addr (pageAlignUp len) ≤ s.physMemAvail)) = true
                  · simp only [hoom, ↓reduceIte] at h ⊢
                    injection h with h; subst h
                    exact ⟨FastState.setStatus_agrees hag .OutOfMemory, keepsFrozen_refl s.mem⟩
                  · simp only [Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    injection h with h; subst h
                    have hm' := FastState.setMem_agrees hag
                      (FastMem.setPermNonFrozen_agrees hag.mem addr (pageAlignUp len) Perm.rw)
                    exact ⟨FastState.advancePC_agrees
                      (FastState.writeReg64_agrees (fastSetPhysMemAvail_agrees hm' _) Reg.x0 0#64),
                      keepsFrozen_setPermNonFrozen s.mem addr (pageAlignUp len) Perm.rw⟩

/-! ## `tpidrEl0` Preservation Across Syscalls -/

private theorem writeReg64_tpidr (fs : FastState) (r : Reg) (v : BitVec 64) :
    (fs.writeReg64 r v).tpidrEl0 = fs.tpidrEl0 := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  cases r with
  | gpr _ => simp only [FastState.writeReg64]; split <;> rfl
  | sp => simp only [FastState.writeReg64]; split <;> rfl
  | xzr => rfl

private theorem setPC_tpidr (fs : FastState) (pc : BitVec 64) :
    (fs.setPC pc).tpidrEl0 = fs.tpidrEl0 := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  simp only [FastState.setPC]; split <;> rfl

private theorem advancePC_tpidr (fs : FastState) :
    fs.advancePC.tpidrEl0 = fs.tpidrEl0 := setPC_tpidr fs _

private theorem setMem_tpidr (fs : FastState) (fm : FastMem) :
    (fs.setMem fm).tpidrEl0 = fs.tpidrEl0 := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases fm with ⟨_, _, _⟩; rfl

private theorem setFs_tpidr (fs : FastState) (ffs : FastFs.FastFs) :
    (fs.setFs ffs).tpidrEl0 = fs.tpidrEl0 := by
  simp [FastState.setFs, Symbolic.BugInjection.Proofs.CliExec.FastFs.withForcedFastFs_eq,
    FastState.withFields_eq]

private theorem setStatus_tpidr (fs : FastState) (st : ExecStatus) :
    (fs.setStatus st).tpidrEl0 = fs.tpidrEl0 := by
  simp [FastState.setStatus, RadixMemAux.withForcedExecStatus_eq, FastState.withFields_eq]

private theorem appendTrace_tpidr (fs : FastState) (evs : List TraceEvent) :
    (fs.appendTrace evs).tpidrEl0 = fs.tpidrEl0 := by
  simp [FastState.appendTrace, RadixMemAux.withForcedListSpine_eq, FastState.withFields_eq]

private theorem fastSetBrk_tpidr (fs : FastState) (b : BitVec 64) :
    (fastSetBrk fs b).tpidrEl0 = fs.tpidrEl0 := by
  simp [fastSetBrk, RadixMemAux.withForcedBV_eq, FastState.withFields_eq]

private theorem fastSetPhysMemAvail_tpidr (fs : FastState) (p : Nat) :
    (fastSetPhysMemAvail fs p).tpidrEl0 = fs.tpidrEl0 := by
  simp [fastSetPhysMemAvail, RadixMemAux.withForcedNat_eq, FastState.withFields_eq]

private def TpidrEq (t : BitVec 64) (x : FastState) : Prop := x.tpidrEl0 = t

private theorem tpidrEq_refl {fs : FastState} : TpidrEq fs.tpidrEl0 fs := rfl
private theorem tpidrEq_writeReg64 {t : BitVec 64} {s : FastState} {r : Reg} {v : BitVec 64}
    (h : TpidrEq t s) : TpidrEq t (s.writeReg64 r v) := (writeReg64_tpidr s r v).trans h
private theorem tpidrEq_setPC {t : BitVec 64} {s : FastState} {pc : BitVec 64}
    (h : TpidrEq t s) : TpidrEq t (s.setPC pc) := (setPC_tpidr s pc).trans h
private theorem tpidrEq_advancePC {t : BitVec 64} {s : FastState}
    (h : TpidrEq t s) : TpidrEq t s.advancePC := (advancePC_tpidr s).trans h
private theorem tpidrEq_setMem {t : BitVec 64} {s : FastState} {fm : FastMem}
    (h : TpidrEq t s) : TpidrEq t (s.setMem fm) := (setMem_tpidr s fm).trans h
private theorem tpidrEq_setFs {t : BitVec 64} {s : FastState} {ffs : FastFs.FastFs}
    (h : TpidrEq t s) : TpidrEq t (s.setFs ffs) := (setFs_tpidr s ffs).trans h
private theorem tpidrEq_setStatus {t : BitVec 64} {s : FastState} {st : ExecStatus}
    (h : TpidrEq t s) : TpidrEq t (s.setStatus st) := (setStatus_tpidr s st).trans h
private theorem tpidrEq_appendTrace {t : BitVec 64} {s : FastState} {evs : List TraceEvent}
    (h : TpidrEq t s) : TpidrEq t (s.appendTrace evs) := (appendTrace_tpidr s evs).trans h
private theorem tpidrEq_fastSetBrk {t : BitVec 64} {s : FastState} {b : BitVec 64}
    (h : TpidrEq t s) : TpidrEq t (fastSetBrk s b) := (fastSetBrk_tpidr s b).trans h
private theorem tpidrEq_fastSetPhysMemAvail {t : BitVec 64} {s : FastState} {p : Nat}
    (h : TpidrEq t s) : TpidrEq t (fastSetPhysMemAvail s p) := (fastSetPhysMemAvail_tpidr s p).trans h

private def OptTpidrEq (t : BitVec 64) : Option FastState → Prop
  | none => True
  | some fs' => fs'.tpidrEl0 = t

private theorem optTpidrEq_none {t : BitVec 64} : OptTpidrEq t none := trivial

private theorem optTpidrEq_some {t : BitVec 64} {x : FastState} (h : TpidrEq t x) :
    OptTpidrEq t (some x) := h

private theorem optTpidrEq_ite {t : BitVec 64} {c : Prop} [Decidable c] {a b : Option FastState}
    (ha : OptTpidrEq t a) (hb : OptTpidrEq t b) : OptTpidrEq t (if c then a else b) := by
  split <;> assumption

macro "zeta_iota" : tactic =>
  `(tactic| dsimp (config := { zeta := true, beta := true, iota := true, eta := false, proj := false, failIfUnchanged := false }) only)

macro "rw_state_tpidr" : tactic =>
  `(tactic| (repeat (first
      | with_reducible exact tpidrEq_refl
      | with_reducible apply tpidrEq_advancePC
      | with_reducible apply tpidrEq_setPC
      | with_reducible apply tpidrEq_writeReg64
      | with_reducible apply tpidrEq_setMem
      | with_reducible apply tpidrEq_setFs
      | with_reducible apply tpidrEq_setStatus
      | with_reducible apply tpidrEq_appendTrace
      | with_reducible apply tpidrEq_fastSetBrk
      | with_reducible apply tpidrEq_fastSetPhysMemAvail)))

macro "split_opt_ite" : tactic =>
  `(tactic| with_reducible apply optTpidrEq_ite)

macro "prove_optTpidrEq" : tactic =>
  `(tactic| (zeta_iota; repeat (first
      | with_reducible exact optTpidrEq_none
      | ((with_reducible apply optTpidrEq_some); rw_state_tpidr)
      | split_opt_ite)))

section TpidrPreservation

attribute [local irreducible]
  FastState.writeReg64 FastState.setPC FastState.advancePC FastState.setMem
  FastState.setFs FastState.setStatus FastState.appendTrace
  fastSetBrk fastSetPhysMemAvail
  encodeLinuxStat writeFileBytes readCStringFast fastAllocFd fastOpenatPure
  fastCheckOpenFlags fastFdBytes fastFileBytes fastWritePos
  FastMem.writeBytes FastMem.readBytes FastMem.unmapNonFrozen FastMem.mapZero
  FastMem.setPermNonFrozen FastMem.remapRw FastMem.countRw FastMem.canMap
  FastMem.allPerm FastMem.allAnon FastMem.canWrite FastMem.canRead
  FastFs.FastFs.getFd FastFs.FastFs.setFd FastFs.FastFs.setFile FastFs.FastFs.setEntry
  FastState.readReg64 FastState.readReg32
  TraceEvent.ofBytes Arm64.pageAlignUp untaggedAddr
  MAX_RW_COUNT USER_VA_LIMIT MAX_LFS_FILESIZE FS_SAFE_MAX_FILESIZE
  PAGE_SIZE MMAP_MIN_ADDR BRK_GUARD_GAP EFAULT_RET

private theorem fastApplyOpenVerdict_tpidr (fs : FastState) (v : FastOpenVerdict) :
    OptTpidrEq fs.tpidrEl0 (fastApplyOpenVerdict fs v) := by
  cases v with
  | opened _ _ ch => unfold fastApplyOpenVerdict; cases ch <;> prove_optTpidrEq
  | errno _ => unfold fastApplyOpenVerdict; prove_optTpidrEq
  | trap _ => exact optTpidrEq_none

private theorem fastExecFcntl_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecFcntl fs) := by
  unfold fastExecFcntl; zeta_iota
  apply optTpidrEq_ite; · prove_optTpidrEq
  cases fs.fs.getFd ((fs.readReg32 Reg.x0).zeroExtend 64) <;> prove_optTpidrEq

private theorem fastExecOpenat_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecOpenat fs) := by
  unfold fastExecOpenat; zeta_iota
  cases fastCheckOpenFlags (fs.readReg32 Reg.x2)
  · zeta_iota
    cases readCStringFast fs.mem (fs.readReg64 Reg.x1)
    · zeta_iota; exact fastApplyOpenVerdict_tpidr fs _
    · zeta_iota; cases fastAllocFd fs.fs <;> prove_optTpidrEq
    · exact optTpidrEq_none
  · zeta_iota; exact fastApplyOpenVerdict_tpidr fs _

private theorem fastExecClose_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecClose fs) := by
  unfold fastExecClose; zeta_iota
  apply optTpidrEq_ite; · prove_optTpidrEq
  cases fs.fs.getFd ((fs.readReg32 Reg.x0).zeroExtend 64) <;> prove_optTpidrEq

private theorem fastExecRead_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecRead fs) := by
  unfold fastExecRead; zeta_iota
  apply optTpidrEq_ite; · prove_optTpidrEq
  cases fs.fs.getFd ((fs.readReg32 Reg.x0).zeroExtend 64) <;> prove_optTpidrEq

private theorem fastExecWrite_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecWrite fs) := by
  unfold fastExecWrite; zeta_iota
  apply optTpidrEq_ite; · prove_optTpidrEq
  apply optTpidrEq_ite; · prove_optTpidrEq
  cases fs.fs.getFd ((fs.readReg32 Reg.x0).zeroExtend 64) <;> prove_optTpidrEq

private theorem fastExecFstat_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecFstat fs) := by
  unfold fastExecFstat; zeta_iota
  apply optTpidrEq_ite; · prove_optTpidrEq
  cases fs.fs.getFd ((fs.readReg32 Reg.x0).zeroExtend 64) <;> prove_optTpidrEq

private theorem fastExecMremap_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecMremap fs) := optTpidrEq_none

private theorem fastExecMmap_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecMmap fs) := by
  unfold fastExecMmap; prove_optTpidrEq

private theorem fastExecFutex_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecFutex fs) := by
  unfold fastExecFutex; prove_optTpidrEq

private theorem fastExecBrk_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecBrk fs) := by
  unfold fastExecBrk; prove_optTpidrEq

private theorem fastExecMunmap_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecMunmap fs) := by
  unfold fastExecMunmap; prove_optTpidrEq

private theorem fastExecMprotect_tpidr (fs : FastState) :
    OptTpidrEq fs.tpidrEl0 (fastExecMprotect fs) := by
  unfold fastExecMprotect; prove_optTpidrEq

private theorem fastExecSyscallPlaced_tpidrEl0_eq {fs fs' : FastState}
    (heval : fastExecSyscallPlaced fs = some fs') :
    fs'.tpidrEl0 = fs.tpidrEl0 := by
  have hm : OptTpidrEq fs.tpidrEl0 (fastExecSyscallPlaced fs) := by
    unfold fastExecSyscallPlaced; zeta_iota
    repeat (first
      | with_reducible exact optTpidrEq_none
      | with_reducible exact fastExecFcntl_tpidr fs
      | with_reducible exact fastExecOpenat_tpidr fs
      | with_reducible exact fastExecClose_tpidr fs
      | with_reducible exact fastExecRead_tpidr fs
      | with_reducible exact fastExecWrite_tpidr fs
      | with_reducible exact fastExecFstat_tpidr fs
      | with_reducible exact fastExecFutex_tpidr fs
      | with_reducible exact fastExecBrk_tpidr fs
      | with_reducible exact fastExecMunmap_tpidr fs
      | with_reducible exact fastExecMremap_tpidr fs
      | with_reducible exact fastExecMmap_tpidr fs
      | with_reducible exact fastExecMprotect_tpidr fs
      | ((with_reducible apply optTpidrEq_some); rw_state_tpidr)
      | split_opt_ite)
  rwa [heval] at hm

end TpidrPreservation

private theorem detSyscall {s sRaw : Arm64.State} {fs' : FastState}
    (hdet : ∀ s', Arm64.Syscall.standard s s' ↔ s' = sRaw)
    (h : fs'.Agrees sRaw ∧ s.mem.KeepsFrozen sRaw.mem) :
    ∃ sRaw' : Arm64.State,
      (∀ s', Arm64.Syscall.standard s s' ↔ s' = sRaw') ∧
      fs'.Agrees sRaw' ∧ s.mem.KeepsFrozen sRaw'.mem :=
  ⟨sRaw, hdet, h.1, h.2⟩

theorem fastExecSyscallPlaced_agrees
    {fs fs' : FastState} {s : Arm64.State}
    (hag : fs.Agrees s)
    (heval : fastExecSyscallPlaced fs = some fs') :
    ∃ sRaw : Arm64.State,
      (∀ s', Arm64.Syscall.standard s s' ↔ s' = sRaw) ∧
      fs'.Agrees sRaw ∧ s.mem.KeepsFrozen sRaw.mem := by
  unfold fastExecSyscallPlaced at heval
  rw [FastState.readReg64_eq hag Reg.x8] at heval
  dsimp only at heval
  by_cases h25 : (s.readReg64 Reg.x8 == 25#64) = true
  · simp only [h25, ↓reduceIte] at heval
    exact detSyscall (fun _ => syscall_standard_fcntl h25) (fastExecFcntl_sound hag heval)
  · simp only [h25, Bool.false_eq_true, ↓reduceIte] at heval
    by_cases h56 : (s.readReg64 Reg.x8 == 56#64) = true
    · simp only [h56, ↓reduceIte] at heval
      exact detSyscall (fun _ => syscall_standard_openat h56) (fastExecOpenat_sound hag heval)
    · simp only [h56, Bool.false_eq_true, ↓reduceIte] at heval
      by_cases h57 : (s.readReg64 Reg.x8 == 57#64) = true
      · simp only [h57, ↓reduceIte] at heval
        exact detSyscall (fun _ => syscall_standard_close h57) (fastExecClose_sound hag heval)
      · simp only [h57, Bool.false_eq_true, ↓reduceIte] at heval
        by_cases h63 : (s.readReg64 Reg.x8 == 63#64) = true
        · simp only [h63, ↓reduceIte] at heval
          exact detSyscall (fun _ => syscall_standard_read h63) (fastExecRead_sound hag heval)
        · simp only [h63, Bool.false_eq_true, ↓reduceIte] at heval
          by_cases h64 : (s.readReg64 Reg.x8 == 64#64) = true
          · simp only [h64, ↓reduceIte] at heval
            exact detSyscall (fun _ => syscall_standard_write h64) (fastExecWrite_sound hag heval)
          · simp only [h64, Bool.false_eq_true, ↓reduceIte] at heval
            by_cases h80 : (s.readReg64 Reg.x8 == 80#64) = true
            · simp only [h80, ↓reduceIte] at heval
              exact detSyscall (fun _ => syscall_standard_fstat h80) (fastExecFstat_sound hag heval)
            · simp only [h80, Bool.false_eq_true, ↓reduceIte] at heval
              by_cases h93 : (s.readReg64 Reg.x8 == 93#64) = true
              · simp only [h93, Bool.true_or, ↓reduceIte] at heval
                injection heval with heval; subst heval
                exact detSyscall (fun _ => syscall_standard_exit h93) (fastExecExit_sound hag)
              · by_cases h94 : (s.readReg64 Reg.x8 == 94#64) = true
                · have h93f : (s.readReg64 Reg.x8 == 93#64) = false := Bool.eq_false_iff.mpr h93
                  simp only [h93f, h94, Bool.false_or, ↓reduceIte] at heval
                  injection heval with heval; subst heval
                  exact detSyscall (fun _ => syscall_standard_exitGroup h94) (fastExecExit_sound hag)
                · have h934f : ((s.readReg64 Reg.x8 == 93#64) ||
                      (s.readReg64 Reg.x8 == 94#64)) = false := by
                    simp [Bool.eq_false_iff.mpr h93, Bool.eq_false_iff.mpr h94]
                  simp only [h934f, Bool.false_eq_true, ↓reduceIte] at heval
                  by_cases h96 : (s.readReg64 Reg.x8 == 96#64) = true
                  · simp only [h96, ↓reduceIte] at heval
                    injection heval with heval; subst heval
                    exact detSyscall (fun _ => syscall_standard_setTidAddress h96)
                      (fastExecSetTidAddress_sound hag)
                  · simp only [h96, Bool.false_eq_true, ↓reduceIte] at heval
                    by_cases h98 : (s.readReg64 Reg.x8 == 98#64) = true
                    · simp only [h98, ↓reduceIte] at heval
                      exact detSyscall (fun _ => syscall_standard_futex h98)
                        (fastExecFutex_sound hag heval)
                    · simp only [h98, Bool.false_eq_true, ↓reduceIte] at heval
                      by_cases h172 : (s.readReg64 Reg.x8 == 172#64) = true
                      · simp only [h172, Bool.true_or, ↓reduceIte] at heval
                        injection heval with heval; subst heval
                        exact detSyscall (fun _ => syscall_standard_getpid h172)
                          (fastExecGetpid_sound hag)
                      · by_cases h178 : (s.readReg64 Reg.x8 == 178#64) = true
                        · have h172f : (s.readReg64 Reg.x8 == 172#64) = false :=
                            Bool.eq_false_iff.mpr h172
                          simp only [h172f, h178, Bool.false_or, ↓reduceIte] at heval
                          injection heval with heval; subst heval
                          exact detSyscall (fun _ => syscall_standard_gettid h178)
                            (fastExecGetpid_sound hag)
                        · have h1728f : ((s.readReg64 Reg.x8 == 172#64) ||
                              (s.readReg64 Reg.x8 == 178#64)) = false := by
                            simp [Bool.eq_false_iff.mpr h172, Bool.eq_false_iff.mpr h178]
                          simp only [h1728f, Bool.false_eq_true, ↓reduceIte] at heval
                          by_cases h214 : (s.readReg64 Reg.x8 == 214#64) = true
                          · simp only [h214, ↓reduceIte] at heval
                            exact detSyscall (fun _ => syscall_standard_brk h214)
                              (fastExecBrk_sound hag heval)
                          · simp only [h214, Bool.false_eq_true, ↓reduceIte] at heval
                            by_cases h215 : (s.readReg64 Reg.x8 == 215#64) = true
                            · simp only [h215, ↓reduceIte] at heval
                              exact detSyscall (fun _ => syscall_standard_munmap h215)
                                (fastExecMunmap_sound hag heval)
                            · simp only [h215, Bool.false_eq_true, ↓reduceIte] at heval
                              by_cases h216 : (s.readReg64 Reg.x8 == 216#64) = true
                              · simp only [h216, ↓reduceIte] at heval
                                obtain ⟨sRaw, hdet, hag', hkf⟩ := fastExecMremap_sound hag heval
                                exact ⟨sRaw, fun s' => (syscall_standard_mremap h216).trans (hdet s'),
                                  hag', hkf⟩
                              · simp only [h216, Bool.false_eq_true, ↓reduceIte] at heval
                                by_cases h222 : (s.readReg64 Reg.x8 == 222#64) = true
                                · simp only [h222, ↓reduceIte] at heval
                                  obtain ⟨sRaw, hdet, hag', hkf⟩ := fastExecMmap_sound hag heval
                                  exact ⟨sRaw, fun s' => (syscall_standard_mmap h222).trans (hdet s'),
                                    hag', hkf⟩
                                · simp only [h222, Bool.false_eq_true, ↓reduceIte] at heval
                                  by_cases h226 : (s.readReg64 Reg.x8 == 226#64) = true
                                  · simp only [h226, ↓reduceIte] at heval
                                    exact detSyscall (fun _ => syscall_standard_mprotect h226)
                                      (fastExecMprotect_sound hag heval)
                                  · simp only [h226, Bool.false_eq_true, ↓reduceIte] at heval
                                    nomatch heval

theorem fastExecSyscallPlaced_sound
    {prog : Arm64.Program} (hsvc : prog.svc = Arm64.Syscall.standard)
    {fs fs' : FastState} {s : Arm64.State}
    (hag : fs.Agrees s)
    (heval : fastExecSyscallPlaced fs = some fs') :
    ∃ s' : Arm64.State,
      FastEvalScalar.InstStepDet prog (.system false 0#16) s s' ∧
      fs'.Agrees s' ∧
      s.mem.KeepsFrozen s'.mem := by
  obtain ⟨sRaw, hdet, hag', hkf⟩ := fastExecSyscallPlaced_agrees hag heval
  obtain ⟨hag_w, hkf_w⟩ := wrapSvcState_agrees_of_agrees hag hag' hkf
    (fastExecSyscallPlaced_tpidrEl0_eq heval)
  refine ⟨wrapSvcState s sRaw, FastEvalScalar.InstStepDet.of_svc_det ?_, hag_w, hkf_w⟩
  intro s''
  rw [hsvc]
  exact FastEvalScalar.evalSvcRel_iff_of_det hdet s''

theorem fastEvalInstPlaced_sound : EvalSoundPlaced PlacedExecCore.fastEvalInstPlaced := by
  intro prog hsvc inst fs fs' s hag heval
  unfold PlacedExecCore.fastEvalInstPlaced at heval
  split at heval
  · exact fastExecSyscallPlaced_sound hsvc hag heval
  · rename_i sz acq rn rt
    have hag' : fs'.Agrees (execInstPure (.ldxr sz acq rn rt) s) :=
      fastExecLdxr_sound hag heval
    have heval' : FastEval.fastEvalInst (.ldarStlr sz true rn rt) fs = some fs' := heval
    have hag_ldar : fs'.Agrees (execInstPure (.ldarStlr sz true rn rt) s) :=
      FastEvalScalar.fastExecLdarStlr_sound hag heval
    have hkf := fastEvalInst_keepsFrozen hag hag_ldar heval'
    exact ⟨execInstPure (.ldxr sz acq rn rt) s, FastEvalScalar.InstStepDet.of_pure (by nofun),
      hag', by simpa only [execInstPure, ↓reduceIte] using hkf⟩
  · rename_i sz rel rs rn rt
    have hag' : fs'.Agrees (execInstPure (.stxr sz rel rs rn rt) s) :=
      fastExecStxr_sound hag heval
    exact ⟨execInstPure (.stxr sz rel rs rn rt) s, FastEvalScalar.InstStepDet.of_pure (by nofun),
      hag', fastExecStxr_keepsFrozen hag hag' heval⟩
  · rename_i crm op2
    injection heval with heval; subst heval
    have hag' : fs.advancePC.Agrees (execInstPure (.barrier crm op2) s) :=
      fastExecBarrier_sound hag crm op2
    have hmem : fs.advancePC.mem = fs.mem := by
      rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
      simp only [FastState.advancePC, FastState.setPC]; split <;> rfl
    exact ⟨execInstPure (.barrier crm op2) s, FastEvalScalar.InstStepDet.of_pure (by nofun),
      hag', keepsFrozen_of_fastMem_eq hag hag' hmem⟩
  · obtain ⟨s', hstep, hag'⟩ := FastEval.fastEvalInst_sound hsvc hag heval
    exact ⟨s', hstep, hag', fastEvalInst_keepsFrozen hag hag' heval⟩

end Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced
