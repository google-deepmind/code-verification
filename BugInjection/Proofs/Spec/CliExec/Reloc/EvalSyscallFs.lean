/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls.Fs.Fcntl
public import Arm64.Trusted.Syscalls.Fs.Open
public import Arm64.Trusted.Syscalls.Fs.Stat
public import Arm64.Trusted.Syscalls.Kernel.Sys
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux

import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallRead

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallFs

open Arm64 (State Mem Reg USER_VA_LIMIT EBADF EINVAL EFAULT_RET F_GETFD_W32 F_SETFD_W32
  FUTEX_WAKE FUTEX_PRIVATE_FLAG encodeLinuxStat withOpenFd
  execFcntl execClose execFstat execFutex)
open Symbolic.BugInjection.Proofs.CliExec.FastFs (FastFs)
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls (fastExecFcntl fastExecClose
  fastExecFstat fastExecFutex)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (BASE_VA_LIMIT RelocState getGprTag
  setGprTag clearMemTagsLoop RelocAgrees)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (fmToMemory fmToMemory_agrees
  CellsHavePerm TagsBounded regTagBounded_concrete tagsBounded_setGprTag
  tagsBounded_clearMemTagsLoop readReg64_concrete readReg32_concrete relocAgrees_advancePC
  relocAgrees_writeX0_concrete relocAgrees_setFs perm_eq_of_cellAgrees cellAgrees_of_all_dead)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf (allPerm_eq_of_range
  cellsHavePerm_writeBytes canWrite_base_of_fast relocAgrees_writeBytes_base)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed (keepsFrozen_refl_mem
  writeReg64_mem advancePC_mem setMem_mem)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallRead (setFs_mem
  readReg64_advancePC_writeX0 reloc_errno_ret)

public section

/-- `SYS_fcntl` (`25`) evaluator on `RelocState`. -/
@[expose] def relocExecFcntl (st : RelocState) : Option RelocState :=
  if getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x1 != .concrete ||
      getGprTag st.rm Reg.x2 != .concrete then
    none
  else
    match fastExecFcntl st.fs with
    | none => none
    | some fs' => some { fs := fs', rm := setGprTag st.rm Reg.x0 .concrete }

/-- `SYS_close` (`57`) evaluator on `RelocState`. -/
@[expose] def relocExecClose (st : RelocState) : Option RelocState :=
  if getGprTag st.rm Reg.x0 != .concrete then none
  else
    match fastExecClose st.fs with
    | none => none
    | some fs' => some { fs := fs', rm := setGprTag st.rm Reg.x0 .concrete }

/-- `SYS_fstat` (`80`) evaluator on `RelocState`. -/
@[expose] def relocExecFstat (st : RelocState) : Option RelocState :=
  if getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x1 != .concrete then
    none
  else
    let statbuf := st.fs.readReg64 Reg.x1
    if !decide (statbuf.toNat + 128 ≤ BASE_VA_LIMIT) then none
    else
      match fastExecFstat st.fs with
      | none => none
      | some fs' =>
        let ret := fs'.readReg64 Reg.x0
        if ret == EFAULT_RET && !st.rm.regions.all (!·.live) then none
        else
          let mt' := if ret == 0#64 then clearMemTagsLoop st.rm.memTags statbuf 128
            else st.rm.memTags
          some { fs := fs', rm := setGprTag { st.rm with memTags := mt' } Reg.x0 .concrete }

/-- `SYS_futex` (`98`, `FUTEX_WAKE` / `FUTEX_WAKE_PRIVATE`) evaluator on `RelocState`. -/
@[expose] def relocExecFutex (st : RelocState) : Option RelocState :=
  if getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x1 != .concrete then
    none
  else
    let uaddr := st.fs.readReg64 Reg.x0
    if !decide (uaddr.toNat + 4 ≤ BASE_VA_LIMIT) then none
    else
      match fastExecFutex st.fs with
      | none => none
      | some fs' =>
        if fs'.readReg64 Reg.x0 == EFAULT_RET && !st.rm.regions.all (!·.live) then none
        else some { fs := fs', rm := setGprTag st.rm Reg.x0 .concrete }

/-- Soundness of `relocExecFcntl` against `Arm64.execFcntl`. -/
theorem relocExecFcntl_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecFcntl st = some st') :
    RelocAgrees st' env (execFcntl s) ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
      s.mem.KeepsFrozen (execFcntl s).mem ∧
      (execFcntl s).sigMask = s.sigMask ∧ (execFcntl s).sigPending = s.sigPending ∧
      (execFcntl s).sigActions = s.sigActions := by
  unfold relocExecFcntl at heval
  by_cases htags : (getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x1 != .concrete ||
      getGprTag st.rm Reg.x2 != .concrete) = true
  · simp only [htags, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr htags, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.rm Reg.x0 <;> simp [h] at htags ⊢
  have hx1c : getGprTag st.rm Reg.x1 = .concrete := by
    cases h : getGprTag st.rm Reg.x1 <;> simp [h] at htags ⊢
  have hx2c : getGprTag st.rm Reg.x2 = .concrete := by
    cases h : getGprTag st.rm Reg.x2 <;> simp [h] at htags ⊢
  have rx0 := readReg32_concrete hag hx0c
  have rx1 := readReg32_concrete hag hx1c
  have rx2 := readReg64_concrete hag hx2c
  unfold fastExecFcntl at heval; dsimp only at heval
  unfold execFcntl withOpenFd; dsimp only; rw [rx0, rx1, rx2]
  by_cases hneg : (st.fs.readReg32 Reg.x0).slt 0#32 = true
  · simp only [hneg, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact reloc_errno_ret hag hclean htb (-EBADF)
  simp only [Bool.eq_false_iff.mpr hneg, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  rw [← FastFs.getFd_eq hag.fs]
  cases hfd : st.fs.fs.getFd ((st.fs.readReg32 Reg.x0).zeroExtend 64) with
  | none =>
    rw [hfd] at heval; dsimp only at heval ⊢
    by_cases hlt3 : ((st.fs.readReg32 Reg.x0).zeroExtend 64 < 3#64)
    · simp only [hlt3, ↓reduceIte] at heval; nomatch heval
    · simp only [hlt3, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
      exact reloc_errno_ret hag hclean htb (-EBADF)
  | some desc =>
    rw [hfd] at heval; dsimp only at heval ⊢
    by_cases hkind : (!(desc.kind == .localFile || desc.kind == .localDir)) = true
    · simp only [hkind, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hkind, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hget : (st.fs.readReg32 Reg.x1 == F_GETFD_W32) = true
    · simp only [hget, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
      exact reloc_errno_ret hag hclean htb (if desc.cloexec then 1#64 else 0#64)
    simp only [Bool.eq_false_iff.mpr hget, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hset : (st.fs.readReg32 Reg.x1 == F_SETFD_W32) = true
    · simp only [hset, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
      have hfs_ag := FastFs.setFd_agrees hag.fs ((st.fs.readReg32 Reg.x0).zeroExtend 64)
        (some { desc with cloexec := (st.fs.readReg64 Reg.x2 &&& 1#64) != 0#64 })
      have hclean' : CellsHavePerm
          (((st.fs.setFs (st.fs.fs.setFd ((st.fs.readReg32 Reg.x0).zeroExtend 64)
            (some { desc with cloexec := (st.fs.readReg64 Reg.x2 &&& 1#64) != 0#64 }))).writeReg64
            Reg.x0 0#64).advancePC).mem := by
        rw [advancePC_mem, writeReg64_mem, setFs_mem]; exact hclean
      have hres := relocAgrees_advancePC
        (relocAgrees_writeX0_concrete (relocAgrees_setFs hag hfs_ag) 0#64)
      dsimp only at hres
      exact ⟨hres, hclean', tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _),
        keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hset, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval

/-- Soundness of `relocExecClose` against `Arm64.execClose`. -/
theorem relocExecClose_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecClose st = some st') :
    RelocAgrees st' env (execClose s) ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
      s.mem.KeepsFrozen (execClose s).mem ∧
      (execClose s).sigMask = s.sigMask ∧ (execClose s).sigPending = s.sigPending ∧
      (execClose s).sigActions = s.sigActions := by
  unfold relocExecClose at heval
  by_cases hx0 : (getGprTag st.rm Reg.x0 != .concrete) = true
  · simp only [hx0, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hx0, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.rm Reg.x0 <;> simp [h] at hx0 ⊢
  have rx0 := readReg32_concrete hag hx0c
  unfold fastExecClose at heval; dsimp only at heval
  unfold execClose withOpenFd; dsimp only; rw [rx0]
  by_cases hneg : (st.fs.readReg32 Reg.x0).slt 0#32 = true
  · simp only [hneg, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
    exact reloc_errno_ret hag hclean htb (-EBADF)
  simp only [Bool.eq_false_iff.mpr hneg, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  rw [← FastFs.getFd_eq hag.fs]
  cases hfd : st.fs.fs.getFd ((st.fs.readReg32 Reg.x0).zeroExtend 64) with
  | none =>
    rw [hfd] at heval; dsimp only at heval ⊢
    by_cases hlt3 : ((st.fs.readReg32 Reg.x0).zeroExtend 64 < 3#64)
    · simp only [hlt3, ↓reduceIte] at heval; nomatch heval
    · simp only [hlt3, ↓reduceIte, Option.some.injEq] at heval ⊢; subst heval
      exact reloc_errno_ret hag hclean htb (-EBADF)
  | some desc =>
    rw [hfd] at heval; dsimp only at heval ⊢
    by_cases hkind : (desc.kind != .localFile && desc.kind != .localDir) = true
    · simp only [hkind, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hkind, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at heval ⊢
    subst heval
    have hfs_ag := FastFs.setFd_agrees hag.fs ((st.fs.readReg32 Reg.x0).zeroExtend 64) none
    have hclean' : CellsHavePerm
        (((st.fs.setFs (st.fs.fs.setFd ((st.fs.readReg32 Reg.x0).zeroExtend 64) none)).writeReg64
          Reg.x0 0#64).advancePC).mem := by
      rw [advancePC_mem, writeReg64_mem, setFs_mem]; exact hclean
    have hres := relocAgrees_advancePC
      (relocAgrees_writeX0_concrete (relocAgrees_setFs hag hfs_ag) 0#64)
    dsimp only at hres
    exact ⟨hres, hclean', tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _),
      keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩

private theorem encodeLinuxStat_length (e : Arm64.FsEntry) : (encodeLinuxStat e).length = 128 := by
  cases e <;> rfl

/-- Soundness of `relocExecFstat` against `Arm64.execFstat`. -/
theorem relocExecFstat_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecFstat st = some st') :
    RelocAgrees st' env (execFstat s) ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
      s.mem.KeepsFrozen (execFstat s).mem ∧
      (execFstat s).sigMask = s.sigMask ∧ (execFstat s).sigPending = s.sigPending ∧
      (execFstat s).sigActions = s.sigActions := by
  unfold relocExecFstat at heval; dsimp only at heval
  by_cases htags : (getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x1 != .concrete) = true
  · simp only [htags, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr htags, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.rm Reg.x0 <;> simp [h] at htags ⊢
  have hx1c : getGprTag st.rm Reg.x1 = .concrete := by
    cases h : getGprTag st.rm Reg.x1 <;> simp [h] at htags ⊢
  have rx0 := readReg32_concrete hag hx0c
  have rx1 := readReg64_concrete hag hx1c
  by_cases hlim : (!decide ((st.fs.readReg64 Reg.x1).toNat + 128 ≤ BASE_VA_LIMIT)) = true
  · simp only [hlim, ↓reduceIte] at heval; nomatch heval
  have hbase_lim : (st.fs.readReg64 Reg.x1).toNat + 128 ≤ BASE_VA_LIMIT :=
    Classical.byContradiction fun h => hlim (by simp [h])
  have hbase_lt64 : BASE_VA_LIMIT < 2 ^ 64 := by decide
  have hwrap : (st.fs.readReg64 Reg.x1).toNat + 128 ≤ 2 ^ 64 := by omega
  simp only [Bool.eq_false_iff.mpr hlim, Bool.false_eq_true, ↓reduceIte] at heval
  unfold fastExecFstat at heval; dsimp only at heval
  unfold execFstat withOpenFd; dsimp only; rw [rx0, rx1]
  by_cases hneg : (st.fs.readReg32 Reg.x0).slt 0#32 = true
  · simp only [hneg, ↓reduceIte] at heval ⊢
    rw [readReg64_advancePC_writeX0] at heval
    simp only [show (-EBADF == EFAULT_RET) = false from by decide,
      show (-EBADF == 0#64) = false from by decide, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Option.some.injEq] at heval; subst heval
    exact reloc_errno_ret hag hclean htb (-EBADF)
  simp only [Bool.eq_false_iff.mpr hneg, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  rw [← FastFs.getFd_eq hag.fs]
  cases hfd : st.fs.fs.getFd ((st.fs.readReg32 Reg.x0).zeroExtend 64) with
  | none =>
    rw [hfd] at heval; dsimp only at heval ⊢
    by_cases hlt3 : ((st.fs.readReg32 Reg.x0).zeroExtend 64 < 3#64)
    · simp only [hlt3, ↓reduceIte] at heval; nomatch heval
    · simp only [hlt3, ↓reduceIte] at heval ⊢
      rw [readReg64_advancePC_writeX0] at heval
      simp only [show (-EBADF == EFAULT_RET) = false from by decide,
        show (-EBADF == 0#64) = false from by decide, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at heval; subst heval
      exact reloc_errno_ret hag hclean htb (-EBADF)
  | some desc =>
    rw [hfd] at heval; dsimp only at heval ⊢
    by_cases hkind : (desc.kind != .localFile && desc.kind != .localDir) = true
    · simp only [hkind, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hkind, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [← FastFs.files_eq hag.fs desc.path]
    by_cases hcw : (!st.fs.mem.canWrite (st.fs.readReg64 Reg.x1) 128) = true
    · simp only [hcw, ↓reduceIte] at heval
      rw [readReg64_advancePC_writeX0] at heval
      by_cases hdead : st.rm.regions.all (!·.live) = true
      · simp only [hdead, beq_self_eq_true, Bool.not_true, Bool.and_false,
          show (EFAULT_RET == 0#64) = false from by decide, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at heval; subst heval
        have hperm : ∀ a, (fmToMemory st.fs.mem).perm a = s.mem.perm a := fun a =>
          (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hag hdead a)).1
        have hcw_s : (!s.mem.canWrite (st.fs.readReg64 Reg.x1) 128) = true := by
          unfold Mem.canWrite
          rw [← allPerm_eq_of_range (fun k _ => hperm _)]
          change (!(fmToMemory st.fs.mem).canWrite (st.fs.readReg64 Reg.x1) 128) = true
          rw [← FastMem.canWrite_eq (fmToMemory_agrees st.fs.mem)]; exact hcw
        simp only [hcw_s, ↓reduceIte]
        exact reloc_errno_ret hag hclean htb EFAULT_RET
      · simp only [Bool.eq_false_iff.mpr hdead, beq_self_eq_true, Bool.not_false, Bool.and_true,
          ↓reduceIte] at heval; nomatch heval
    have hcw_t : st.fs.mem.canWrite (st.fs.readReg64 Reg.x1) 128 = true := by
      cases h : st.fs.mem.canWrite (st.fs.readReg64 Reg.x1) 128 <;> simp [h] at hcw ⊢
    simp only [Bool.eq_false_iff.mpr hcw, Bool.false_eq_true, ↓reduceIte] at heval
    rw [readReg64_advancePC_writeX0] at heval
    simp only [show (0#64 == EFAULT_RET) = false from by decide, beq_self_eq_true,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
    subst heval
    set entry := if desc.kind == .localDir then Arm64.FsEntry.dir
      else (st.fs.fs.files desc.path).getD (.file [])
    have hlen : (encodeLinuxStat entry).length = 128 := encodeLinuxStat_length entry
    obtain ⟨hcw_s, hmem_upd, hkf⟩ := relocAgrees_writeBytes_base hag (bs := encodeLinuxStat entry)
      (by rw [hlen]; exact hbase_lim) (by rw [hlen]; exact hcw_t)
    rw [hlen] at hcw_s hmem_upd
    simp only [hcw_s, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hres := relocAgrees_advancePC (relocAgrees_writeX0_concrete hmem_upd 0#64)
    dsimp only at hres
    have hclean' : CellsHavePerm
        (((st.fs.setMem (st.fs.mem.writeBytes (st.fs.readReg64 Reg.x1) (encodeLinuxStat entry))).writeReg64
          Reg.x0 0#64).advancePC).mem := by
      rw [advancePC_mem, writeReg64_mem, setMem_mem]
      exact cellsHavePerm_writeBytes hclean (by rw [hlen]; exact hwrap) (by rw [hlen]; exact hcw_t)
    have htb' := tagsBounded_setGprTag (tagsBounded_clearMemTagsLoop htb hwrap) Reg.x0
      (regTagBounded_concrete _)
    exact ⟨hres, hclean', htb', hkf, rfl, rfl, rfl⟩

/-- Soundness of `relocExecFutex` against `Arm64.execFutex`. -/
theorem relocExecFutex_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecFutex st = some st') :
    RelocAgrees st' env (execFutex s) ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
      s.mem.KeepsFrozen (execFutex s).mem ∧
      (execFutex s).sigMask = s.sigMask ∧ (execFutex s).sigPending = s.sigPending ∧
      (execFutex s).sigActions = s.sigActions := by
  unfold relocExecFutex at heval; dsimp only at heval
  by_cases htags : (getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x1 != .concrete) = true
  · simp only [htags, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr htags, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.rm Reg.x0 <;> simp [h] at htags ⊢
  have hx1c : getGprTag st.rm Reg.x1 = .concrete := by
    cases h : getGprTag st.rm Reg.x1 <;> simp [h] at htags ⊢
  have rx0 := readReg64_concrete hag hx0c
  have rx1 := readReg32_concrete hag hx1c
  by_cases hlim : (!decide ((st.fs.readReg64 Reg.x0).toNat + 4 ≤ BASE_VA_LIMIT)) = true
  · simp only [hlim, ↓reduceIte] at heval; nomatch heval
  have hbase_lim : (st.fs.readReg64 Reg.x0).toNat + 4 ≤ BASE_VA_LIMIT :=
    Classical.byContradiction fun h => hlim (by simp [h])
  have hbase_le : BASE_VA_LIMIT ≤ USER_VA_LIMIT := by decide
  have hva_ok : (!decide ((st.fs.readReg64 Reg.x0).toNat + 4 ≤ USER_VA_LIMIT)) = false := by
    simp [decide_eq_true (by omega : (st.fs.readReg64 Reg.x0).toNat + 4 ≤ USER_VA_LIMIT)]
  simp only [Bool.eq_false_iff.mpr hlim, Bool.false_eq_true, ↓reduceIte] at heval
  unfold fastExecFutex at heval; dsimp only at heval
  unfold execFutex; dsimp only; rw [rx0, rx1]
  by_cases hop : (((st.fs.readReg32 Reg.x1) &&& 0xffffff7f#32) != FUTEX_WAKE) = true
  · simp only [hop, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hop, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hal : ((st.fs.readReg64 Reg.x0).toNat % 4 != 0) = true
  · simp only [hal, ↓reduceIte] at heval ⊢
    rw [readReg64_advancePC_writeX0] at heval
    simp only [show (-EINVAL == EFAULT_RET) = false from by decide, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval; subst heval
    exact reloc_errno_ret hag hclean htb (-EINVAL)
  simp only [Bool.eq_false_iff.mpr hal, hva_ok, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  by_cases hok : (((st.fs.readReg32 Reg.x1 &&& FUTEX_PRIVATE_FLAG) != 0#32) ||
      st.fs.mem.canWrite (st.fs.readReg64 Reg.x0) 4) = true
  · simp only [hok, ↓reduceIte] at heval
    rw [readReg64_advancePC_writeX0] at heval
    simp only [show (0#64 == EFAULT_RET) = false from by decide, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval; subst heval
    have hok_s : (((st.fs.readReg32 Reg.x1 &&& FUTEX_PRIVATE_FLAG) != 0#32) ||
        s.mem.canWrite (st.fs.readReg64 Reg.x0) 4) = true := by
      rw [Bool.or_eq_true] at hok ⊢
      rcases hok with hp | hcw
      · exact Or.inl hp
      · exact Or.inr (canWrite_base_of_fast hag hbase_lim hcw).1
    simp only [hok_s, ↓reduceIte]
    exact reloc_errno_ret hag hclean htb 0#64
  simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hr4 : (!st.fs.mem.allPerm (·.r) (st.fs.readReg64 Reg.x0) 4) = true
  · simp only [hr4, ↓reduceIte] at heval
    rw [readReg64_advancePC_writeX0] at heval
    by_cases hdead : st.rm.regions.all (!·.live) = true
    · simp only [hdead, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq] at heval; subst heval
      have hperm : ∀ a, (fmToMemory st.fs.mem).perm a = s.mem.perm a := fun a =>
        (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hag hdead a)).1
      have hcw_eq : st.fs.mem.canWrite (st.fs.readReg64 Reg.x0) 4 =
          s.mem.canWrite (st.fs.readReg64 Reg.x0) 4 := by
        rw [FastMem.canWrite_eq (fmToMemory_agrees st.fs.mem)]
        exact allPerm_eq_of_range (fun k _ => hperm _)
      have hr4_s : (!s.mem.allPerm (·.r) (st.fs.readReg64 Reg.x0) 4) = true := by
        rw [← allPerm_eq_of_range (fun k _ => hperm _),
          ← FastMem.allPerm_eq (fmToMemory_agrees st.fs.mem)]
        exact hr4
      rw [← hcw_eq]
      simp only [Bool.eq_false_iff.mpr hok, hr4_s, Bool.false_eq_true, ↓reduceIte]
      exact reloc_errno_ret hag hclean htb EFAULT_RET
    · simp only [Bool.eq_false_iff.mpr hdead, beq_self_eq_true, Bool.not_false, Bool.and_true,
        ↓reduceIte] at heval; nomatch heval
  · simp only [Bool.eq_false_iff.mpr hr4, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallFs
