/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls.Fs.ReadWrite
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallRead

import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallWrite

open Arm64 (State Mem Reg USER_VA_LIMIT MAX_RW_COUNT MAX_LFS_FILESIZE FS_SAFE_MAX_FILESIZE
  EBADF EINVAL EFAULT_RET OutputStream TraceEvent writeFileBytes execWrite)
open Symbolic.BugInjection.Proofs.CliExec.FastFs (FastFs)
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls (fastExecWrite fastFileBytes
  fastFileBytes_eq fastWritePos fastWritePos_eq)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (RelocState getGprTag setGprTag
  allConcreteMemTags RelocAgrees)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (fmToMemory fmToMemory_agrees
  CellsHavePerm TagsBounded regTagBounded_concrete tagsBounded_setGprTag readReg64_concrete
  readReg32_concrete relocAgrees_advancePC relocAgrees_writeX0_concrete relocAgrees_setFs
  relocAgrees_appendTrace perm_eq_of_cellAgrees cellAgrees_of_all_dead)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf (allPerm_eq_of_range
  allMetaReadable_eq_of_range)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed (keepsFrozen_refl_mem
  writeReg64_mem advancePC_mem)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallRead (checkRelocBuf setFs_mem
  appendTrace_mem readReg64_advancePC_writeX0 checkRelocBuf_va_ok checkRelocBuf_read
  checkRelocBuf_all_dead reloc_errno_ret)

public section

/-- `SYS_write` (`64`) evaluator on `RelocState`. -/
@[expose] def relocExecWrite (st : RelocState) : Option RelocState :=
  if getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x2 != .concrete then
    none
  else
    let buf := st.fs.readReg64 Reg.x1
    let count := (st.fs.readReg64 Reg.x2).toNat
    let count' := min count MAX_RW_COUNT
    if !checkRelocBuf st.rm buf count || !allConcreteMemTags st.rm.memTags buf count' then
      none
    else
      match fastExecWrite st.fs with
      | none => none
      | some fs' =>
        if fs'.readReg64 Reg.x0 == EFAULT_RET && !st.rm.regions.all (!·.live) then none
        else
          some { fs := fs', rm := setGprTag st.rm Reg.x0 .concrete }

/-- Soundness of `relocExecWrite` against `Arm64.execWrite`. -/
theorem relocExecWrite_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecWrite st = some st') :
    RelocAgrees st' env (execWrite s) ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
      s.mem.KeepsFrozen (execWrite s).mem ∧
      (execWrite s).sigMask = s.sigMask ∧ (execWrite s).sigPending = s.sigPending ∧
      (execWrite s).sigActions = s.sigActions := by
  unfold relocExecWrite at heval; dsimp only at heval
  by_cases htags : (getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x2 != .concrete) = true
  · simp only [htags, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr htags, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.rm Reg.x0 <;> simp [h] at htags ⊢
  have hx2c : getGprTag st.rm Reg.x2 = .concrete := by
    cases h : getGprTag st.rm Reg.x2 <;> simp [h] at htags ⊢
  have rx0 := readReg32_concrete hag hx0c
  have rx2 := readReg64_concrete hag hx2c
  unfold fastExecWrite at heval; dsimp only at heval
  unfold execWrite; dsimp only; rw [rx0, rx2]
  set count' := min (st.fs.readReg64 Reg.x2).toNat MAX_RW_COUNT
  by_cases hchk : (!checkRelocBuf st.rm (st.fs.readReg64 Reg.x1) (st.fs.readReg64 Reg.x2).toNat ||
      !allConcreteMemTags st.rm.memTags (st.fs.readReg64 Reg.x1) count') = true
  · simp only [hchk, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hchk, Bool.false_eq_true, ↓reduceIte] at heval
  have hchk_t : checkRelocBuf st.rm (st.fs.readReg64 Reg.x1) (st.fs.readReg64 Reg.x2).toNat = true := by
    cases h : checkRelocBuf st.rm (st.fs.readReg64 Reg.x1) (st.fs.readReg64 Reg.x2).toNat <;> simp [h] at hchk ⊢
  have hconc : allConcreteMemTags st.rm.memTags (st.fs.readReg64 Reg.x1) count' = true := by
    cases h : allConcreteMemTags st.rm.memTags (st.fs.readReg64 Reg.x1) count' <;> simp [h] at hchk ⊢
  have hva := checkRelocBuf_va_ok hag hchk_t
  have hnot_va_f : decide ((st.fs.readReg64 Reg.x1).toNat + (st.fs.readReg64 Reg.x2).toNat > USER_VA_LIMIT) = false :=
    decide_eq_false (by omega)
  have hnot_va_s : decide ((s.readReg64 Reg.x1).toNat + (st.fs.readReg64 Reg.x2).toNat > USER_VA_LIMIT) = false :=
    decide_eq_false (by omega)
  have hne_cnt_ef : (BitVec.ofNat 64 count' == EFAULT_RET) = false := by
    apply beq_false_of_ne; intro h
    have h1 := congrArg BitVec.toNat h
    have hmax : MAX_RW_COUNT = 0x7ffff000 := rfl
    have hle : count' ≤ MAX_RW_COUNT := Nat.min_le_right _ _
    have hef : EFAULT_RET.toNat = 2 ^ 64 - 14 := by decide
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hef] at h1; omega
  have herr_ok : ∀ (err : BitVec 64), (err == EFAULT_RET) = false →
      (if ((st.fs.writeReg64 Reg.x0 err).advancePC).readReg64 Reg.x0 == EFAULT_RET &&
          !st.rm.regions.all (!·.live) then none
       else some ({ fs := (st.fs.writeReg64 Reg.x0 err).advancePC
                    rm := setGprTag st.rm Reg.x0 .concrete } : RelocState)) =
      some ({ fs := (st.fs.writeReg64 Reg.x0 err).advancePC
              rm := setGprTag st.rm Reg.x0 .concrete } : RelocState) := fun err hne => by
    rw [readReg64_advancePC_writeX0, hne]; rfl
  by_cases hneg : (st.fs.readReg32 Reg.x0).slt 0#32 = true
  · simp only [hneg, ↓reduceIte] at heval ⊢
    rw [herr_ok (-EBADF) (by decide)] at heval; injection heval with hst; subst hst
    exact reloc_errno_ret hag hclean htb (-EBADF)
  simp only [Bool.eq_false_iff.mpr hneg, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  set fd32 := (st.fs.readReg32 Reg.x0).zeroExtend 64
  by_cases hstd : (fd32 == 1#64 || fd32 == 2#64) = true
  · simp only [hstd, hnot_va_f, hnot_va_s, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hc0 : (st.fs.readReg64 Reg.x2 == 0#64) = true
    · simp only [hc0, ↓reduceIte] at heval ⊢
      rw [herr_ok 0#64 (by decide)] at heval; injection heval with hst; subst hst
      exact reloc_errno_ret hag hclean htb 0#64
    simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hcr : st.fs.mem.canRead (st.fs.readReg64 Reg.x1) count' = true
    · simp only [hcr, ↓reduceIte] at heval
      obtain ⟨hcr_s, hrb⟩ := checkRelocBuf_read (n := count') hag (Nat.min_le_left _ _) hchk_t hcr hconc
      simp only [hcr_s, ↓reduceIte]
      rw [readReg64_advancePC_writeX0, hne_cnt_ef] at heval
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      rw [← hrb]
      have hclean' : CellsHavePerm
          (((st.fs.appendTrace (TraceEvent.ofBytes (OutputStream.ofFd fd32)
            (st.fs.mem.readBytes (st.fs.readReg64 Reg.x1) count'))).writeReg64
            Reg.x0 (BitVec.ofNat 64 count')).advancePC).mem := by
        rw [advancePC_mem, writeReg64_mem, appendTrace_mem]; exact hclean
      have hres := relocAgrees_advancePC
        (relocAgrees_writeX0_concrete
          (relocAgrees_appendTrace hag
            (TraceEvent.ofBytes (OutputStream.ofFd fd32)
              (st.fs.mem.readBytes (st.fs.readReg64 Reg.x1) count')))
          (BitVec.ofNat 64 count'))
      dsimp only at hres
      exact ⟨hres, hclean', tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _),
        keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hcr, Bool.false_eq_true, ↓reduceIte] at heval
      by_cases hr1 : (!st.fs.mem.allPerm (·.r) (st.fs.readReg64 Reg.x1) 1) = true
      · simp only [hr1, ↓reduceIte] at heval
        rw [readReg64_advancePC_writeX0] at heval
        by_cases hdead : st.rm.regions.all (!·.live) = true
        · simp only [hdead, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq] at heval; subst heval
          obtain ⟨rx1, hperm⟩ := checkRelocBuf_all_dead hag hchk_t hdead
          have hmeta : ∀ a, (fmToMemory st.fs.mem).metaReadable a = s.mem.metaReadable a := fun a =>
            (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hag hdead a)).2
          have hcr_s : s.mem.canRead (s.readReg64 Reg.x1) count' = false := by
            rw [rx1]; unfold Mem.canRead
            rw [← allPerm_eq_of_range (fun k _ => hperm _),
              ← allMetaReadable_eq_of_range (fun k _ => hmeta _)]
            change (fmToMemory st.fs.mem).canRead (st.fs.readReg64 Reg.x1) count' = false
            rw [← FastMem.canRead_eq (fmToMemory_agrees st.fs.mem)]
            exact Bool.eq_false_iff.mpr hcr
          have hr1_s : (!s.mem.allPerm (·.r) (s.readReg64 Reg.x1) 1) = true := by
            rw [rx1, ← allPerm_eq_of_range (fun k _ => hperm _),
              ← FastMem.allPerm_eq (fmToMemory_agrees st.fs.mem)]
            exact hr1
          simp only [hcr_s, hr1_s, Bool.false_eq_true, ↓reduceIte]
          exact reloc_errno_ret hag hclean htb EFAULT_RET
        · simp only [Bool.eq_false_iff.mpr hdead, beq_self_eq_true, Bool.not_false, Bool.and_true,
            ↓reduceIte] at heval; nomatch heval
      · simp only [Bool.eq_false_iff.mpr hr1, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval
  -- Non-stdout/stderr fd
  simp only [Bool.eq_false_iff.mpr hstd, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  rw [← FastFs.getFd_eq hag.fs]
  cases hfd : st.fs.fs.getFd fd32 with
  | none =>
    rw [hfd] at heval; dsimp only at heval ⊢
    by_cases hlt3 : (fd32 < 3#64)
    · simp only [hlt3, ↓reduceIte] at heval; nomatch heval
    · simp only [hlt3, ↓reduceIte] at heval ⊢
      rw [herr_ok (-EBADF) (by decide)] at heval; injection heval with hst; subst hst
      exact reloc_errno_ret hag hclean htb (-EBADF)
  | some desc =>
    rw [hfd] at heval; dsimp only at heval ⊢
    by_cases hdir : (desc.kind == .localDir) = true
    · simp only [hdir, ↓reduceIte] at heval ⊢
      rw [herr_ok (-EBADF) (by decide)] at heval; injection heval with hst; subst hst
      exact reloc_errno_ret hag hclean htb (-EBADF)
    simp only [Bool.eq_false_iff.mpr hdir, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hnf : (desc.kind != .localFile) = true
    · simp only [hnf, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hnf, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hcw : (!desc.accMode.canWrite) = true
    · simp only [hcw, ↓reduceIte] at heval ⊢
      rw [herr_ok (-EBADF) (by decide)] at heval; injection heval with hst; subst hst
      exact reloc_errno_ret hag hclean htb (-EBADF)
    simp only [Bool.eq_false_iff.mpr hcw, hnot_va_f, hnot_va_s, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hlfs : desc.offset + (st.fs.readReg64 Reg.x2).toNat > MAX_LFS_FILESIZE
    · simp only [decide_eq_true hlfs, ↓reduceIte] at heval
      simp only [hlfs, ↓reduceIte]
      rw [herr_ok (-EINVAL) (by decide)] at heval; injection heval with hst; subst hst
      exact reloc_errno_ret hag hclean htb (-EINVAL)
    simp only [decide_eq_false hlfs, Bool.false_eq_true, ↓reduceIte] at heval
    simp only [hlfs, ↓reduceIte]
    by_cases hc0 : (st.fs.readReg64 Reg.x2 == 0#64) = true
    · simp only [hc0, ↓reduceIte] at heval ⊢
      rw [herr_ok 0#64 (by decide)] at heval; injection heval with hst; subst hst
      exact reloc_errno_ret hag hclean htb 0#64
    simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [← fastFileBytes_eq hag.fs desc.path, ← fastWritePos_eq hag.fs desc]
    by_cases hmax1 : fastWritePos st.fs.fs desc + count' > MAX_LFS_FILESIZE
    · simp only [decide_eq_true hmax1, ↓reduceIte] at heval; nomatch heval
    simp only [decide_eq_false hmax1, Bool.false_eq_true, ↓reduceIte] at heval
    simp only [hmax1, ↓reduceIte]
    by_cases hmax2 : fastWritePos st.fs.fs desc + count' > FS_SAFE_MAX_FILESIZE
    · simp only [decide_eq_true hmax2, ↓reduceIte] at heval; nomatch heval
    simp only [decide_eq_false hmax2, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hcr : st.fs.mem.canRead (st.fs.readReg64 Reg.x1) count' = true
    · simp only [hcr, ↓reduceIte] at heval
      obtain ⟨hcr_s, hrb⟩ := checkRelocBuf_read (n := count') hag (Nat.min_le_left _ _) hchk_t hcr hconc
      simp only [hcr_s, ↓reduceIte]
      rw [readReg64_advancePC_writeX0, hne_cnt_ef] at heval
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      rw [← hrb]
      have hfs_ag : ((st.fs.fs.setFile desc.path
          (some (.file (writeFileBytes (fastFileBytes st.fs.fs desc.path) (fastWritePos st.fs.fs desc)
            (st.fs.mem.readBytes (st.fs.readReg64 Reg.x1) count'))))).setFd fd32
          (some { desc with offset := fastWritePos st.fs.fs desc + count' })).Agrees
          ((s.fs.setFile desc.path
            (some (.file (writeFileBytes (fastFileBytes st.fs.fs desc.path) (fastWritePos st.fs.fs desc)
              (st.fs.mem.readBytes (st.fs.readReg64 Reg.x1) count'))))).setFd fd32
            (some { desc with offset := fastWritePos st.fs.fs desc + count' })) :=
        FastFs.setFd_agrees (FastFs.setFile_agrees hag.fs _ _) _ _
      have hclean' : CellsHavePerm
          ((((st.fs.setFs ((st.fs.fs.setFile desc.path
            (some (.file (writeFileBytes (fastFileBytes st.fs.fs desc.path) (fastWritePos st.fs.fs desc)
              (st.fs.mem.readBytes (st.fs.readReg64 Reg.x1) count'))))).setFd fd32
            (some { desc with offset := fastWritePos st.fs.fs desc + count' }))).appendTrace
            (TraceEvent.ofBytes (OutputStream.ofFd fd32)
              (st.fs.mem.readBytes (st.fs.readReg64 Reg.x1) count'))).writeReg64
            Reg.x0 (BitVec.ofNat 64 count')).advancePC).mem := by
        rw [advancePC_mem, writeReg64_mem, appendTrace_mem, setFs_mem]; exact hclean
      have hres := relocAgrees_advancePC
        (relocAgrees_writeX0_concrete
          (relocAgrees_appendTrace (relocAgrees_setFs hag hfs_ag)
            (TraceEvent.ofBytes (OutputStream.ofFd fd32)
              (st.fs.mem.readBytes (st.fs.readReg64 Reg.x1) count')))
          (BitVec.ofNat 64 count'))
      dsimp only at hres
      exact ⟨hres, hclean', tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _),
        keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hcr, Bool.false_eq_true, ↓reduceIte] at heval
      by_cases hr1 : (!st.fs.mem.allPerm (·.r) (st.fs.readReg64 Reg.x1) 1) = true
      · simp only [hr1, ↓reduceIte] at heval
        rw [readReg64_advancePC_writeX0] at heval
        by_cases hdead : st.rm.regions.all (!·.live) = true
        · simp only [hdead, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, Option.some.injEq] at heval; subst heval
          obtain ⟨rx1, hperm⟩ := checkRelocBuf_all_dead hag hchk_t hdead
          have hmeta : ∀ a, (fmToMemory st.fs.mem).metaReadable a = s.mem.metaReadable a := fun a =>
            (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hag hdead a)).2
          have hcr_s : s.mem.canRead (s.readReg64 Reg.x1) count' = false := by
            rw [rx1]; unfold Mem.canRead
            rw [← allPerm_eq_of_range (fun k _ => hperm _),
              ← allMetaReadable_eq_of_range (fun k _ => hmeta _)]
            change (fmToMemory st.fs.mem).canRead (st.fs.readReg64 Reg.x1) count' = false
            rw [← FastMem.canRead_eq (fmToMemory_agrees st.fs.mem)]
            exact Bool.eq_false_iff.mpr hcr
          have hr1_s : (!s.mem.allPerm (·.r) (s.readReg64 Reg.x1) 1) = true := by
            rw [rx1, ← allPerm_eq_of_range (fun k _ => hperm _),
              ← FastMem.allPerm_eq (fmToMemory_agrees st.fs.mem)]
            exact hr1
          simp only [hcr_s, hr1_s, Bool.false_eq_true, ↓reduceIte]
          exact reloc_errno_ret hag hclean htb EFAULT_RET
        · simp only [Bool.eq_false_iff.mpr hdead, beq_self_eq_true, Bool.not_false, Bool.and_true,
            ↓reduceIte] at heval; nomatch heval
      · simp only [Bool.eq_false_iff.mpr hr1, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallWrite
