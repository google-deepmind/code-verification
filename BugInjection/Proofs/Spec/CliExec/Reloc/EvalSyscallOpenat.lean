/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls.Fs.Open
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf

import BugInjection.Proofs.Spec.CliExec.SyscallFsSound
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallRead

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallOpenat

open Arm64 (State Reg PATH_MAX NAME_MAX EMFILE OPENAT_KNOWN_MASK O_CREAT_W32 O_EXCL_W32
  O_TRUNC_W32 O_APPEND_W32 O_DIRECTORY_W32 O_CLOEXEC_W32 O_CREAT_OWNER_RW_MASK
  FsState FdAccessMode OpenVerdict checkOpenFlags openatPure applyOpenVerdict
  resolveCwdPath strictAncestorWalkErrno? splitSlash trailingDir trailingNormSlash
  readCString execOpenat)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.FastFs (FastFs)
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls (FastOpenVerdict fastCheckOpenFlags
  fastOpenatPure fastApplyOpenVerdict fastAllocFd fastAllocFd_eq fastStrictAncestorWalkErrno?_eq
  fastExecOpenat)
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound (OpenVerdictAgrees)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm (readCStringFast readCStringFast_eq)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (BASE_VA_LIMIT RegTag RelocMeta RelocState
  getGprTag setGprTag RelocAgrees)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (fmToMemory_agrees CellsHavePerm
  TagsBounded regTagBounded_concrete tagsBounded_setGprTag readReg64_concrete
  readReg32_concrete readReg64_asWholePtr relocAgrees_advancePC relocAgrees_writeX0_concrete
  relocAgrees_setFs relocAgrees_appendTrace)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf (checkCStringConcrete
  readCString_base_eq readCString_region_eq)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed (keepsFrozen_refl_mem
  writeReg64_mem advancePC_mem)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallRead (setFs_mem appendTrace_mem
  reloc_errno_ret)

public section

/-- Check that `x1` points to a NUL-terminated, `.concrete`-tagged readable C string in either
    base memory (`< BASE_VA_LIMIT`) or a live relocated region. -/
@[expose] def checkRelocCString (rm : RelocMeta) (fm : FastMem) (ptr : BitVec 64) : Bool :=
  match RegTag.asWholePtr rm.regions ptr (getGprTag rm Reg.x1) with
  | some (r, off) =>
    match rm.regions[r]? with
    | some reg =>
      reg.live && ptr == reg.canonBase + off &&
        decide (off.toNat < reg.size) &&
        checkCStringConcrete fm rm.memTags ptr PATH_MAX (min PATH_MAX (reg.size - off.toNat))
    | none => false
  | none =>
    getGprTag rm Reg.x1 == .concrete &&
      decide (ptr.toNat < BASE_VA_LIMIT) &&
      checkCStringConcrete fm rm.memTags ptr PATH_MAX (min PATH_MAX (BASE_VA_LIMIT - ptr.toNat))

/-- `SYS_openat` (`56`) evaluator on `RelocState`. -/
@[expose] def relocExecOpenat (st : RelocState) : Option RelocState :=
  if getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x2 != .concrete ||
      getGprTag st.rm Reg.x3 != .concrete then
    none
  else
    let fname := st.fs.readReg64 Reg.x1
    if !checkRelocCString st.rm st.fs.mem fname then none
    else
      match fastExecOpenat st.fs with
      | none => none
      | some fs' => some { fs := fs', rm := setGprTag st.rm Reg.x0 .concrete }

private theorem fastCheckOpenFlags_ag (flags : BitVec 32) :
    match fastCheckOpenFlags flags, checkOpenFlags flags with
    | none, none => True
    | some fv, some sv => OpenVerdictAgrees fv sv
    | _, _ => False := by
  unfold fastCheckOpenFlags checkOpenFlags
  by_cases hc1 : ((flags &&& ~~~OPENAT_KNOWN_MASK) != 0#32 || (flags &&& 3#32) == 3#32) = true
  · simp only [hc1, ↓reduceIte, OpenVerdictAgrees]
  · simp only [Bool.eq_false_iff.mpr hc1, Bool.false_eq_true, ↓reduceIte]
    by_cases hc2 : ((flags &&& O_CREAT_W32) != 0#32 && (flags &&& O_DIRECTORY_W32) != 0#32) = true
    · simp only [hc2, ↓reduceIte, OpenVerdictAgrees]
    · simp only [Bool.eq_false_iff.mpr hc2, Bool.false_eq_true, ↓reduceIte]

private theorem fastOpenatPure_ag {ffs : FastFs} {sfs : FsState} (hfs : ffs.Agrees sfs)
    (dfd : BitVec 32) (rawPath : String) (flags mode : BitVec 32) :
    OpenVerdictAgrees (fastOpenatPure ffs dfd rawPath flags mode)
      (openatPure sfs dfd rawPath flags mode) := by
  unfold fastOpenatPure openatPure
  have hcf := fastCheckOpenFlags_ag flags
  cases h1 : fastCheckOpenFlags flags <;> cases h2 : checkOpenFlags flags
  · rw [h1, h2] at hcf; dsimp only
    set acc : FdAccessMode :=
      if (flags &&& 3#32) == 0#32 then .rdonly
      else if (flags &&& 3#32) == 1#32 then .wronly else .rdwr
    set hasCreat := (flags &&& O_CREAT_W32) != 0#32
    set hasExcl := (flags &&& O_EXCL_W32) != 0#32
    set hasTrunc := (flags &&& O_TRUNC_W32) != 0#32
    set hasAppend := (flags &&& O_APPEND_W32) != 0#32
    set hasDir := (flags &&& O_DIRECTORY_W32) != 0#32
    set hasCloexec := (flags &&& O_CLOEXEC_W32) != 0#32
    cases resolveCwdPath dfd rawPath with
    | trap _ => exact rfl
    | errno _ => dsimp only; rw [fastAllocFd_eq hfs]; cases sfs.allocFd <;> exact rfl
    | ok segs =>
      dsimp only; rw [fastAllocFd_eq hfs]
      cases sfs.allocFd with
      | none => exact rfl
      | some fd =>
        dsimp only; rw [fastStrictAncestorWalkErrno?_eq hfs rawPath]
        cases strictAncestorWalkErrno? sfs rawPath with
        | some _ => exact rfl
        | none =>
          dsimp only
          set isTrailDir := trailingDir rawPath
          set isTrailNormSlash := trailingNormSlash rawPath
          by_cases hct : (hasCreat && isTrailNormSlash) = true
          · simp only [hct, ↓reduceIte, OpenVerdictAgrees]
          · simp only [Bool.eq_false_iff.mpr hct, Bool.false_eq_true, ↓reduceIte]
            by_cases hnm : (((splitSlash rawPath).filter (!·.isEmpty)).getLast?.any (·.length > NAME_MAX)) = true
            · simp only [hnm, ↓reduceIte, OpenVerdictAgrees]
            · simp only [Bool.eq_false_iff.mpr hnm, Bool.false_eq_true, ↓reduceIte]
              rw [FastFs.getEntry_eq hfs segs]
              cases sfs.getEntry segs with
              | some e =>
                cases e with
                | dir =>
                  dsimp only
                  by_cases hd1 : (hasCreat && hasExcl && !isTrailNormSlash) = true
                  · simp only [hd1, ↓reduceIte, OpenVerdictAgrees]
                  · simp only [Bool.eq_false_iff.mpr hd1, Bool.false_eq_true, ↓reduceIte]
                    by_cases hd2 : (acc != .rdonly || hasTrunc || hasCreat) = true
                    · simp only [hd2, ↓reduceIte, OpenVerdictAgrees]
                    · simp only [Bool.eq_false_iff.mpr hd2, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨rfl, FastFs.setFd_agrees hfs fd _, rfl⟩
                | file _ =>
                  dsimp only
                  by_cases hf2 : (isTrailDir || hasDir) = true
                  · simp only [hf2, ↓reduceIte, OpenVerdictAgrees]
                  · simp only [Bool.eq_false_iff.mpr hf2, Bool.false_eq_true, ↓reduceIte]
                    by_cases hf3 : (hasCreat && hasExcl) = true
                    · simp only [hf3, ↓reduceIte, OpenVerdictAgrees]
                    · simp only [Bool.eq_false_iff.mpr hf3, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨rfl, FastFs.setFd_agrees (FastFs.setEntry_agrees hfs segs _) fd _, rfl⟩
              | none =>
                dsimp only
                by_cases hn1 : (!hasCreat) = true
                · simp only [hn1, ↓reduceIte, OpenVerdictAgrees]
                · simp only [Bool.eq_false_iff.mpr hn1, Bool.false_eq_true, ↓reduceIte]
                  by_cases hmd : ((mode &&& O_CREAT_OWNER_RW_MASK) != O_CREAT_OWNER_RW_MASK) = true
                  · simp only [hmd, ↓reduceIte, OpenVerdictAgrees]
                  · simp only [Bool.eq_false_iff.mpr hmd, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨rfl, FastFs.setFd_agrees (FastFs.setEntry_agrees hfs segs _) fd _, rfl⟩
  · rw [h1, h2] at hcf; nomatch hcf
  · rw [h1, h2] at hcf; nomatch hcf
  · rw [h1, h2] at hcf; exact hcf

private theorem fastApplyOpenVerdict_reloc {st : RelocState} {fs' : FastState}
    {env : Nat → BitVec 64} {s : State} {fv : FastOpenVerdict} {sv : OpenVerdict}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (hv : OpenVerdictAgrees fv sv) (heval : fastApplyOpenVerdict st.fs fv = some fs') :
    RelocAgrees { fs := fs', rm := setGprTag st.rm Reg.x0 .concrete } env (applyOpenVerdict s sv) ∧
      CellsHavePerm fs'.mem ∧ TagsBounded (setGprTag st.rm Reg.x0 .concrete) ∧
      s.mem.KeepsFrozen (applyOpenVerdict s sv).mem ∧
      (applyOpenVerdict s sv).sigMask = s.sigMask ∧
      (applyOpenVerdict s sv).sigPending = s.sigPending ∧
      (applyOpenVerdict s sv).sigActions = s.sigActions := by
  cases fv with
  | opened fd1 ffs' cp1 =>
    cases sv with
    | opened fd2 sfs' cp2 =>
      rcases hv with ⟨rfl, hfs, rfl⟩
      cases cp1 with
      | none =>
        injection heval with h; subst h
        have hclean' : CellsHavePerm (((st.fs.setFs ffs').writeReg64 Reg.x0 fd1).advancePC).mem := by
          rw [advancePC_mem, writeReg64_mem, setFs_mem]; exact hclean
        have hres := relocAgrees_advancePC
          (relocAgrees_writeX0_concrete (relocAgrees_setFs hag hfs) fd1)
        dsimp only at hres
        exact ⟨hres, hclean', tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _),
          keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
      | some p =>
        injection heval with h; subst h
        have hclean' : CellsHavePerm
            ((((st.fs.setFs ffs').appendTrace [.fileChanged p]).writeReg64 Reg.x0 fd1).advancePC).mem := by
          rw [advancePC_mem, writeReg64_mem, appendTrace_mem, setFs_mem]; exact hclean
        have hres := relocAgrees_advancePC
          (relocAgrees_writeX0_concrete
            (relocAgrees_appendTrace (relocAgrees_setFs hag hfs) [.fileChanged p]) fd1)
        dsimp only at hres
        exact ⟨hres, hclean', tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _),
          keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
    | _ => nomatch hv
  | errno e1 =>
    cases sv with
    | errno e2 =>
      subst hv; injection heval with h; subst h
      exact reloc_errno_ret hag hclean htb (-e1)
    | _ => nomatch hv
  | trap _ => nomatch heval

private theorem checkRelocCString_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s)
    (hchk : checkRelocCString st.rm st.fs.mem (st.fs.readReg64 Reg.x1) = true) :
    readCStringFast st.fs.mem (st.fs.readReg64 Reg.x1) = readCString s.mem (s.readReg64 Reg.x1) := by
  rw [readCStringFast_eq (fmToMemory_agrees st.fs.mem)]
  unfold readCString
  unfold checkRelocCString at hchk
  cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 Reg.x1) (getGprTag st.rm Reg.x1) with
  | none =>
    rw [hptr] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    have rx1 := readReg64_concrete hag hchk.1.1
    rw [rx1]
    have hlim : (st.fs.readReg64 Reg.x1).toNat +
        min PATH_MAX (BASE_VA_LIMIT - (st.fs.readReg64 Reg.x1).toNat) ≤ BASE_VA_LIMIT := by
      have := Nat.min_le_right PATH_MAX (BASE_VA_LIMIT - (st.fs.readReg64 Reg.x1).toNat)
      omega
    exact readCString_base_eq hag hlim hchk.2 []
  | some p =>
    rcases p with ⟨r, off⟩; rw [hptr] at hchk; dsimp only at hchk
    cases hget : st.rm.regions[r]? with
    | none => rw [hget] at hchk; cases hchk
    | some reg =>
      rw [hget] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      have hr : r < st.rm.regions.length := Classical.byContradiction fun h => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
      have hreg_eq : st.rm.regions[r] = reg := by
        rw [List.getElem?_eq_getElem hr] at hget; exact Option.some.inj hget
      have hlive : st.rm.regions[r].live = true := hreg_eq ▸ hchk.1.1.1
      have rx1 := readReg64_asWholePtr hag hptr
      have hbuf : st.fs.readReg64 Reg.x1 = st.rm.regions[r].canonBase + off := by
        rw [hchk.1.1.2, hreg_eq]
      have hlim : off.toNat + min PATH_MAX (reg.size - off.toNat) ≤ st.rm.regions[r].size := by
        have := Nat.min_le_right PATH_MAX (reg.size - off.toNat)
        rw [hreg_eq]; omega
      rw [hbuf] at hchk ⊢; rw [rx1]
      exact readCString_region_eq hag hr hlive hlim hchk.2 []

/-- Soundness of `relocExecOpenat` against `Arm64.execOpenat`. -/
theorem relocExecOpenat_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecOpenat st = some st') :
    RelocAgrees st' env (execOpenat s) ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
      s.mem.KeepsFrozen (execOpenat s).mem ∧
      (execOpenat s).sigMask = s.sigMask ∧ (execOpenat s).sigPending = s.sigPending ∧
      (execOpenat s).sigActions = s.sigActions := by
  unfold relocExecOpenat at heval; dsimp only at heval
  by_cases htags : (getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x2 != .concrete ||
      getGprTag st.rm Reg.x3 != .concrete) = true
  · simp only [htags, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr htags, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.rm Reg.x0 <;> simp [h] at htags ⊢
  have hx2c : getGprTag st.rm Reg.x2 = .concrete := by
    cases h : getGprTag st.rm Reg.x2 <;> simp [h] at htags ⊢
  have hx3c : getGprTag st.rm Reg.x3 = .concrete := by
    cases h : getGprTag st.rm Reg.x3 <;> simp [h] at htags ⊢
  have rx0 := readReg32_concrete hag hx0c
  have rx2 := readReg32_concrete hag hx2c
  have rx3 := readReg32_concrete hag hx3c
  by_cases hchk : (!checkRelocCString st.rm st.fs.mem (st.fs.readReg64 Reg.x1)) = true
  · simp only [hchk, ↓reduceIte] at heval; nomatch heval
  have hchk_t : checkRelocCString st.rm st.fs.mem (st.fs.readReg64 Reg.x1) = true := by
    cases h : checkRelocCString st.rm st.fs.mem (st.fs.readReg64 Reg.x1) <;> simp [h] at hchk ⊢
  simp only [Bool.eq_false_iff.mpr hchk, Bool.false_eq_true, ↓reduceIte] at heval
  cases hfo : fastExecOpenat st.fs with
  | none => rw [hfo] at heval; nomatch heval
  | some fs' =>
    rw [hfo] at heval; injection heval with hst; subst hst
    unfold fastExecOpenat at hfo; dsimp only at hfo
    unfold execOpenat; dsimp only; rw [rx0, rx2, rx3]
    have hcf := fastCheckOpenFlags_ag (st.fs.readReg32 Reg.x2)
    cases h1 : fastCheckOpenFlags (st.fs.readReg32 Reg.x2) <;>
      cases h2 : checkOpenFlags (st.fs.readReg32 Reg.x2)
    · rw [h1] at hfo; dsimp only at hfo
      rw [← checkRelocCString_eq hag hchk_t]
      cases hcs : readCStringFast st.fs.mem (st.fs.readReg64 Reg.x1) with
      | trap _ => rw [hcs] at hfo; nomatch hfo
      | errno err =>
        rw [hcs] at hfo; dsimp only at hfo ⊢
        rw [← fastAllocFd_eq hag.fs]
        cases hfd : fastAllocFd st.fs.fs with
        | none => rw [hfd] at hfo; injection hfo with h; subst h; exact reloc_errno_ret hag hclean htb (-EMFILE)
        | some _ => rw [hfd] at hfo; injection hfo with h; subst h; exact reloc_errno_ret hag hclean htb (-err)
      | ok rawPath =>
        rw [hcs] at hfo; dsimp only at hfo ⊢
        exact fastApplyOpenVerdict_reloc hag hclean htb
          (fastOpenatPure_ag hag.fs _ rawPath _ _) hfo
    · rw [h1, h2] at hcf; nomatch hcf
    · rw [h1, h2] at hcf; nomatch hcf
    · rw [h1, h2] at hcf; rw [h1] at hfo
      exact fastApplyOpenVerdict_reloc hag hclean htb hcf hfo

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallOpenat
