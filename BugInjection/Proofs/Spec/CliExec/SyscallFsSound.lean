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
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls

/-!
# `KeepsFrozen` Store Lemmas and File-System / Thread Syscall Soundness (`SyscallFsSound`)

Proves `Mem.KeepsFrozen` preservation across permission-checked byte/word/SIMD stores and proves
`FastState.Agrees` + `Mem.KeepsFrozen` soundness for file-system, exit, thread-ID, and `futex`
syscalls (`fcntl`, `openat`, `close`, `read`, `write`, `fstat`, `exit`/`exit_group`,
`set_tid_address`, `futex`, `getpid`/`gettid`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm
open Symbolic.BugInjection.Proofs.CliExec.FastFs
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls

/-! ## `Mem.KeepsFrozen` Helpers -/

theorem keepsFrozen_refl (m : Memory) : m.KeepsFrozen m :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

theorem keepsFrozen_trans {m1 m2 m3 : Memory}
    (h1 : m1.KeepsFrozen m2) (h2 : m2.KeepsFrozen m3) : m1.KeepsFrozen m3 := by
  intro a hf1
  obtain ⟨hr1, hp1, hv1⟩ := h1 a hf1
  have hf2 : m2.Frozen a := by simp only [Mem.Frozen, hp1]; exact hf1
  obtain ⟨hr2, hp2, hv2⟩ := h2 a hf2
  exact ⟨hr2.trans hr1, hp2.trans hp1, hv2.trans hv1⟩

theorem keepsFrozen_of_cells_eq {m1 m2 : Memory}
    (h : ∀ a, m1.Frozen a → m2.cells a = m1.cells a) : m1.KeepsFrozen m2 := by
  intro a hf
  have hc := h a hf
  exact ⟨by simp [Mem.read8, hc], by simp [Mem.perm, hc], by simp [Mem.vmMeta, hc]⟩

theorem perm_write8_eq (m : Memory) (addr : BitVec 64) (b : BitVec 8) (a : BitVec 64) :
    (m.write8 addr b).perm a = m.perm a := by
  unfold Mem.perm Mem.write8
  dsimp only
  by_cases heq : a = addr
  · subst heq
    simp only [↓reduceIte]
    rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, _⟩ <;> rfl
  · simp only [heq, ↓reduceIte]

theorem perm_writeBytes_eq (m : Memory) :
    ∀ (base : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64),
      (m.writeBytes base bs).perm a = m.perm a
  | _, [], _ => rfl
  | base, b :: rest, a => by
    unfold Mem.writeBytes
    exact (perm_writeBytes_eq (m.write8 base b) (base + 1#64) rest a).trans
      (perm_write8_eq m base b a)

theorem allPerm_congr_perm {m1 m2 : Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (pred : Option Perm → Bool) :
    ∀ (n : Nat) (addr : BitVec 64), m1.allPerm pred addr n = m2.allPerm pred addr n
  | 0, _ => rfl
  | n + 1, addr => by
    simp only [Mem.allPerm, hp addr, allPerm_congr_perm hp pred n (addr + 1#64)]

theorem canWrite_congr_perm {m1 m2 : Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (addr : BitVec 64) (n : Nat) :
    m1.canWrite addr n = m2.canWrite addr n :=
  allPerm_congr_perm hp _ n addr

theorem allPerm_add_eq (m : Memory) (pred : Option Perm → Bool) :
    ∀ (n1 n2 : Nat) (addr : BitVec 64),
      m.allPerm pred addr (n1 + n2) =
        (m.allPerm pred addr n1 && m.allPerm pred (addr + BitVec.ofNat 64 n1) n2)
  | 0, _, _ => by simp [Mem.allPerm]
  | n1 + 1, n2, addr => by
    have h1 : (n1 + 1) + n2 = (n1 + n2) + 1 := by omega
    rw [h1]
    dsimp only [Mem.allPerm]
    rw [allPerm_add_eq m pred n1 n2 (addr + 1#64), Bool.and_assoc]
    have hbv : addr + 1#64 + BitVec.ofNat 64 n1 = addr + BitVec.ofNat 64 (n1 + 1) := by bv_omega
    rw [hbv]

theorem canWrite_split {m : Memory} {addr : BitVec 64} {n1 n2 : Nat}
    (hcw : m.canWrite addr (n1 + n2) = true) :
    m.canWrite addr n1 = true ∧ m.canWrite (addr + BitVec.ofNat 64 n1) n2 = true := by
  unfold Mem.canWrite at hcw ⊢
  rw [allPerm_add_eq, Bool.and_eq_true] at hcw
  exact hcw

theorem keepsFrozen_write8_of_w {m : Memory} {addr : BitVec 64}
    (hw : (m.perm addr).w = true) (b : BitVec 8) :
    m.KeepsFrozen (m.write8 addr b) := by
  apply keepsFrozen_of_cells_eq
  intro a hf
  unfold Mem.write8
  dsimp only
  by_cases heq : a = addr
  · subst heq
    unfold Mem.Frozen at hf
    cases hp : m.perm a with
    | none => rw [hp] at hw; nomatch hw
    | some p =>
      rw [hp] at hw hf
      simp [Option.frozen, Perm.frozen, hw] at hf
  · simp only [heq, ↓reduceIte]

theorem keepsFrozen_writeBytes {m : Memory} :
    ∀ {base : BitVec 64} (bs : List (BitVec 8)),
      m.canWrite base bs.length = true → m.KeepsFrozen (m.writeBytes base bs)
  | _, [], _ => keepsFrozen_refl m
  | base, b :: rest, hcw => by
    simp only [List.length_cons, Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw
    have hkf1 := keepsFrozen_write8_of_w hcw.1.1 b
    have hcw_rest : (m.write8 base b).canWrite (base + 1#64) rest.length = true := by
      rw [canWrite_congr_perm (perm_write8_eq m base b)]
      exact hcw.2
    exact keepsFrozen_trans hkf1 (keepsFrozen_writeBytes rest hcw_rest)

private theorem write16_eq_writeBytes (m : Memory) (addr : BitVec 64) (val : BitVec 16) :
    m.write16 addr val = m.writeBytes addr [val.extractLsb' 0 8, val.extractLsb' 8 8] := by
  simp only [Mem.write16, Mem.writeBytes, BitVec.add_zero]

private theorem write32_eq_writeBytes (m : Memory) (addr : BitVec 64) (val : BitVec 32) :
    m.write32 addr val = m.writeBytes addr
      [val.extractLsb' 0 8, val.extractLsb' 8 8, val.extractLsb' 16 8, val.extractLsb' 24 8] := by
  simp only [Mem.write32, Mem.writeBytes, BitVec.add_zero, BitVec.add_assoc]
  rfl

private theorem write64_eq_writeBytes (m : Memory) (addr : BitVec 64) (val : BitVec 64) :
    m.write64 addr val = m.writeBytes addr
      [val.extractLsb' 0 8, val.extractLsb' 8 8, val.extractLsb' 16 8, val.extractLsb' 24 8,
       val.extractLsb' 32 8, val.extractLsb' 40 8, val.extractLsb' 48 8, val.extractLsb' 56 8] := by
  simp only [Mem.write64, Mem.writeBytes, BitVec.add_zero, BitVec.add_assoc]
  rfl

theorem perm_writeSized_eq (m : Memory) (sz : MemWidth) (addr val : BitVec 64) (a : BitVec 64) :
    (m.writeSized sz addr val).perm a = m.perm a := by
  cases sz <;> simp only [Mem.writeSized, perm_write8_eq, write16_eq_writeBytes,
    write32_eq_writeBytes, write64_eq_writeBytes, perm_writeBytes_eq]

theorem perm_writeSimdSized_eq (m : Memory) (sz : SimdMemSize) (addr : BitVec 64)
    (val : BitVec 128) (a : BitVec 64) :
    (m.writeSimdSized sz addr val).perm a = m.perm a := by
  cases sz <;> simp only [Mem.writeSimdSized, Mem.write128, perm_write8_eq,
    write16_eq_writeBytes, write32_eq_writeBytes, write64_eq_writeBytes, perm_writeBytes_eq]

theorem keepsFrozen_write64 {m : Memory} {addr val : BitVec 64}
    (hcw : m.canWrite addr 8 = true) :
    m.KeepsFrozen (m.write64 addr val) := by
  rw [write64_eq_writeBytes]
  exact keepsFrozen_writeBytes _ hcw

theorem keepsFrozen_writeSized {m : Memory} {sz : MemWidth} {addr val : BitVec 64}
    (hcw : m.canWrite addr sz.bytes = true) :
    m.KeepsFrozen (m.writeSized sz addr val) := by
  cases sz with
  | B8 =>
    simpa only [Mem.writeSized, Mem.writeBytes] using
      keepsFrozen_writeBytes [val.truncate 8] hcw
  | H16 =>
    rw [Mem.writeSized, write16_eq_writeBytes]
    exact keepsFrozen_writeBytes _ hcw
  | W32 =>
    rw [Mem.writeSized, write32_eq_writeBytes]
    exact keepsFrozen_writeBytes _ hcw
  | X64 =>
    rw [Mem.writeSized, write64_eq_writeBytes]
    exact keepsFrozen_writeBytes _ hcw

theorem keepsFrozen_writeSimdSized {m : Memory} {sz : SimdMemSize} {addr : BitVec 64}
    {val : BitVec 128} (hcw : m.canWrite addr sz.bytes = true) :
    m.KeepsFrozen (m.writeSimdSized sz addr val) := by
  cases sz with
  | B8 =>
    simpa only [Mem.writeSimdSized, Mem.writeBytes] using
      keepsFrozen_writeBytes [val.truncate 8] hcw
  | H16 =>
    rw [Mem.writeSimdSized, write16_eq_writeBytes]
    exact keepsFrozen_writeBytes _ hcw
  | S32 =>
    rw [Mem.writeSimdSized, write32_eq_writeBytes]
    exact keepsFrozen_writeBytes _ hcw
  | D64 =>
    rw [Mem.writeSimdSized, write64_eq_writeBytes]
    exact keepsFrozen_writeBytes _ hcw
  | Q128 =>
    obtain ⟨hcw0, hcw1⟩ := canWrite_split (n1 := 8) (n2 := 8) hcw
    unfold Mem.writeSimdSized Mem.write128
    dsimp only
    have hkf0 := keepsFrozen_write64 (val := val.extractLsb' 0 64) hcw0
    have hcw1' : (m.write64 addr (val.extractLsb' 0 64)).canWrite (addr + 8#64) 8 = true := by
      rw [write64_eq_writeBytes, canWrite_congr_perm (perm_writeBytes_eq m addr _)]; exact hcw1
    exact keepsFrozen_trans hkf0 (keepsFrozen_write64 hcw1')

/-! ## File-System, Thread, and `futex` Syscall Soundness -/

private theorem setMem_fs (fs : FastState) (fm : FastMem) : (fs.setMem fm).fs = fs.fs := by
  rcases fs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases fm with ⟨_, _, _⟩
  rfl

def OpenVerdictAgrees : FastOpenVerdict → OpenVerdict → Prop
  | .opened fd1 ffs' cp1, .opened fd2 sfs' cp2 => fd1 = fd2 ∧ ffs'.Agrees sfs' ∧ cp1 = cp2
  | .errno e1, .errno e2 => e1 = e2
  | .trap m1, .trap m2 => m1 = m2
  | _, _ => False

private theorem fastCheckOpenFlags_agrees (flags : BitVec 32) :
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

private theorem fastApplyOpenVerdict_agrees {fs fs' : FastState} {s : State}
    {fv : FastOpenVerdict} {sv : OpenVerdict}
    (hag : fs.Agrees s) (hv : OpenVerdictAgrees fv sv)
    (h : fastApplyOpenVerdict fs fv = some fs') :
    fs'.Agrees (applyOpenVerdict s sv) ∧ s.mem.KeepsFrozen (applyOpenVerdict s sv).mem := by
  cases fv with
  | opened fd1 ffs' cp1 =>
    cases sv with
    | opened fd2 sfs' cp2 =>
      rcases hv with ⟨rfl, hfs, rfl⟩
      cases cp1 with
      | none =>
        injection h with h; subst h
        exact ⟨FastState.advancePC_agrees
          (FastState.writeReg64_agrees (FastState.setFs_agrees hag hfs) Reg.x0 fd1),
          keepsFrozen_refl s.mem⟩
      | some p =>
        injection h with h; subst h
        exact ⟨FastState.advancePC_agrees
          (FastState.writeReg64_agrees
            (FastState.appendTrace_agrees (FastState.setFs_agrees hag hfs) [.fileChanged p])
            Reg.x0 fd1),
          keepsFrozen_refl s.mem⟩
    | _ => nomatch hv
  | errno e1 =>
    cases sv with
    | errno e2 =>
      subst hv
      injection h with h; subst h
      exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-e1)),
        keepsFrozen_refl s.mem⟩
    | _ => nomatch hv
  | trap _ => nomatch h

private theorem fastOpenatPure_agrees {ffs : FastFs} {sfs : FsState} (hfs : ffs.Agrees sfs)
    (dfd : BitVec 32) (rawPath : String) (flags mode : BitVec 32) :
    OpenVerdictAgrees (fastOpenatPure ffs dfd rawPath flags mode)
      (openatPure sfs dfd rawPath flags mode) := by
  unfold fastOpenatPure openatPure
  have hcf := fastCheckOpenFlags_agrees flags
  cases h1 : fastCheckOpenFlags flags <;> cases h2 : checkOpenFlags flags
  · rw [h1, h2] at hcf
    dsimp only
    set acc : FdAccessMode :=
      if (flags &&& 3#32) == 0#32 then .rdonly
      else if (flags &&& 3#32) == 1#32 then .wronly
      else .rdwr
    set hasCreat := (flags &&& O_CREAT_W32) != 0#32
    set hasExcl := (flags &&& O_EXCL_W32) != 0#32
    set hasTrunc := (flags &&& O_TRUNC_W32) != 0#32
    set hasAppend := (flags &&& O_APPEND_W32) != 0#32
    set hasDir := (flags &&& O_DIRECTORY_W32) != 0#32
    set hasCloexec := (flags &&& O_CLOEXEC_W32) != 0#32
    cases resolveCwdPath dfd rawPath with
    | trap msg => exact rfl
    | errno err =>
      dsimp only
      rw [fastAllocFd_eq hfs]
      cases sfs.allocFd <;> exact rfl
    | ok segs =>
      dsimp only
      rw [fastAllocFd_eq hfs]
      cases sfs.allocFd with
      | none => exact rfl
      | some fd =>
        dsimp only
        rw [fastStrictAncestorWalkErrno?_eq hfs rawPath]
        cases strictAncestorWalkErrno? sfs rawPath with
        | some err => exact rfl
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
                | file oldBytes =>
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

theorem fastExecFcntl_sound {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (h : fastExecFcntl fs = some fs') :
    fs'.Agrees (execFcntl s) ∧ s.mem.KeepsFrozen (execFcntl s).mem := by
  unfold fastExecFcntl at h
  unfold execFcntl withOpenFd
  rw [FastState.readReg32_eq hag Reg.x0, FastState.readReg32_eq hag Reg.x1,
      FastState.readReg64_eq hag Reg.x2] at h
  dsimp only at h ⊢
  split at h
  · rename_i hc; simp only [hc, ↓reduceIte]; injection h with h; subst h
    exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
      keepsFrozen_refl s.mem⟩
  · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [FastFs.getFd_eq hag.fs] at h
    cases hfds : s.fs.fds ((s.readReg32 Reg.x0).zeroExtend 64) with
    | none =>
      rw [hfds] at h; dsimp only at h ⊢
      split at h; · nomatch h
      rename_i hge; simp only [hge, ↓reduceIte]
      injection h with h; subst h
      exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
        keepsFrozen_refl s.mem⟩
    | some desc =>
      rw [hfds] at h; dsimp only at h ⊢
      split at h; · nomatch h
      rename_i hk; simp only [hk, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hget; simp only [hget, ↓reduceIte]; injection h with h; subst h
        exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 _),
          keepsFrozen_refl s.mem⟩
      · rename_i hget; simp only [hget, Bool.false_eq_true, ↓reduceIte]
        split at h
        · rename_i hset; simp only [hset, ↓reduceIte]; injection h with h; subst h
          exact ⟨FastState.advancePC_agrees
            (FastState.writeReg64_agrees
              (FastState.setFs_agrees hag (FastFs.setFd_agrees hag.fs _ _)) Reg.x0 0#64),
            keepsFrozen_refl s.mem⟩
        · nomatch h

theorem fastExecOpenat_sound {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (h : fastExecOpenat fs = some fs') :
    fs'.Agrees (execOpenat s) ∧ s.mem.KeepsFrozen (execOpenat s).mem := by
  unfold fastExecOpenat at h
  unfold execOpenat
  rw [FastState.readReg32_eq hag Reg.x0, FastState.readReg64_eq hag Reg.x1,
      FastState.readReg32_eq hag Reg.x2, FastState.readReg32_eq hag Reg.x3] at h
  dsimp only at h ⊢
  have hcf := fastCheckOpenFlags_agrees (s.readReg32 Reg.x2)
  cases h1 : fastCheckOpenFlags (s.readReg32 Reg.x2) <;>
    cases h2 : checkOpenFlags (s.readReg32 Reg.x2)
  · rw [h1, h2] at hcf; rw [h1] at h
    dsimp only at h ⊢
    rw [readCStringFast_eq hag.mem] at h
    cases hcs : readCString s.mem (s.readReg64 Reg.x1) with
    | trap _ => rw [hcs] at h; nomatch h
    | errno err =>
      rw [hcs, fastAllocFd_eq hag.fs] at h
      cases hal : s.fs.allocFd with
      | none =>
        rw [hal] at h; dsimp only at h ⊢
        injection h with h; subst h
        exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EMFILE)),
          keepsFrozen_refl s.mem⟩
      | some fd =>
        rw [hal] at h; dsimp only at h ⊢
        injection h with h; subst h
        exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-err)),
          keepsFrozen_refl s.mem⟩
    | ok rawPath =>
      rw [hcs] at h
      exact fastApplyOpenVerdict_agrees hag (fastOpenatPure_agrees hag.fs _ _ _ _) h
  · rw [h1, h2] at hcf; nomatch hcf
  · rw [h1, h2] at hcf; nomatch hcf
  · rw [h1, h2] at hcf; rw [h1] at h
    exact fastApplyOpenVerdict_agrees hag hcf h

theorem fastExecClose_sound {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (h : fastExecClose fs = some fs') :
    fs'.Agrees (execClose s) ∧ s.mem.KeepsFrozen (execClose s).mem := by
  unfold fastExecClose at h
  unfold execClose withOpenFd
  rw [FastState.readReg32_eq hag Reg.x0] at h
  dsimp only at h ⊢
  split at h
  · rename_i hc; simp only [hc, ↓reduceIte]; injection h with h; subst h
    exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
      keepsFrozen_refl s.mem⟩
  · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [FastFs.getFd_eq hag.fs] at h
    cases hfds : s.fs.fds ((s.readReg32 Reg.x0).zeroExtend 64) with
    | none =>
      rw [hfds] at h; dsimp only at h ⊢
      split at h; · nomatch h
      rename_i hge; simp only [hge, ↓reduceIte]
      injection h with h; subst h
      exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
        keepsFrozen_refl s.mem⟩
    | some desc =>
      rw [hfds] at h; dsimp only at h ⊢
      split at h; · nomatch h
      rename_i hk; simp only [hk, Bool.false_eq_true, ↓reduceIte]
      injection h with h; subst h
      exact ⟨FastState.advancePC_agrees
        (FastState.writeReg64_agrees
          (FastState.setFs_agrees hag (FastFs.setFd_agrees hag.fs _ none)) Reg.x0 0#64),
        keepsFrozen_refl s.mem⟩

theorem fastExecRead_sound {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (h : fastExecRead fs = some fs') :
    fs'.Agrees (execRead s) ∧ s.mem.KeepsFrozen (execRead s).mem := by
  unfold fastExecRead at h
  unfold execRead execReadCommon
  rw [FastState.readReg32_eq hag Reg.x0, FastState.readReg64_eq hag Reg.x1,
      FastState.readReg64_eq hag Reg.x2] at h
  simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
  split at h
  · rename_i hc; simp only [hc, ↓reduceIte]; injection h with h; subst h
    exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
      keepsFrozen_refl s.mem⟩
  · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [FastFs.getFd_eq hag.fs] at h
    cases hfds : s.fs.fds ((s.readReg32 Reg.x0).zeroExtend 64) with
    | none =>
      rw [hfds] at h; dsimp only at h ⊢
      split at h; · nomatch h
      rename_i hge; simp only [hge, ↓reduceIte]
      injection h with h; subst h
      exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
        keepsFrozen_refl s.mem⟩
    | some desc =>
      rw [hfds] at h; dsimp only at h ⊢
      by_cases hdir : (desc.kind == .localDir) = true
      · simp only [hdir, ↓reduceIte] at h ⊢
        by_cases h1 : (!desc.accMode.canRead) = true
        · simp only [h1, ↓reduceIte] at h ⊢; injection h with h; subst h
          exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
            keepsFrozen_refl s.mem⟩
        · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
          set buf := s.readReg64 Reg.x1
          set count := s.readReg64 Reg.x2
          by_cases h2 : buf.toNat + count.toNat > USER_VA_LIMIT
          · simp only [decide_eq_true h2, ↓reduceIte] at h
            simp only [h2, ↓reduceIte]
            injection h with h; subst h
            exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 EFAULT_RET),
              keepsFrozen_refl s.mem⟩
          · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte] at h
            simp only [h2, ↓reduceIte]
            by_cases hlfs : decide (desc.offset + count.toNat > MAX_LFS_FILESIZE) = true
            · simp only [hlfs, ↓reduceIte] at h ⊢
              injection h with h; subst h
              exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EINVAL)),
                keepsFrozen_refl s.mem⟩
            · simp only [Bool.eq_false_iff.mpr hlfs, Bool.false_eq_true, ↓reduceIte] at h ⊢
              injection h with h; subst h
              exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EISDIR)),
                keepsFrozen_refl s.mem⟩
      · simp only [Bool.eq_false_iff.mpr hdir, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hk : (!(desc.kind == .localFile || desc.kind == .stdio)) = true
        · simp only [hk, ↓reduceIte] at h; nomatch h
        · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases h1 : (!desc.accMode.canRead) = true
          · simp only [h1, ↓reduceIte] at h ⊢; injection h with h; subst h
            exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
              keepsFrozen_refl s.mem⟩
          · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
            set buf := s.readReg64 Reg.x1
            set count := s.readReg64 Reg.x2
            by_cases h2 : buf.toNat + count.toNat > USER_VA_LIMIT
            · simp only [decide_eq_true h2, ↓reduceIte] at h
              simp only [h2]
              injection h with h; subst h
              exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 EFAULT_RET),
                keepsFrozen_refl s.mem⟩
            · simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte] at h
              simp only [h2]
              by_cases hlfs : (desc.kind == .localFile && decide (desc.offset + count.toNat > MAX_LFS_FILESIZE)) = true
              · simp only [hlfs, ↓reduceIte] at h ⊢; injection h with h; subst h
                exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EINVAL)),
                  keepsFrozen_refl s.mem⟩
              · simp only [Bool.eq_false_iff.mpr hlfs, Bool.false_eq_true, ↓reduceIte] at h ⊢
                rw [fastFdBytes_eq hag.fs desc] at h
                set count' := min count.toNat MAX_RW_COUNT
                set chunk := ((s.fs.fdBytes desc).drop desc.offset).take count'
                rw [FastMem.canWrite_eq hag.mem] at h
                by_cases hcw : s.mem.canWrite buf chunk.length = true
                · simp only [hcw, ↓reduceIte] at h ⊢
                  injection h with h; subst h
                  have hmem := FastState.setMem_agrees hag (FastMem.writeBytes_agrees hag.mem buf chunk)
                  rw [setMem_fs]
                  have hfd_ag := FastFs.setFd_agrees hag.fs ((s.readReg32 Reg.x0).zeroExtend 64)
                    (some { desc with offset := desc.offset + chunk.length })
                  have hfs2 := FastState.setFs_agrees hmem hfd_ag
                  exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hfs2 Reg.x0 _),
                    keepsFrozen_writeBytes chunk hcw⟩
                · simp only [Bool.eq_false_iff.mpr hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  rw [FastMem.canWrite_eq hag.mem] at h
                  by_cases hcw1 : (!s.mem.canWrite buf 1) = true
                  · simp only [hcw1, ↓reduceIte] at h ⊢; injection h with h; subst h
                    exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 EFAULT_RET),
                      keepsFrozen_refl s.mem⟩
                  · simp only [Bool.eq_false_iff.mpr hcw1, Bool.false_eq_true, ↓reduceIte] at h; nomatch h

theorem fastExecWrite_sound {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (h : fastExecWrite fs = some fs') :
    fs'.Agrees (execWrite s) ∧ s.mem.KeepsFrozen (execWrite s).mem := by
  unfold fastExecWrite at h
  unfold execWrite
  rw [FastState.readReg32_eq hag Reg.x0, FastState.readReg64_eq hag Reg.x1,
      FastState.readReg64_eq hag Reg.x2] at h
  dsimp only at h ⊢
  set rawFd := s.readReg32 Reg.x0
  set buf := s.readReg64 Reg.x1
  set count := s.readReg64 Reg.x2
  by_cases hneg : rawFd.slt 0#32 = true
  · simp only [hneg, ↓reduceIte] at h ⊢
    injection h with h; subst h
    exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
      keepsFrozen_refl s.mem⟩
  · simp only [Bool.eq_false_iff.mpr hneg, Bool.false_eq_true, ↓reduceIte] at h ⊢
    set fd32 := rawFd.zeroExtend 64
    by_cases hstd : (fd32 == 1#64 || fd32 == 2#64) = true
    · simp only [hstd, ↓reduceIte] at h ⊢
      by_cases hva : decide (buf.toNat + count.toNat > USER_VA_LIMIT) = true
      · simp only [hva, ↓reduceIte] at h ⊢
        injection h with h; subst h
        exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 EFAULT_RET),
          keepsFrozen_refl s.mem⟩
      · simp only [Bool.eq_false_iff.mpr hva, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hc0 : (count == 0#64) = true
        · simp only [hc0, ↓reduceIte] at h ⊢
          injection h with h; subst h
          exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 0#64),
            keepsFrozen_refl s.mem⟩
        · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          set count' := min count.toNat MAX_RW_COUNT
          rw [FastMem.canRead_eq hag.mem, FastMem.readBytes_eq hag.mem] at h
          by_cases hcr : s.mem.canRead buf count' = true
          · simp only [hcr, ↓reduceIte] at h ⊢
            injection h with h; subst h
            exact ⟨FastState.advancePC_agrees
              (FastState.writeReg64_agrees (FastState.appendTrace_agrees hag _) Reg.x0 _),
              keepsFrozen_refl s.mem⟩
          · simp only [Bool.eq_false_iff.mpr hcr, Bool.false_eq_true, ↓reduceIte] at h ⊢
            rw [FastMem.allPerm_eq hag.mem] at h
            by_cases hp1 : (!s.mem.allPerm (·.r) buf 1) = true
            · simp only [hp1, ↓reduceIte] at h ⊢
              injection h with h; subst h
              exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 EFAULT_RET),
                keepsFrozen_refl s.mem⟩
            · simp only [Bool.eq_false_iff.mpr hp1, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
    · simp only [Bool.eq_false_iff.mpr hstd, Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [FastFs.getFd_eq hag.fs] at h
      cases hfds : s.fs.fds fd32 with
      | none =>
        rw [hfds] at h; dsimp only at h ⊢
        split at h; · nomatch h
        rename_i hge; simp only [hge, ↓reduceIte]
        injection h with h; subst h
        exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
          keepsFrozen_refl s.mem⟩
      | some desc =>
        rw [hfds] at h; dsimp only at h ⊢
        by_cases hdir : (desc.kind == .localDir) = true
        · simp only [hdir, ↓reduceIte] at h ⊢
          injection h with h; subst h
          exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
            keepsFrozen_refl s.mem⟩
        · simp only [Bool.eq_false_iff.mpr hdir, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hk : (desc.kind != .localFile) = true
          · simp only [hk, ↓reduceIte] at h; nomatch h
          · simp only [Bool.eq_false_iff.mpr hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
            by_cases hcw_acc : (!desc.accMode.canWrite) = true
            · simp only [hcw_acc, ↓reduceIte] at h ⊢
              injection h with h; subst h
              exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
                keepsFrozen_refl s.mem⟩
            · simp only [Bool.eq_false_iff.mpr hcw_acc, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hva : decide (buf.toNat + count.toNat > USER_VA_LIMIT) = true
              · simp only [hva, ↓reduceIte] at h ⊢
                injection h with h; subst h
                exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 EFAULT_RET),
                  keepsFrozen_refl s.mem⟩
              · simp only [Bool.eq_false_iff.mpr hva, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hlfs : desc.offset + count.toNat > MAX_LFS_FILESIZE
                · simp only [decide_eq_true hlfs, ↓reduceIte] at h
                  simp only [hlfs, ↓reduceIte]
                  injection h with h; subst h
                  exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EINVAL)),
                    keepsFrozen_refl s.mem⟩
                · simp only [decide_eq_false hlfs, Bool.false_eq_true, ↓reduceIte] at h
                  simp only [hlfs, ↓reduceIte]
                  by_cases hc0 : (count == 0#64) = true
                  · simp only [hc0, ↓reduceIte] at h ⊢
                    injection h with h; subst h
                    exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 0#64),
                      keepsFrozen_refl s.mem⟩
                  · simp only [Bool.eq_false_iff.mpr hc0, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    set count' := min count.toNat MAX_RW_COUNT
                    rw [fastFileBytes_eq hag.fs desc.path, fastWritePos_eq hag.fs desc] at h
                    set oldBytes := s.fs.fileBytes desc.path
                    set pos := s.fs.writePos desc
                    by_cases hpos_lfs : pos + count' > MAX_LFS_FILESIZE
                    · simp [decide_eq_true hpos_lfs] at h
                    · simp only [decide_eq_false hpos_lfs, Bool.false_eq_true, ↓reduceIte] at h
                      simp only [hpos_lfs, ↓reduceIte]
                      by_cases hpos_safe : decide (pos + count' > FS_SAFE_MAX_FILESIZE) = true
                      · simp [hpos_safe] at h
                      · simp only [Bool.eq_false_iff.mpr hpos_safe, Bool.false_eq_true, ↓reduceIte] at h ⊢
                        rw [FastMem.canRead_eq hag.mem, FastMem.readBytes_eq hag.mem] at h
                        by_cases hcr : s.mem.canRead buf count' = true
                        · simp only [hcr, ↓reduceIte] at h ⊢
                          injection h with h; subst h
                          exact ⟨FastState.advancePC_agrees
                            (FastState.writeReg64_agrees
                              (FastState.appendTrace_agrees
                                (FastState.setFs_agrees hag
                                  (FastFs.setFd_agrees
                                    (FastFs.setFile_agrees hag.fs desc.path _) fd32 _)) _)
                              Reg.x0 _),
                            keepsFrozen_refl s.mem⟩
                        · simp only [Bool.eq_false_iff.mpr hcr, Bool.false_eq_true, ↓reduceIte] at h ⊢
                          rw [FastMem.allPerm_eq hag.mem] at h
                          by_cases hp1 : (!s.mem.allPerm (·.r) buf 1) = true
                          · simp only [hp1, ↓reduceIte] at h ⊢
                            injection h with h; subst h
                            exact ⟨FastState.advancePC_agrees
                              (FastState.writeReg64_agrees hag Reg.x0 EFAULT_RET),
                              keepsFrozen_refl s.mem⟩
                          · simp only [Bool.eq_false_iff.mpr hp1, Bool.false_eq_true, ↓reduceIte] at h
                            nomatch h

theorem fastExecFstat_sound {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (h : fastExecFstat fs = some fs') :
    fs'.Agrees (execFstat s) ∧ s.mem.KeepsFrozen (execFstat s).mem := by
  unfold fastExecFstat at h
  unfold execFstat withOpenFd
  rw [FastState.readReg32_eq hag Reg.x0, FastState.readReg64_eq hag Reg.x1] at h
  dsimp only at h ⊢
  split at h
  · rename_i hc; simp only [hc, ↓reduceIte]; injection h with h; subst h
    exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
      keepsFrozen_refl s.mem⟩
  · rename_i hc; simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [FastFs.getFd_eq hag.fs] at h
    cases hfds : s.fs.fds ((s.readReg32 Reg.x0).zeroExtend 64) with
    | none =>
      rw [hfds] at h; dsimp only at h ⊢
      split at h; · nomatch h
      rename_i hge; simp only [hge, ↓reduceIte]
      injection h with h; subst h
      exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EBADF)),
        keepsFrozen_refl s.mem⟩
    | some desc =>
      rw [hfds] at h; dsimp only at h ⊢
      split at h; · nomatch h
      rename_i hk; simp only [hk, Bool.false_eq_true, ↓reduceIte]
      rw [FastFs.files_eq hag.fs desc.path, FastMem.canWrite_eq hag.mem] at h
      by_cases hcw : (!s.mem.canWrite (s.readReg64 Reg.x1) 128) = true
      · simp only [hcw, ↓reduceIte] at h ⊢; injection h with h; subst h
        exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 EFAULT_RET),
          keepsFrozen_refl s.mem⟩
      · simp only [Bool.eq_false_iff.mpr hcw, Bool.false_eq_true, ↓reduceIte] at h ⊢
        injection h with h; subst h
        set statbuf := s.readReg64 Reg.x1
        set entry := if desc.kind == .localDir then FsEntry.dir else (s.fs.files desc.path).getD (.file [])
        set bs := encodeLinuxStat entry
        have hcw_true : s.mem.canWrite statbuf 128 = true := by
          cases hb : s.mem.canWrite statbuf 128
          · exfalso; exact hcw (by simp [hb])
          · rfl
        have hbs_len : bs.length = 128 := by
          dsimp only [bs, entry]
          rcases desc.kind == .localDir <;>
            (rcases (s.fs.files desc.path).getD (.file []) with _ | _ <;> rfl)
        have h1 := FastState.setMem_agrees hag (FastMem.writeBytes_agrees hag.mem statbuf bs)
        exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees h1 Reg.x0 0#64),
          keepsFrozen_writeBytes bs (hbs_len ▸ hcw_true)⟩

theorem fastExecExit_sound {fs : FastState} {s : State} (hag : fs.Agrees s) :
    (fs.setStatus (.Exited (fs.readReg64 Reg.x0))).Agrees (execExit s) ∧
      s.mem.KeepsFrozen (execExit s).mem := by
  unfold execExit
  rw [FastState.readReg64_eq hag Reg.x0]
  exact ⟨FastState.setStatus_agrees hag _, keepsFrozen_refl s.mem⟩

theorem fastExecSetTidAddress_sound {fs : FastState} {s : State} (hag : fs.Agrees s) :
    ((fs.writeReg64 Reg.x0 SIM_TID).advancePC).Agrees (execSetTidAddress s) ∧
      s.mem.KeepsFrozen (execSetTidAddress s).mem := by
  unfold execSetTidAddress
  exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 SIM_TID),
    keepsFrozen_refl s.mem⟩

theorem fastExecGetpid_sound {fs : FastState} {s : State} (hag : fs.Agrees s) :
    ((fs.writeReg64 Reg.x0 SIM_TID).advancePC).Agrees (execGetpid s) ∧
      s.mem.KeepsFrozen (execGetpid s).mem := by
  unfold execGetpid
  exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 SIM_TID),
    keepsFrozen_refl s.mem⟩

theorem fastExecFutex_sound {fs fs' : FastState} {s : State}
    (hag : fs.Agrees s) (h : fastExecFutex fs = some fs') :
    fs'.Agrees (execFutex s) ∧ s.mem.KeepsFrozen (execFutex s).mem := by
  unfold fastExecFutex at h
  unfold execFutex
  dsimp only at h ⊢
  rw [FastState.readReg64_eq hag Reg.x0, FastState.readReg32_eq hag Reg.x1,
      FastMem.canWrite_eq hag.mem, FastMem.allPerm_eq hag.mem] at h
  split at h; · nomatch h
  rename_i hc1; simp only [hc1, Bool.false_eq_true, ↓reduceIte]
  split at h
  · rename_i hc2; simp only [hc2, ↓reduceIte]; injection h with h; subst h
    exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 (-EINVAL)),
      keepsFrozen_refl s.mem⟩
  · rename_i hc2; simp only [hc2, Bool.false_eq_true, ↓reduceIte]
    split at h
    · rename_i hc3; simp only [hc3, ↓reduceIte]; injection h with h; subst h
      exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 EFAULT_RET),
        keepsFrozen_refl s.mem⟩
    · rename_i hc3; simp only [hc3, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hc4; simp only [hc4, ↓reduceIte]; injection h with h; subst h
        exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 0#64),
          keepsFrozen_refl s.mem⟩
      · rename_i hc4; simp only [hc4, Bool.false_eq_true, ↓reduceIte]
        split at h
        · rename_i hc5; simp only [hc5, ↓reduceIte]; injection h with h; subst h
          exact ⟨FastState.advancePC_agrees (FastState.writeReg64_agrees hag Reg.x0 EFAULT_RET),
            keepsFrozen_refl s.mem⟩
        · nomatch h

end Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound
