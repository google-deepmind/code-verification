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

import BugInjection.Proofs.Spec.CliExec.SyscallFsSound
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallRead

open Arm64 (State Mem Reg USER_VA_LIMIT MAX_RW_COUNT MAX_LFS_FILESIZE
  EBADF EINVAL EISDIR EFAULT_RET TraceEvent execRead execReadCommon)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.FastFs (FastFs withForcedFastFs_eq)
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls (fastExecRead fastFdBytes fastFdBytes_eq)
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound (keepsFrozen_writeBytes)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (FastRegs withForcedListSpine_eq)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (BASE_VA_LIMIT RegTag RelocMeta RelocState
  getGprTag setGprTag clearMemTagsLoop allConcreteMemTags cellAgrees_concrete_iff RelocAgrees)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (fmToMemory fmToMemory_agrees
  CellsHavePerm TagsBounded regTagBounded_concrete bv64_toNat_add_ofNat allConcreteMemTags_spec
  tagsBounded_setGprTag tagsBounded_clearMemTagsLoop readReg64_concrete readReg32_concrete
  readReg64_asWholePtr relocAgrees_advancePC relocAgrees_writeX0_concrete relocAgrees_setFs
  perm_eq_of_cellAgrees cellAgrees_of_all_dead)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf (allPerm_eq_of_range
  allMetaReadable_eq_of_range readBytes_eq_of_range cellsHavePerm_writeBytes
  canRead_base_of_fast readBytes_base_eq region_range_cellAgrees fastState_setMem_eq
  relocAgrees_writeBytes_base relocAgrees_writeBytes_region)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed (keepsFrozen_refl_mem
  writeReg64_mem advancePC_mem setMem_mem)

public section

/-- Check that `x1` (`buf`) with `count` bytes is either a concrete base buffer below
    `BASE_VA_LIMIT` or an in-bounds slice of a live relocated region. -/
@[expose] def checkRelocBuf (rm : RelocMeta) (buf : BitVec 64) (count : Nat) : Bool :=
  match RegTag.asWholePtr rm.regions buf (getGprTag rm Reg.x1) with
  | some (r, off) =>
    match rm.regions[r]? with
    | some reg => reg.live && buf == reg.canonBase + off && decide (off.toNat + count ≤ reg.size)
    | none => false
  | none =>
    getGprTag rm Reg.x1 == .concrete && decide (buf.toNat + count ≤ BASE_VA_LIMIT)

/-- `SYS_read` (`63`) evaluator on `RelocState`. -/
@[expose] def relocExecRead (st : RelocState) : Option RelocState :=
  if getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x2 != .concrete then
    none
  else
    let buf := st.fs.readReg64 Reg.x1
    let count := (st.fs.readReg64 Reg.x2).toNat
    if !checkRelocBuf st.rm buf count then none
    else
      match fastExecRead st.fs with
      | none => none
      | some fs' =>
        let ret := fs'.readReg64 Reg.x0
        if ret == EFAULT_RET && !st.rm.regions.all (!·.live) then none
        else
          let nRead := if ret.slt 0#64 then 0 else ret.toNat
          let mt' := clearMemTagsLoop st.rm.memTags buf nRead
          some { fs := fs', rm := setGprTag { st.rm with memTags := mt' } Reg.x0 .concrete }

theorem setFs_mem (fs : FastState) (ffs : FastFs) : (fs.setFs ffs).mem = fs.mem := by
  unfold FastState.setFs; rw [withForcedFastFs_eq, FastState.withFields_eq]

theorem appendTrace_mem (fs : FastState) (evs : List TraceEvent) :
    (fs.appendTrace evs).mem = fs.mem := by
  unfold FastState.appendTrace; rw [FastState.withFields_eq, withForcedListSpine_eq]

theorem readReg64_advancePC_writeX0 (fs : FastState) (v : BitVec 64) :
    ((fs.writeReg64 Reg.x0 v).advancePC).readReg64 Reg.x0 = v := by
  rcases fs with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, st0, sg⟩
  have hag0 : rg.Agrees ⟨fun i => rg.readGpr i⟩ ⟨fun i => rg.readVReg i⟩ := ⟨fun _ => rfl, fun _ => rfl⟩
  have hwg := (FastRegs.writeGpr_agrees hag0 0#5 v).1 0#5
  simp only [Arm64.RegFile.write, Arm64.RegFile.read, ↓reduceIte] at hwg
  simp only [FastState.advancePC, FastState.setPC, FastState.writeReg64, FastState.readReg64]
  have h0 : (0#5 == 31#5) = false := by decide
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  split <;> exact hwg

theorem checkRelocBuf_va_ok {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {count : Nat}
    (hchk : checkRelocBuf st.rm (st.fs.readReg64 Reg.x1) count = true) :
    (st.fs.readReg64 Reg.x1).toNat + count ≤ USER_VA_LIMIT ∧
    (s.readReg64 Reg.x1).toNat + count ≤ USER_VA_LIMIT := by
  unfold checkRelocBuf at hchk
  have hbase_le : BASE_VA_LIMIT ≤ USER_VA_LIMIT := by decide
  cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 Reg.x1) (getGprTag st.rm Reg.x1) with
  | none =>
    rw [hptr] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    have rx1 := readReg64_concrete hag hchk.1
    rw [rx1]; exact ⟨by omega, by omega⟩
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
      have hent := hag.regionsValid.entries r hr
      have hbnd := hag.envValid.bounds r hr
      have hnext := hag.regionsValid.next_le
      have hlim48 : USER_VA_LIMIT = 2 ^ 48 := rfl
      have rx1 := readReg64_asWholePtr hag hptr
      have hchk' := hchk
      rw [← hreg_eq] at hchk'
      have hc := bv64_toNat_add_ofNat (a := st.rm.regions[r].canonBase) (k := off.toNat) (by omega)
      have hrn := bv64_toNat_add_ofNat (a := env r) (k := off.toNat) (by omega)
      have hc' : (st.rm.regions[r].canonBase + off).toNat = st.rm.regions[r].canonBase.toNat + off.toNat := by
        simpa using hc
      have hr' : (env r + off).toNat = (env r).toNat + off.toNat := by simpa using hrn
      rw [hchk'.1.2, rx1, hc', hr']; omega

theorem checkRelocBuf_read {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {count n : Nat} (hle : n ≤ count)
    (hchk : checkRelocBuf st.rm (st.fs.readReg64 Reg.x1) count = true)
    (hcr : st.fs.mem.canRead (st.fs.readReg64 Reg.x1) n = true)
    (hconc : allConcreteMemTags st.rm.memTags (st.fs.readReg64 Reg.x1) n = true) :
    s.mem.canRead (s.readReg64 Reg.x1) n = true ∧
    st.fs.mem.readBytes (st.fs.readReg64 Reg.x1) n = s.mem.readBytes (s.readReg64 Reg.x1) n := by
  unfold checkRelocBuf at hchk
  cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 Reg.x1) (getGprTag st.rm Reg.x1) with
  | none =>
    rw [hptr] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    have rx1 := readReg64_concrete hag hchk.1
    rw [rx1]
    exact ⟨(canRead_base_of_fast hag (by omega) hcr).1,
      readBytes_base_eq hag (by omega) hcr hconc⟩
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
      have hlive : st.rm.regions[r].live = true := hreg_eq ▸ hchk.1.1
      have hoff : off.toNat + n ≤ st.rm.regions[r].size := by rw [hreg_eq]; omega
      have hbuf : st.fs.readReg64 Reg.x1 = st.rm.regions[r].canonBase + off := by
        rw [hchk.1.2, hreg_eq]
      have rx1 := readReg64_asWholePtr hag hptr
      have hcells := region_range_cellAgrees hag hr hlive hoff
      rw [hbuf] at hcr hconc ⊢; rw [rx1]
      have hcr_s : s.mem.canRead (env r + off) n = true := by
        rw [FastMem.canRead_eq (fmToMemory_agrees st.fs.mem)] at hcr
        unfold Mem.canRead at hcr ⊢
        rw [← allPerm_eq_of_range (fun k hk => (perm_eq_of_cellAgrees (hcells k hk)).1),
          ← allMetaReadable_eq_of_range (fun k hk => (perm_eq_of_cellAgrees (hcells k hk)).2)]
        exact hcr
      have hrb : st.fs.mem.readBytes (st.rm.regions[r].canonBase + off) n =
          s.mem.readBytes (env r + off) n := by
        rw [FastMem.readBytes_eq (fmToMemory_agrees st.fs.mem)]
        apply readBytes_eq_of_range
        intro k hk
        have hca := hcells k hk
        rw [allConcreteMemTags_spec hconc k hk, cellAgrees_concrete_iff] at hca
        exact hca.symm
      exact ⟨hcr_s, hrb⟩

theorem checkRelocBuf_write {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {count : Nat} {bs : List (BitVec 8)} (hle : bs.length ≤ count)
    (hchk : checkRelocBuf st.rm (st.fs.readReg64 Reg.x1) count = true)
    (hcw : st.fs.mem.canWrite (st.fs.readReg64 Reg.x1) bs.length = true) :
    s.mem.canWrite (s.readReg64 Reg.x1) bs.length = true ∧
    (st.fs.readReg64 Reg.x1).toNat + bs.length ≤ 2 ^ 64 ∧
    RelocAgrees
      { fs := st.fs.setMem (st.fs.mem.writeBytes (st.fs.readReg64 Reg.x1) bs)
        rm := { st.rm with memTags := clearMemTagsLoop st.rm.memTags (st.fs.readReg64 Reg.x1) bs.length } }
      env (s.setMem (s.mem.writeBytes (s.readReg64 Reg.x1) bs)) := by
  have hva := checkRelocBuf_va_ok hag hchk
  have hlim48 : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hwrap : (st.fs.readReg64 Reg.x1).toNat + bs.length ≤ 2 ^ 64 := by omega
  unfold checkRelocBuf at hchk
  cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 Reg.x1) (getGprTag st.rm Reg.x1) with
  | none =>
    rw [hptr] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    have rx1 := readReg64_concrete hag hchk.1
    rw [rx1]
    obtain ⟨hcw_s, hag', _⟩ := relocAgrees_writeBytes_base hag (by omega) hcw
    exact ⟨hcw_s, hwrap, hag'⟩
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
      have hlive : st.rm.regions[r].live = true := hreg_eq ▸ hchk.1.1
      have hoff : off.toNat + bs.length ≤ st.rm.regions[r].size := by rw [hreg_eq]; omega
      have hbuf : st.fs.readReg64 Reg.x1 = st.rm.regions[r].canonBase + off := by
        rw [hchk.1.2, hreg_eq]
      have rx1 := readReg64_asWholePtr hag hptr
      rw [hbuf] at hcw ⊢; rw [rx1]
      obtain ⟨hcw_s, hag', _⟩ := relocAgrees_writeBytes_region hag hr hlive hoff hcw
      exact ⟨hcw_s, hbuf ▸ hwrap, hag'⟩

theorem checkRelocBuf_all_dead {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {count : Nat}
    (hchk : checkRelocBuf st.rm (st.fs.readReg64 Reg.x1) count = true)
    (hdead : st.rm.regions.all (!·.live) = true) :
    s.readReg64 Reg.x1 = st.fs.readReg64 Reg.x1 ∧
    ∀ a, (fmToMemory st.fs.mem).perm a = s.mem.perm a := by
  have hperm : ∀ a, (fmToMemory st.fs.mem).perm a = s.mem.perm a := fun a =>
    (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hag hdead a)).1
  unfold checkRelocBuf at hchk
  cases hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 Reg.x1) (getGprTag st.rm Reg.x1) with
  | none =>
    rw [hptr] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    exact ⟨readReg64_concrete hag hchk.1, hperm⟩
  | some p =>
    rcases p with ⟨r, off⟩; rw [hptr] at hchk; dsimp only at hchk
    cases hget : st.rm.regions[r]? with
    | none => rw [hget] at hchk; cases hchk
    | some reg =>
      rw [hget] at hchk; dsimp only at hchk
      simp only [Bool.and_eq_true] at hchk
      have hr : r < st.rm.regions.length := Classical.byContradiction fun h => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
      have hreg_eq : st.rm.regions[r] = reg := by
        rw [List.getElem?_eq_getElem hr] at hget; exact Option.some.inj hget
      have hd := List.all_eq_true.mp hdead st.rm.regions[r] (List.getElem_mem hr)
      rw [hreg_eq, hchk.1.1] at hd; cases hd

theorem reloc_errno_ret {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (err : BitVec 64) :
    RelocAgrees
      { fs := (st.fs.writeReg64 Reg.x0 err).advancePC
        rm := setGprTag st.rm Reg.x0 .concrete }
      env ((s.writeReg64 Reg.x0 err).advancePC) ∧
    CellsHavePerm ((st.fs.writeReg64 Reg.x0 err).advancePC).mem ∧
    TagsBounded (setGprTag st.rm Reg.x0 .concrete) ∧
    s.mem.KeepsFrozen ((s.writeReg64 Reg.x0 err).advancePC).mem ∧
    ((s.writeReg64 Reg.x0 err).advancePC).sigMask = s.sigMask ∧
    ((s.writeReg64 Reg.x0 err).advancePC).sigPending = s.sigPending ∧
    ((s.writeReg64 Reg.x0 err).advancePC).sigActions = s.sigActions := by
  have hclean' : CellsHavePerm ((st.fs.writeReg64 Reg.x0 err).advancePC).mem := by
    rw [advancePC_mem, writeReg64_mem]; exact hclean
  exact ⟨relocAgrees_advancePC (relocAgrees_writeX0_concrete hag err), hclean',
    tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _),
    keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩

/-- Soundness of `relocExecRead` against `Arm64.execRead`. -/
theorem relocExecRead_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecRead st = some st') :
    RelocAgrees st' env (execRead s) ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
      s.mem.KeepsFrozen (execRead s).mem ∧
      (execRead s).sigMask = s.sigMask ∧ (execRead s).sigPending = s.sigPending ∧
      (execRead s).sigActions = s.sigActions := by
  unfold relocExecRead at heval; dsimp only at heval
  by_cases htags : (getGprTag st.rm Reg.x0 != .concrete || getGprTag st.rm Reg.x2 != .concrete) = true
  · simp only [htags, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr htags, Bool.false_eq_true, ↓reduceIte] at heval
  have hx0c : getGprTag st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.rm Reg.x0 <;> simp [h] at htags ⊢
  have hx2c : getGprTag st.rm Reg.x2 = .concrete := by
    cases h : getGprTag st.rm Reg.x2 <;> simp [h] at htags ⊢
  have rx0 := readReg32_concrete hag hx0c
  have rx2 := readReg64_concrete hag hx2c
  by_cases hchk : (!checkRelocBuf st.rm (st.fs.readReg64 Reg.x1) (st.fs.readReg64 Reg.x2).toNat) = true
  · simp only [hchk, ↓reduceIte] at heval; nomatch heval
  have hchk_t : checkRelocBuf st.rm (st.fs.readReg64 Reg.x1) (st.fs.readReg64 Reg.x2).toNat = true := by
    cases h : checkRelocBuf st.rm (st.fs.readReg64 Reg.x1) (st.fs.readReg64 Reg.x2).toNat <;> simp [h] at hchk ⊢
  simp only [Bool.eq_false_iff.mpr hchk, Bool.false_eq_true, ↓reduceIte] at heval
  have hva := checkRelocBuf_va_ok hag hchk_t
  have hnot_va_f : decide ((st.fs.readReg64 Reg.x1).toNat + (st.fs.readReg64 Reg.x2).toNat > USER_VA_LIMIT) = false :=
    decide_eq_false (by omega)
  have hnot_va_s : decide ((s.readReg64 Reg.x1).toNat + (st.fs.readReg64 Reg.x2).toNat > USER_VA_LIMIT) = false :=
    decide_eq_false (by omega)
  have herr_simp : ∀ (err : BitVec 64), (err == EFAULT_RET) = false → err.slt 0#64 = true →
      (let ret := ((st.fs.writeReg64 Reg.x0 err).advancePC).readReg64 Reg.x0
       if ret == EFAULT_RET && !st.rm.regions.all (!·.live) then none
       else
         let nRead := if ret.slt 0#64 then 0 else ret.toNat
         some ({ fs := (st.fs.writeReg64 Reg.x0 err).advancePC
                 rm := setGprTag { st.rm with memTags := clearMemTagsLoop st.rm.memTags (st.fs.readReg64 Reg.x1) nRead }
                   Reg.x0 .concrete } : RelocState)) =
      some ({ fs := (st.fs.writeReg64 Reg.x0 err).advancePC
              rm := setGprTag st.rm Reg.x0 .concrete } : RelocState) := by
    intro err hne hslt; dsimp only
    rw [readReg64_advancePC_writeX0, hne, hslt]; rfl
  unfold fastExecRead at heval; dsimp only at heval
  unfold execRead execReadCommon; dsimp only; rw [rx0, rx2]
  simp only [Bool.false_and, Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte]
  by_cases hneg : (st.fs.readReg32 Reg.x0).slt 0#32 = true
  · simp only [hneg, ↓reduceIte] at heval ⊢
    rw [herr_simp (-EBADF) (by decide) (by decide)] at heval
    injection heval with hst; subst hst
    exact reloc_errno_ret hag hclean htb (-EBADF)
  have hneg_f := Bool.eq_false_iff.mpr hneg
  simp only [hneg_f, Bool.false_eq_true, ↓reduceIte] at heval ⊢
  rw [← FastFs.getFd_eq hag.fs]
  cases hfd : st.fs.fs.getFd ((st.fs.readReg32 Reg.x0).zeroExtend 64) with
  | none =>
    rw [hfd] at heval; dsimp only at heval ⊢
    by_cases hlt3 : ((st.fs.readReg32 Reg.x0).zeroExtend 64 < 3#64)
    · simp only [hlt3, ↓reduceIte] at heval; nomatch heval
    · simp only [hlt3, ↓reduceIte] at heval ⊢
      rw [herr_simp (-EBADF) (by decide) (by decide)] at heval
      injection heval with hst; subst hst
      exact reloc_errno_ret hag hclean htb (-EBADF)
  | some desc =>
    rw [hfd] at heval; dsimp only at heval ⊢
    by_cases hdir : (desc.kind == .localDir) = true
    · simp only [hdir, ↓reduceIte] at heval ⊢
      by_cases hcr : (!desc.accMode.canRead) = true
      · simp only [hcr, ↓reduceIte] at heval ⊢
        rw [herr_simp (-EBADF) (by decide) (by decide)] at heval
        injection heval with hst; subst hst
        exact reloc_errno_ret hag hclean htb (-EBADF)
      simp only [Bool.eq_false_iff.mpr hcr, hnot_va_f, Bool.false_eq_true, ↓reduceIte] at heval
      simp only [Bool.eq_false_iff.mpr hcr, Bool.false_eq_true, ↓reduceIte]
      have hnot_va_s' : ¬ ((s.readReg64 Reg.x1).toNat + (st.fs.readReg64 Reg.x2).toNat > USER_VA_LIMIT) := by omega
      simp only [hnot_va_s', ↓reduceIte]
      by_cases hlfs : decide (desc.offset + (st.fs.readReg64 Reg.x2).toNat > MAX_LFS_FILESIZE) = true
      · simp only [hlfs, ↓reduceIte] at heval ⊢
        rw [herr_simp (-EINVAL) (by decide) (by decide)] at heval
        injection heval with hst; subst hst
        exact reloc_errno_ret hag hclean htb (-EINVAL)
      · simp only [Bool.eq_false_iff.mpr hlfs, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        rw [herr_simp (-EISDIR) (by decide) (by decide)] at heval
        injection heval with hst; subst hst
        exact reloc_errno_ret hag hclean htb (-EISDIR)
    simp only [Bool.eq_false_iff.mpr hdir, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hkind : (!(desc.kind == .localFile || desc.kind == .stdio)) = true
    · simp only [hkind, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hkind, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hcr : (!desc.accMode.canRead) = true
    · simp only [hcr, ↓reduceIte] at heval ⊢
      rw [herr_simp (-EBADF) (by decide) (by decide)] at heval
      injection heval with hst; subst hst
      exact reloc_errno_ret hag hclean htb (-EBADF)
    simp only [Bool.eq_false_iff.mpr hcr, hnot_va_f, hnot_va_s, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hlfs : (desc.kind == .localFile && decide (desc.offset + (st.fs.readReg64 Reg.x2).toNat > MAX_LFS_FILESIZE)) = true
    · simp only [hlfs, ↓reduceIte] at heval ⊢
      rw [herr_simp (-EINVAL) (by decide) (by decide)] at heval
      injection heval with hst; subst hst
      exact reloc_errno_ret hag hclean htb (-EINVAL)
    simp only [Bool.eq_false_iff.mpr hlfs, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [← fastFdBytes_eq hag.fs desc]
    set chunk := ((fastFdBytes st.fs.fs desc).drop desc.offset).take (min (st.fs.readReg64 Reg.x2).toNat MAX_RW_COUNT)
    have hchunk_le : chunk.length ≤ (st.fs.readReg64 Reg.x2).toNat :=
      Nat.le_trans (List.length_take_le _ _) (Nat.min_le_left _ _)
    have hchunk_rw : chunk.length ≤ MAX_RW_COUNT :=
      Nat.le_trans (List.length_take_le _ _) (Nat.min_le_right _ _)
    by_cases hcw : st.fs.mem.canWrite (st.fs.readReg64 Reg.x1) chunk.length = true
    · simp only [hcw, ↓reduceIte] at heval
      obtain ⟨hcw_s, hwrap, hmem_upd⟩ := checkRelocBuf_write hag hchunk_le hchk_t hcw
      simp only [hcw_s, ↓reduceIte]
      have hret_eq : ((((st.fs.setMem (st.fs.mem.writeBytes (st.fs.readReg64 Reg.x1) chunk)).setFs
          ((st.fs.setMem (st.fs.mem.writeBytes (st.fs.readReg64 Reg.x1) chunk)).fs.setFd
            ((st.fs.readReg32 Reg.x0).zeroExtend 64)
            (some { desc with offset := desc.offset + chunk.length }))).writeReg64
          Reg.x0 (BitVec.ofNat 64 chunk.length)).advancePC).readReg64 Reg.x0 =
          BitVec.ofNat 64 chunk.length := readReg64_advancePC_writeX0 _ _
      have hne_ef : (BitVec.ofNat 64 chunk.length == EFAULT_RET) = false := by
        apply beq_false_of_ne; intro h
        have h1 := congrArg BitVec.toNat h
        have hmax : MAX_RW_COUNT = 0x7ffff000 := rfl
        have hef : EFAULT_RET.toNat = 2 ^ 64 - 14 := by decide
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hef] at h1; omega
      have hnslt : (BitVec.ofNat 64 chunk.length).slt 0#64 = false := by
        have hmax : MAX_RW_COUNT = 0x7ffff000 := rfl
        rw [BitVec.slt, show (0#64 : BitVec 64).toInt = 0 from rfl, BitVec.toInt_eq_toNat_cond,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        simp only [show 2 * chunk.length < 2 ^ 64 by omega, ↓reduceIte]
        exact decide_eq_false (by omega)
      have htonat : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := by
        have hmax : MAX_RW_COUNT = 0x7ffff000 := rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hret_eq, hne_ef, hnslt, htonat] at heval
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      have hfs_ag : ((st.fs.setMem (st.fs.mem.writeBytes (st.fs.readReg64 Reg.x1) chunk)).fs.setFd
          ((st.fs.readReg32 Reg.x0).zeroExtend 64)
          (some { desc with offset := desc.offset + chunk.length })).Agrees
          ((s.setMem (s.mem.writeBytes (s.readReg64 Reg.x1) chunk)).fs.setFd
            ((st.fs.readReg32 Reg.x0).zeroExtend 64)
            (some { desc with offset := desc.offset + chunk.length })) := by
        rw [fastState_setMem_eq]; exact FastFs.setFd_agrees hag.fs _ _
      have hres := relocAgrees_advancePC
        (relocAgrees_writeX0_concrete (relocAgrees_setFs hmem_upd hfs_ag) (BitVec.ofNat 64 chunk.length))
      dsimp only at hres
      have hclean' : CellsHavePerm
          ((((st.fs.setMem (st.fs.mem.writeBytes (st.fs.readReg64 Reg.x1) chunk)).setFs
            ((st.fs.setMem (st.fs.mem.writeBytes (st.fs.readReg64 Reg.x1) chunk)).fs.setFd
              ((st.fs.readReg32 Reg.x0).zeroExtend 64)
              (some { desc with offset := desc.offset + chunk.length }))).writeReg64
            Reg.x0 (BitVec.ofNat 64 chunk.length)).advancePC).mem := by
        rw [advancePC_mem, writeReg64_mem, setFs_mem, setMem_mem]
        exact cellsHavePerm_writeBytes hclean hwrap hcw
      have htb' := tagsBounded_setGprTag (tagsBounded_clearMemTagsLoop htb hwrap) Reg.x0
        (regTagBounded_concrete _)
      exact ⟨hres, hclean', htb', keepsFrozen_writeBytes chunk hcw_s, rfl, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hcw, Bool.false_eq_true, ↓reduceIte] at heval
      by_cases hcw1 : (!st.fs.mem.canWrite (st.fs.readReg64 Reg.x1) 1) = true
      · simp only [hcw1, ↓reduceIte] at heval
        rw [readReg64_advancePC_writeX0] at heval
        by_cases hdead : st.rm.regions.all (!·.live) = true
        · simp only [hdead, beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            show EFAULT_RET.slt 0#64 = true from by decide, ↓reduceIte, clearMemTagsLoop,
            Option.some.injEq] at heval
          subst heval
          obtain ⟨rx1, hperm⟩ := checkRelocBuf_all_dead hag hchk_t hdead
          have hcw_eq : ∀ n, st.fs.mem.canWrite (st.fs.readReg64 Reg.x1) n =
              s.mem.canWrite (s.readReg64 Reg.x1) n := fun n => by
            rw [rx1, FastMem.canWrite_eq (fmToMemory_agrees st.fs.mem)]
            exact allPerm_eq_of_range (fun k _ => hperm _)
          rw [← hcw_eq chunk.length, ← hcw_eq 1]
          simp only [Bool.eq_false_iff.mpr hcw, hcw1, Bool.false_eq_true, ↓reduceIte]
          exact reloc_errno_ret hag hclean htb EFAULT_RET
        · simp only [Bool.eq_false_iff.mpr hdead, beq_self_eq_true, Bool.not_false, Bool.and_true,
            ↓reduceIte] at heval; nomatch heval
      · simp only [Bool.eq_false_iff.mpr hcw1, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallRead
