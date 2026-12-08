/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Syscalls.Mm.Mmap
public import BugInjection.Proofs.Spec.CliExec.PlacedExecBatched
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux

import BugInjection.Proofs.Spec.CliExec.SyscallSoundnessPlaced
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBrk

open Arm64 (State Mem Reg pageAlignUp USER_VA_LIMIT BRK_GUARD_GAP execBrk)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls (fastExecBrk fastSetBrk
  fastSetPhysMemAvail)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecBatched (fastExecBrkB fastExecBrk_eq_batched)
open Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced (keepsFrozen_mapZero
  keepsFrozen_unmapNonFrozen)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (withForcedExecStatus_eq withForcedNat_eq
  withForcedBV_eq)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (BASE_VA_LIMIT RelocState getGprTag setGprTag
  clearMemTagLines cellAgrees_concrete_iff RelocAgrees)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (fmToMemory fmToMemory_agrees
  CellsHavePerm TagsBounded regTagBounded_concrete bv64_sub_toNat_lt_iff advancePC_pc_beq_false
  getMemByteTag_clearMemTagLines tagsBounded_setGprTag tagsBounded_clearMemTagLines
  readReg64_concrete relocAgrees_advancePC relocAgrees_writeX0_concrete relocAgrees_setStatus
  relocAgrees_setBrk relocAgrees_setPhysMemAvail relocAgrees_of_empty_mem_upd
  perm_eq_of_cellAgrees cellAgrees_of_all_dead)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf (allPerm_eq_of_range
  countPerm_eq_of_range allPerm_get cellsHavePerm_mapZero cellsHavePerm_unmapNonFrozen)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed (keepsFrozen_refl_mem
  fastSetPhysMemAvail_mem fastSetPhysMemAvail_pc fastSetBrk_mem fastSetBrk_pc
  writeReg64_mem writeReg64_pc advancePC_mem setStatus_mem setMem_mem setMem_pc)

public section

/-- `SYS_brk` (`214`) evaluator on `RelocState`. -/
@[expose] def relocExecBrk (st : RelocState) : Option RelocState :=
  if !st.rm.regions.isEmpty || getGprTag st.rm Reg.x0 != .concrete then none
  else
    let addr := st.fs.readReg64 Reg.x0
    let oldPage := pageAlignUp st.fs.brk.toNat
    let newPage := pageAlignUp addr.toNat
    if !(addr == 0#64 || addr.ult st.fs.brkStart) && decide (oldPage < newPage) &&
        !decide (newPage ≤ BASE_VA_LIMIT) then
      none
    else
      match fastExecBrkB st.fs with
      | none => none
      | some fs' =>
        if fs'.pc == st.fs.pc then
          some { fs := fs', rm := st.rm }
        else
          let mt' :=
            if !(addr == 0#64 || addr.ult st.fs.brkStart) && decide (oldPage < newPage) &&
                fs'.brk != st.fs.brk then
              clearMemTagLines st.rm.memTags (oldPage / 64) ((newPage - oldPage) / 64)
            else
              st.rm.memTags
          some { fs := fs', rm := setGprTag { st.rm with memTags := mt' } Reg.x0 .concrete }

/-- Soundness of `relocExecBrk` against `Arm64.execBrk`. -/
theorem relocExecBrk_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecBrk st = some st') :
    RelocAgrees st' env (execBrk s) ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
      s.mem.KeepsFrozen (execBrk s).mem ∧
      (execBrk s).sigMask = s.sigMask ∧ (execBrk s).sigPending = s.sigPending ∧
      (execBrk s).sigActions = s.sigActions := by
  unfold relocExecBrk at heval; dsimp only at heval
  by_cases hguard : (!st.rm.regions.isEmpty || getGprTag st.rm Reg.x0 != .concrete) = true
  · simp only [hguard, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hguard, Bool.false_eq_true, ↓reduceIte] at heval
  have hempty : st.rm.regions = [] := by cases hr : st.rm.regions <;> simp [hr] at hguard ⊢
  have hx0c : getGprTag st.rm Reg.x0 = .concrete := by
    cases h : getGprTag st.rm Reg.x0 <;> simp [h] at hguard ⊢
  have rx0 := readReg64_concrete hag hx0c
  rw [← fastExecBrk_eq_batched] at heval
  unfold fastExecBrk at heval; dsimp only at heval
  set addr := st.fs.readReg64 Reg.x0
  set oldPage := pageAlignUp st.fs.brk.toNat
  set newPage := pageAlignUp addr.toNat
  by_cases hgrow_lim : (!(addr == 0#64 || addr.ult st.fs.brkStart) && decide (oldPage < newPage) &&
      !decide (newPage ≤ BASE_VA_LIMIT)) = true
  · simp only [hgrow_lim, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hgrow_lim, Bool.false_eq_true, ↓reduceIte] at heval
  have hdead : st.rm.regions.all (!·.live) = true := by simp [hempty]
  have hperm_eq : ∀ a, (fmToMemory st.fs.mem).perm a = s.mem.perm a := fun a =>
    (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hag hdead a)).1
  have htb_x0 : TagsBounded (setGprTag st.rm Reg.x0 .concrete) :=
    tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _)
  by_cases hc : (addr == 0#64 || addr.ult st.fs.brkStart) = true
  · simp only [hc, ↓reduceIte] at heval
    have hpc0 : ((st.fs.writeReg64 Reg.x0 st.fs.brk).advancePC.pc == st.fs.pc) = false :=
      advancePC_pc_beq_false (writeReg64_pc _ _ _)
    simp only [hpc0, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at heval; subst heval
    have hexec : execBrk s = (s.writeReg64 Reg.x0 st.fs.brk).advancePC := by
      unfold execBrk; dsimp only; rw [rx0, ← hag.brkStart, ← hag.brk]; simp only [hc, ↓reduceIte]
    rw [hexec]
    have hclean' : CellsHavePerm ((st.fs.writeReg64 Reg.x0 st.fs.brk).advancePC.mem) := by
      rw [advancePC_mem, writeReg64_mem]; exact hclean
    exact ⟨relocAgrees_advancePC (relocAgrees_writeX0_concrete hag st.fs.brk), hclean', htb_x0,
      keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
  have hc_f := Bool.eq_false_iff.mpr hc
  simp only [hc_f, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases heq : (newPage == oldPage) = true
  · simp only [heq, ↓reduceIte] at heval
    have hlt_f : decide (oldPage < newPage) = false := by
      have h1 : newPage = oldPage := eq_of_beq heq; simp [h1]
    have hpc0 : (((fastSetBrk st.fs addr).writeReg64 Reg.x0 addr).advancePC.pc == st.fs.pc) = false :=
      advancePC_pc_beq_false (by rw [writeReg64_pc, fastSetBrk_pc])
    simp only [hpc0, hlt_f, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at heval; subst heval
    have hexec : execBrk s = ((s.setBrk addr).writeReg64 Reg.x0 addr).advancePC := by
      unfold execBrk; dsimp only; rw [rx0, ← hag.brkStart, ← hag.brk]
      have heq' : (pageAlignUp addr.toNat == pageAlignUp st.fs.brk.toNat) = true := heq
      simp only [hc_f, heq', Bool.false_eq_true, ↓reduceIte]
    rw [hexec]
    have hclean' : CellsHavePerm (((fastSetBrk st.fs addr).writeReg64 Reg.x0 addr).advancePC.mem) := by
      rw [advancePC_mem, writeReg64_mem, fastSetBrk_mem]; exact hclean
    have hres := relocAgrees_advancePC (relocAgrees_writeX0_concrete (relocAgrees_setBrk hag addr) addr)
    dsimp only at hres
    exact ⟨hres, hclean', htb_x0, keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
  have heq_f := Bool.eq_false_iff.mpr heq
  have heq_f' : (pageAlignUp addr.toNat == pageAlignUp st.fs.brk.toNat) = false := heq_f
  simp only [heq_f, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hlt : newPage < oldPage
  · simp only [decide_eq_true hlt, ↓reduceIte] at heval
    have hlt_f : decide (oldPage < newPage) = false := decide_eq_false (by omega)
    let shrinkBase := BitVec.ofNat 64 newPage
    let shrinkBytes := oldPage - newPage
    have hcm_eq : st.fs.mem.canMap shrinkBase shrinkBytes = s.mem.canMap shrinkBase shrinkBytes := by
      rw [FastMem.canMap_eq (fmToMemory_agrees st.fs.mem)]
      exact allPerm_eq_of_range (fun k _ => hperm_eq _)
    have hall_eq : st.fs.mem.allPerm (fun p => !p.frozen) shrinkBase shrinkBytes =
        s.mem.allPerm (fun p => !p.frozen) shrinkBase shrinkBytes := by
      rw [FastMem.allPerm_eq (fmToMemory_agrees st.fs.mem)]
      exact allPerm_eq_of_range (fun k _ => hperm_eq _)
    have hcrw_eq : st.fs.mem.countRw shrinkBase shrinkBytes = s.mem.countRw shrinkBase shrinkBytes := by
      rw [FastMem.countRw_eq (fmToMemory_agrees st.fs.mem)]
      exact countPerm_eq_of_range (fun k _ => hperm_eq _)
    by_cases hcm : st.fs.mem.canMap (BitVec.ofNat 64 newPage) (oldPage - newPage) = true
    · simp only [hcm, ↓reduceIte] at heval
      have hpc0 : ((st.fs.writeReg64 Reg.x0 st.fs.brk).advancePC.pc == st.fs.pc) = false :=
        advancePC_pc_beq_false (writeReg64_pc _ _ _)
      simp only [hpc0, hlt_f, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at heval; subst heval
      have hexec : execBrk s = (s.writeReg64 Reg.x0 st.fs.brk).advancePC := by
        unfold execBrk; dsimp only; rw [rx0, ← hag.brkStart, ← hag.brk]
        have hlt' : pageAlignUp addr.toNat < pageAlignUp st.fs.brk.toNat := hlt
        have hcm_s : s.mem.canMap (BitVec.ofNat 64 (pageAlignUp addr.toNat))
            (pageAlignUp st.fs.brk.toNat - pageAlignUp addr.toNat) = true := hcm_eq ▸ hcm
        simp only [hc_f, heq_f', hlt', hcm_s, Bool.false_eq_true, ↓reduceIte]
      rw [hexec]
      have hclean' : CellsHavePerm ((st.fs.writeReg64 Reg.x0 st.fs.brk).advancePC.mem) := by
        rw [advancePC_mem, writeReg64_mem]; exact hclean
      exact ⟨relocAgrees_advancePC (relocAgrees_writeX0_concrete hag st.fs.brk), hclean', htb_x0,
        keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
    have hcm_f := Bool.eq_false_iff.mpr hcm
    simp only [hcm_f, Bool.false_eq_true, ↓reduceIte] at heval
    by_cases hfr : (!st.fs.mem.allPerm (fun p => !p.frozen) (BitVec.ofNat 64 newPage) (oldPage - newPage)) = true
    · simp only [hfr, ↓reduceIte] at heval; nomatch heval
    have hfr_f := Bool.eq_false_iff.mpr hfr
    simp only [hfr_f, Bool.false_eq_true, ↓reduceIte] at heval
    by_cases hold_lim : oldPage ≤ USER_VA_LIMIT
    · simp only [decide_eq_true hold_lim, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
      have hpc0 : (((fastSetPhysMemAvail
          ((fastSetBrk st.fs addr).setMem (st.fs.mem.unmapNonFrozen (BitVec.ofNat 64 newPage) (oldPage - newPage)))
          (st.fs.physMemAvail + st.fs.mem.countRw (BitVec.ofNat 64 newPage) (oldPage - newPage))).writeReg64
          Reg.x0 addr).advancePC.pc == st.fs.pc) = false :=
        advancePC_pc_beq_false (by rw [writeReg64_pc, fastSetPhysMemAvail_pc, setMem_pc, fastSetBrk_pc])
      simp only [hpc0, hlt_f, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at heval; subst heval
      have hexec : execBrk s =
          ((((s.setBrk addr).setMem (s.mem.unmapNonFrozen shrinkBase shrinkBytes)).setPhysMemAvail
            (s.physMemAvail + s.mem.countRw shrinkBase shrinkBytes)).writeReg64 Reg.x0 addr).advancePC := by
        unfold execBrk; dsimp only; rw [rx0, ← hag.brkStart, ← hag.brk]
        have hlt' : pageAlignUp addr.toNat < pageAlignUp st.fs.brk.toNat := hlt
        have hcm_sf : s.mem.canMap (BitVec.ofNat 64 (pageAlignUp addr.toNat))
            (pageAlignUp st.fs.brk.toNat - pageAlignUp addr.toNat) = false := hcm_eq ▸ hcm_f
        have hfr_sf : (!s.mem.allPerm (fun p => !p.frozen) (BitVec.ofNat 64 (pageAlignUp addr.toNat))
            (pageAlignUp st.fs.brk.toNat - pageAlignUp addr.toNat)) = false := by
          change (!s.mem.allPerm (fun p => !p.frozen) shrinkBase shrinkBytes) = false
          rw [← hall_eq]; exact hfr_f
        simp only [hc_f, heq_f', hlt', hcm_sf, hfr_sf, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hexec]
      have hbrk_ag := relocAgrees_setBrk hag addr
      have hmem_upd : RelocAgrees
          { fs := (fastSetBrk st.fs addr).setMem (st.fs.mem.unmapNonFrozen shrinkBase shrinkBytes)
            rm := st.rm }
          env ((s.setBrk addr).setMem (s.mem.unmapNonFrozen shrinkBase shrinkBytes)) := by
        have h1 : st.rm = { st.rm with memTags := st.rm.memTags } := rfl
        rw [h1]
        apply relocAgrees_of_empty_mem_upd hbrk_ag hempty
        · intro a ha
          rw [FastMem.unmapNonFrozen_agrees (fmToMemory_agrees st.fs.mem) shrinkBase shrinkBytes a]
          unfold Mem.unmapNonFrozen; dsimp only
          split
          · rfl
          · exact Classical.byContradiction fun hne => by
              obtain ⟨r, hr, _⟩ := hag.canonValid.upper_only_live a ha hne
              rw [hempty] at hr; nomatch hr
        · intro a ha
          unfold Mem.unmapNonFrozen; dsimp only
          split
          · rfl
          · exact hag.memAgrees.non_region_upper a (fun _ hr => by rw [hempty] at hr; nomatch hr) ha
        · intro a ha
          rw [FastMem.unmapNonFrozen_agrees (fmToMemory_agrees st.fs.mem) shrinkBase shrinkBytes a]
          unfold Mem.unmapNonFrozen; dsimp only; rw [hperm_eq]
          split
          · trivial
          · exact hag.memAgrees.non_region_base a (fun _ hr => by rw [hempty] at hr; nomatch hr) ha
      have hpa := relocAgrees_setPhysMemAvail hmem_upd
        (p1 := st.fs.physMemAvail + st.fs.mem.countRw shrinkBase shrinkBytes)
        (p2 := s.physMemAvail + s.mem.countRw shrinkBase shrinkBytes)
        (by rw [hag.physMemAvail, hcrw_eq])
      have hres := relocAgrees_advancePC (relocAgrees_writeX0_concrete hpa addr)
      dsimp only at hres
      have hclean' : CellsHavePerm
          ((((fastSetBrk st.fs addr).setMem (st.fs.mem.unmapNonFrozen shrinkBase shrinkBytes) |>
            fun x => fastSetPhysMemAvail x (st.fs.physMemAvail + st.fs.mem.countRw shrinkBase shrinkBytes)).writeReg64
            Reg.x0 addr).advancePC.mem) := by
        rw [advancePC_mem, writeReg64_mem, fastSetPhysMemAvail_mem, setMem_mem]
        exact cellsHavePerm_unmapNonFrozen hclean shrinkBase shrinkBytes
      exact ⟨hres, hclean', htb_x0, keepsFrozen_unmapNonFrozen s.mem shrinkBase shrinkBytes,
        rfl, rfl, rfl⟩
    · simp only [decide_eq_false hold_lim, Bool.not_false, ↓reduceIte] at heval; nomatch heval
  -- Grow branch (`oldPage < newPage`)
  simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte] at heval
  have hgt : oldPage < newPage := by
    have : newPage ≠ oldPage := fun h => heq (beq_iff_eq.mpr h); omega
  have hnew_base : newPage ≤ BASE_VA_LIMIT :=
    Classical.byContradiction fun h => hgrow_lim (by simp [hc_f, hgt, h])
  let growBytes := newPage - oldPage
  have hlt' : ¬ (pageAlignUp addr.toNat < pageAlignUp st.fs.brk.toNat) := hlt
  have hcm_eq : st.fs.mem.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + BRK_GUARD_GAP) =
      s.mem.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + BRK_GUARD_GAP) := by
    rw [FastMem.canMap_eq (fmToMemory_agrees st.fs.mem)]
    exact allPerm_eq_of_range (fun k _ => hperm_eq _)
  by_cases hg1 : ((!decide (newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT)) ||
      (!st.fs.mem.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + BRK_GUARD_GAP))) = true
  · simp only [hg1, ↓reduceIte] at heval
    have hpc0 : ((st.fs.writeReg64 Reg.x0 st.fs.brk).advancePC.pc == st.fs.pc) = false :=
      advancePC_pc_beq_false (writeReg64_pc _ _ _)
    have hbrk_same : ((st.fs.writeReg64 Reg.x0 st.fs.brk).advancePC.brk != st.fs.brk) = false := by
      rcases st.fs with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, st0, sg⟩
      simp only [FastState.advancePC, FastState.setPC, FastState.writeReg64]
      split <;> simp
    simp only [hpc0, hbrk_same, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at heval; subst heval
    have hexec : execBrk s = (s.writeReg64 Reg.x0 st.fs.brk).advancePC := by
      unfold execBrk; dsimp only; rw [rx0, ← hag.brkStart, ← hag.brk]
      have hg1_s : ((!decide (pageAlignUp addr.toNat + BRK_GUARD_GAP ≤ USER_VA_LIMIT)) ||
          (!s.mem.canMap (BitVec.ofNat 64 (pageAlignUp st.fs.brk.toNat))
            (pageAlignUp addr.toNat - pageAlignUp st.fs.brk.toNat + BRK_GUARD_GAP))) = true := by
        change ((!decide (newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT)) ||
          (!s.mem.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + BRK_GUARD_GAP))) = true
        rw [← hcm_eq]; exact hg1
      simp only [hc_f, heq_f', hlt', hg1_s, Bool.false_eq_true, ↓reduceIte]
    rw [hexec]
    have hclean' : CellsHavePerm ((st.fs.writeReg64 Reg.x0 st.fs.brk).advancePC.mem) := by
      rw [advancePC_mem, writeReg64_mem]; exact hclean
    exact ⟨relocAgrees_advancePC (relocAgrees_writeX0_concrete hag st.fs.brk), hclean', htb_x0,
      keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
  have hg1_f := Bool.eq_false_iff.mpr hg1
  simp only [hg1_f, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hoom : (!decide (newPage - oldPage ≤ st.fs.physMemAvail)) = true
  · simp only [hoom, ↓reduceIte] at heval
    have hpc_same : ((st.fs.setStatus .OutOfMemory).pc == st.fs.pc) = true := by
      unfold FastState.setStatus; rw [withForcedExecStatus_eq, FastState.withFields_eq]; simp
    simp only [hpc_same, ↓reduceIte, Option.some.injEq] at heval; subst heval
    have hexec : execBrk s = s.setStatus .OutOfMemory := by
      unfold execBrk; dsimp only; rw [rx0, ← hag.brkStart, ← hag.brk]
      have hg1_sf : ((!decide (pageAlignUp addr.toNat + BRK_GUARD_GAP ≤ USER_VA_LIMIT)) ||
          (!s.mem.canMap (BitVec.ofNat 64 (pageAlignUp st.fs.brk.toNat))
            (pageAlignUp addr.toNat - pageAlignUp st.fs.brk.toNat + BRK_GUARD_GAP))) = false := by
        change ((!decide (newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT)) ||
          (!s.mem.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + BRK_GUARD_GAP))) = false
        rw [← hcm_eq]; exact hg1_f
      have hoom_s : (!decide (pageAlignUp addr.toNat - pageAlignUp st.fs.brk.toNat ≤ s.physMemAvail)) = true := by
        change (!decide (newPage - oldPage ≤ s.physMemAvail)) = true
        rw [← hag.physMemAvail]; exact hoom
      simp only [hc_f, heq_f', hlt', hg1_sf, hoom_s, Bool.false_eq_true, ↓reduceIte]
    rw [hexec]
    have hclean' : CellsHavePerm (st.fs.setStatus .OutOfMemory).mem := by
      rw [setStatus_mem]; exact hclean
    exact ⟨relocAgrees_setStatus hag .OutOfMemory, hclean', htb,
      keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
  have hoom_f := Bool.eq_false_iff.mpr hoom
  simp only [hoom_f, Bool.false_eq_true, ↓reduceIte] at heval
  have hpc0 : (((fastSetPhysMemAvail
      ((fastSetBrk st.fs addr).setMem (st.fs.mem.mapZero (BitVec.ofNat 64 oldPage) (newPage - oldPage)))
      (st.fs.physMemAvail - (newPage - oldPage))).writeReg64
      Reg.x0 addr).advancePC.pc == st.fs.pc) = false :=
    advancePC_pc_beq_false (by rw [writeReg64_pc, fastSetPhysMemAvail_pc, setMem_pc, fastSetBrk_pc])
  have hbrk_ne : (((fastSetPhysMemAvail
      ((fastSetBrk st.fs addr).setMem (st.fs.mem.mapZero (BitVec.ofNat 64 oldPage) (newPage - oldPage)))
      (st.fs.physMemAvail - (newPage - oldPage))).writeReg64
      Reg.x0 addr).advancePC.brk != st.fs.brk) = true := by
    apply bne_iff_ne.mpr
    have h1 : (((fastSetPhysMemAvail
        ((fastSetBrk st.fs addr).setMem (st.fs.mem.mapZero (BitVec.ofNat 64 oldPage) (newPage - oldPage)))
        (st.fs.physMemAvail - (newPage - oldPage))).writeReg64
        Reg.x0 addr).advancePC.brk) = addr := by
      unfold fastSetBrk fastSetPhysMemAvail
      rw [withForcedBV_eq, FastState.withFields_eq, withForcedNat_eq]
      rcases st.fs with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, st0, sg⟩
      cases m.mapZero (BitVec.ofNat 64 oldPage) (newPage - oldPage)
      simp only [FastState.advancePC, FastState.setPC, FastState.writeReg64, FastState.setMem]
      split <;> rfl
    rw [h1]; intro heq_b; dsimp only [oldPage, newPage] at hgt; rw [heq_b] at hgt
    exact Nat.lt_irrefl _ hgt
  simp only [hpc0, Bool.not_false, decide_eq_true hgt, hbrk_ne, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval; subst heval
  have hexec : execBrk s =
      ((((s.setBrk addr).setMem (s.mem.mapZero (BitVec.ofNat 64 oldPage) growBytes)).setPhysMemAvail
        (s.physMemAvail - growBytes)).writeReg64 Reg.x0 addr).advancePC := by
    unfold execBrk; dsimp only; rw [rx0, ← hag.brkStart, ← hag.brk]
    have hg1_sf : ((!decide (pageAlignUp addr.toNat + BRK_GUARD_GAP ≤ USER_VA_LIMIT)) ||
        (!s.mem.canMap (BitVec.ofNat 64 (pageAlignUp st.fs.brk.toNat))
          (pageAlignUp addr.toNat - pageAlignUp st.fs.brk.toNat + BRK_GUARD_GAP))) = false := by
      change ((!decide (newPage + BRK_GUARD_GAP ≤ USER_VA_LIMIT)) ||
        (!s.mem.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + BRK_GUARD_GAP))) = false
      rw [← hcm_eq]; exact hg1_f
    have hoom_sf : (!decide (pageAlignUp addr.toNat - pageAlignUp st.fs.brk.toNat ≤ s.physMemAvail)) = false := by
      change (!decide (newPage - oldPage ≤ s.physMemAvail)) = false
      rw [← hag.physMemAvail]; exact hoom_f
    simp only [hc_f, heq_f', hlt', hg1_sf, hoom_sf, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hexec]
  have hbase_lt64 : BASE_VA_LIMIT < 2 ^ 64 := by decide
  have hold_nat : (BitVec.ofNat 64 oldPage).toNat = oldPage := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hwrap : (BitVec.ofNat 64 oldPage).toNat + growBytes ≤ 2 ^ 64 := by omega
  have hold_mod : oldPage % 4096 = 0 := Nat.mul_mod_left _ _
  have hnew_mod : newPage % 4096 = 0 := Nat.mul_mod_left _ _
  have hlin : oldPage / 64 + growBytes / 64 ≤ 2 ^ 58 := by omega
  have hline_iff : ∀ a : BitVec 64,
      (oldPage / 64 ≤ a.toNat / 64 ∧ a.toNat / 64 < oldPage / 64 + growBytes / 64) ↔
      (oldPage ≤ a.toNat ∧ a.toNat < oldPage + growBytes) := by
    intro a; omega
  have hbrk_ag := relocAgrees_setBrk hag addr
  have hmem_upd : RelocAgrees
      { fs := (fastSetBrk st.fs addr).setMem (st.fs.mem.mapZero (BitVec.ofNat 64 oldPage) growBytes)
        rm := { st.rm with memTags := clearMemTagLines st.rm.memTags (oldPage / 64) (growBytes / 64) } }
      env ((s.setBrk addr).setMem (s.mem.mapZero (BitVec.ofNat 64 oldPage) growBytes)) := by
    apply relocAgrees_of_empty_mem_upd hbrk_ag hempty
    · intro a ha
      rw [FastMem.mapZero_agrees (fmToMemory_agrees st.fs.mem) (BitVec.ofNat 64 oldPage) growBytes a]
      unfold Mem.mapZero; dsimp only; simp only [bv64_sub_toNat_lt_iff hwrap, hold_nat]
      have hnot : ¬ (oldPage ≤ a.toNat ∧ a.toNat < oldPage + growBytes) := by omega
      simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact Classical.byContradiction fun hne => by
        obtain ⟨r, hr, _⟩ := hag.canonValid.upper_only_live a ha hne
        rw [hempty] at hr; nomatch hr
    · intro a ha
      unfold Mem.mapZero; dsimp only; simp only [bv64_sub_toNat_lt_iff hwrap, hold_nat]
      have hnot : ¬ (oldPage ≤ a.toNat ∧ a.toNat < oldPage + growBytes) := by omega
      simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hag.memAgrees.non_region_upper a (fun _ hr => by rw [hempty] at hr; nomatch hr) ha
    · intro a ha
      rw [FastMem.mapZero_agrees (fmToMemory_agrees st.fs.mem) (BitVec.ofNat 64 oldPage) growBytes a]
      simp only [getMemByteTag_clearMemTagLines _ _ _ hlin, hline_iff]
      unfold Mem.mapZero; dsimp only; simp only [bv64_sub_toNat_lt_iff hwrap, hold_nat, hperm_eq]
      by_cases hin : oldPage ≤ a.toNat ∧ a.toNat < oldPage + growBytes
      · have hcm_s : s.mem.canMap (BitVec.ofNat 64 oldPage) (growBytes + BRK_GUARD_GAP) = true := by
          change s.mem.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + BRK_GUARD_GAP) = true
          rw [← hcm_eq]
          cases h : st.fs.mem.canMap (BitVec.ofNat 64 oldPage) (newPage - oldPage + BRK_GUARD_GAP) <;>
            simp [h] at hg1 ⊢
        have hk : a.toNat - oldPage < growBytes + BRK_GUARD_GAP := by omega
        have heq : BitVec.ofNat 64 oldPage + BitVec.ofNat 64 (a.toNat - oldPage) = a := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hold_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
        have hunm := allPerm_get hcm_s hk; rw [heq] at hunm
        simp [hin, hunm, cellAgrees_concrete_iff]
      · simp only [hin, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hag.memAgrees.non_region_base a (fun _ hr => by rw [hempty] at hr; nomatch hr) ha
  have hpa := relocAgrees_setPhysMemAvail hmem_upd
    (p1 := st.fs.physMemAvail - growBytes) (p2 := s.physMemAvail - growBytes)
    (by rw [hag.physMemAvail])
  have hres := relocAgrees_advancePC (relocAgrees_writeX0_concrete hpa addr)
  dsimp only at hres
  have hclean' : CellsHavePerm
      ((((fastSetBrk st.fs addr).setMem (st.fs.mem.mapZero (BitVec.ofNat 64 oldPage) growBytes) |>
        fun x => fastSetPhysMemAvail x (st.fs.physMemAvail - growBytes)).writeReg64
        Reg.x0 addr).advancePC.mem) := by
    rw [advancePC_mem, writeReg64_mem, fastSetPhysMemAvail_mem, setMem_mem]
    exact cellsHavePerm_mapZero hclean (BitVec.ofNat 64 oldPage) growBytes
  have htb' := tagsBounded_setGprTag (tagsBounded_clearMemTagLines htb hlin) Reg.x0
    (regTagBounded_concrete _)
  exact ⟨hres, hclean', htb', keepsFrozen_mapZero s.mem (BitVec.ofNat 64 oldPage) growBytes,
    rfl, rfl, rfl⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBrk
