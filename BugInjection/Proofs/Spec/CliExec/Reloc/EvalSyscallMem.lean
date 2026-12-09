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

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMem

open Arm64 (State Mem Perm Reg pageAlignUp PAGE_SIZE USER_VA_LIMIT EINVAL
  untaggedAddr execMunmap)
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls (fastExecMunmap fastSetPhysMemAvail)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecBatched (fastExecMunmapB
  fastExecMunmap_eq_batched)
open Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced (keepsFrozen_unmapNonFrozen)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (BASE_VA_LIMIT RegTag RelocState
  getGprTag setGprTag clearMemTagLines InRealRegion RelocAgrees)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (fmToMemory fmToMemory_agrees
  CellsHavePerm TagsBounded regTagBounded_concrete bv64_add_ofNat_assoc bv64_toNat_add_ofNat
  bv64_add_sub_cancel bv64_sub_toNat_lt_iff untaggedAddr_of_lt_2_48
  getMemByteTag_clearMemTagLines tagsBounded_setGprTag tagsBounded_clearMemTagLines
  readReg64_concrete readReg64_asWholePtr relocAgrees_advancePC relocAgrees_writeX0_concrete
  relocAgrees_setPhysMemAvail relocAgrees_of_empty_mem_upd perm_eq_of_cellAgrees
  cellAgrees_of_all_dead)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf (allPerm_eq_of_range
  countPerm_eq_of_range allPerm_get cellsHavePerm_unmapNonFrozen fastState_setMem_eq)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed (keepsFrozen_refl_mem
  fastSetPhysMemAvail_mem writeReg64_mem advancePC_mem setMem_mem)

public section

/-- `SYS_munmap` (`215`) evaluator on `RelocState`. -/
@[expose] def relocExecMunmap (st : RelocState) : Option RelocState :=
  if getGprTag st.rm Reg.x1 != .concrete then none
  else
    let x0 := st.fs.readReg64 Reg.x0
    let len := (st.fs.readReg64 Reg.x1).toNat
    let size := pageAlignUp len
    match RegTag.asWholePtr st.rm.regions x0 (getGprTag st.rm Reg.x0) with
    | some (r, off) =>
      match st.rm.regions[r]? with
      | some reg =>
        if reg.live && off == 0#64 && x0 == reg.canonBase && len != 0 && size == reg.size then
          let fm' := st.fs.mem.unmapNonFrozenB reg.canonBase reg.size
          let fs' := ((fastSetPhysMemAvail (st.fs.setMem fm')
            (st.fs.physMemAvail + reg.size)).writeReg64 Reg.x0 0#64).advancePC
          let mt' := clearMemTagLines st.rm.memTags (reg.canonBase.toNat / 64) (reg.size / 64)
          let rm' := setGprTag
            { st.rm with
              memTags := mt'
              regions := st.rm.regions.set r { reg with live := false } }
            Reg.x0 .concrete
          some { fs := fs', rm := rm' }
        else none
      | none => none
    | none =>
      if getGprTag st.rm Reg.x0 != .concrete || !st.rm.regions.isEmpty then none
      else
        let addr := untaggedAddr x0
        if addr.toNat % PAGE_SIZE != 0 || len == 0 || !decide (addr.toNat + size ≤ 2 ^ 48) then
          some { fs := (st.fs.writeReg64 Reg.x0 (-EINVAL)).advancePC
                 rm := setGprTag st.rm Reg.x0 .concrete }
        else if !decide (addr.toNat + size ≤ BASE_VA_LIMIT) then
          none
        else
          match fastExecMunmapB st.fs with
          | none => none
          | some fs' =>
            let mt' := clearMemTagLines st.rm.memTags (addr.toNat / 64) (size / 64)
            some { fs := fs', rm := setGprTag { st.rm with memTags := mt' } Reg.x0 .concrete }

/-- Soundness of `relocExecMunmap` against `Arm64.execMunmap`. -/
theorem relocExecMunmap_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecMunmap st = some st') :
    RelocAgrees st' env (execMunmap s) ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
      s.mem.KeepsFrozen (execMunmap s).mem ∧
      (execMunmap s).sigMask = s.sigMask ∧ (execMunmap s).sigPending = s.sigPending ∧
      (execMunmap s).sigActions = s.sigActions := by
  unfold relocExecMunmap at heval; dsimp only at heval
  by_cases hx1 : (getGprTag st.rm Reg.x1 != .concrete) = true
  · simp only [hx1, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hx1, Bool.false_eq_true, ↓reduceIte] at heval
  have hx1c : getGprTag st.rm Reg.x1 = .concrete := by
    cases h : getGprTag st.rm Reg.x1 <;> simp [h] at hx1 ⊢
  have rx1 := readReg64_concrete hag hx1c
  set x0 := st.fs.readReg64 Reg.x0
  set len := (st.fs.readReg64 Reg.x1).toNat
  set size := pageAlignUp len
  cases hptr : RegTag.asWholePtr st.rm.regions x0 (getGprTag st.rm Reg.x0) with
  | some p =>
    rcases p with ⟨r, off⟩
    rw [hptr] at heval; dsimp only at heval
    cases hget : st.rm.regions[r]? with
    | none => rw [hget] at heval; nomatch heval
    | some reg =>
      rw [hget] at heval; dsimp only at heval
      by_cases hok : (reg.live && off == 0#64 && x0 == reg.canonBase && len != 0 && size == reg.size) = true
      · simp only [hok, ↓reduceIte, Option.some.injEq] at heval; subst heval
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hok
        rcases hok with ⟨⟨⟨⟨hlive, hoff0⟩, hx0_eq⟩, hlen_ne⟩, hsize_eq⟩
        subst hoff0
        have hr : r < st.rm.regions.length := Classical.byContradiction fun hlt => by
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget; cases hget
        have hreg_eq : st.rm.regions[r] = reg := by
          rw [List.getElem?_eq_getElem hr] at hget; exact Option.some.inj hget
        have hlive_r : st.rm.regions[r].live = true := hreg_eq ▸ hlive
        have hent := hag.regionsValid.entries r hr
        have hbnd := hag.envValid.bounds r hr
        have hlim48 : USER_VA_LIMIT = 2 ^ 48 := rfl
        have hnext := hag.regionsValid.next_le
        have hreal_x0 : s.readReg64 Reg.x0 = env r := by
          simpa using readReg64_asWholePtr hag hptr
        have hunt : untaggedAddr (s.readReg64 Reg.x0) = env r := by
          rw [hreal_x0]; exact untaggedAddr_of_lt_2_48 (by omega)
        have hperm_rw : ∀ k < reg.size, s.mem.perm (env r + BitVec.ofNat 64 k) = some Perm.rw := by
          intro k hk
          have hk' : k < st.rm.regions[r].size := hreg_eq ▸ hk
          obtain ⟨vm, b, hcell⟩ := hag.canonValid.live_mapped_rw r hr hlive_r k hk'
          have hpm := (perm_eq_of_cellAgrees (hag.memAgrees.live_region r hr hlive_r k hk')).1
          rw [← hpm]; simp [Mem.perm, fmToMemory, hcell]
        have hprw_nf : Perm.rw.frozen = false := rfl
        have hall_nf : s.mem.allPerm (fun p => !p.frozen) (env r) reg.size = true := by
          have haux : ∀ (rem cur : Nat), cur + rem ≤ reg.size →
              s.mem.allPerm (fun p => !p.frozen) (env r + BitVec.ofNat 64 cur) rem = true := by
            intro rem; induction rem with
            | zero => intro _ _; rfl
            | succ k ih =>
              intro cur hle
              simp only [Mem.allPerm, Bool.and_eq_true, hperm_rw cur (by omega), Option.frozen,
                hprw_nf, Bool.not_false, true_and]
              have hs : (env r + BitVec.ofNat 64 cur) + 1#64 = env r + BitVec.ofNat 64 (cur + 1) := by
                simpa using bv64_add_ofNat_assoc (env r) cur 1
              rw [hs]; exact ih (cur + 1) (by omega)
          simpa using haux reg.size 0 (by omega)
        have hcount_rw : s.mem.countRw (env r) reg.size = reg.size := by
          have haux : ∀ (rem cur : Nat), cur + rem ≤ reg.size →
              s.mem.countPerm (· == some Perm.rw) (env r + BitVec.ofNat 64 cur) rem = rem := by
            intro rem; induction rem with
            | zero => intro _ _; rfl
            | succ k ih =>
              intro cur hle
              simp only [Mem.countPerm, hperm_rw cur (by omega), beq_self_eq_true, ↓reduceIte]
              have hs : (env r + BitVec.ofNat 64 cur) + 1#64 = env r + BitVec.ofNat 64 (cur + 1) := by
                simpa using bv64_add_ofNat_assoc (env r) cur 1
              rw [hs, ih (cur + 1) (by omega)]; omega
          simpa [Mem.countRw] using haux reg.size 0 (by omega)
        have hexec : execMunmap s =
            (((s.setMem (s.mem.unmapNonFrozen (env r) reg.size)).setPhysMemAvail
              (s.physMemAvail + reg.size)).writeReg64 Reg.x0 0#64).advancePC := by
          unfold execMunmap; dsimp only; rw [hunt, rx1]
          have hbad : ((env r).toNat % PAGE_SIZE != 0 || (st.fs.readReg64 Reg.x1).toNat == 0 ||
              !decide ((env r).toNat + pageAlignUp (st.fs.readReg64 Reg.x1).toNat ≤ 2 ^ 48)) = false := by
            have h1 : (env r).toNat % PAGE_SIZE = 0 := hbnd.2.1
            have h2 : ((st.fs.readReg64 Reg.x1).toNat == 0) = false := beq_false_of_ne hlen_ne
            have h3 : (env r).toNat + pageAlignUp (st.fs.readReg64 Reg.x1).toNat ≤ 2 ^ 48 := by
              change (env r).toNat + size ≤ 2 ^ 48; rw [hsize_eq, ← hreg_eq]; omega
            simp [h1, h2, h3]
          have hsize_eq' : pageAlignUp (st.fs.readReg64 Reg.x1).toNat = reg.size := hsize_eq
          simp only [hbad, Bool.false_eq_true, ↓reduceIte]
          simp only [hsize_eq', hall_nf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcount_rw]
        rw [hexec]
        have hcwrap : reg.canonBase.toNat + reg.size ≤ 2 ^ 64 := by rw [← hreg_eq]; omega
        have hrwrap : (env r).toNat + reg.size ≤ 2 ^ 64 := by rw [← hreg_eq]; omega
        have hlin : reg.canonBase.toNat / 64 + reg.size / 64 ≤ 2 ^ 58 := by rw [← hreg_eq]; omega
        have hline_iff : ∀ a : BitVec 64,
            (reg.canonBase.toNat / 64 ≤ a.toNat / 64 ∧
              a.toNat / 64 < reg.canonBase.toNat / 64 + reg.size / 64) ↔
            (reg.canonBase.toNat ≤ a.toNat ∧ a.toNat < reg.canonBase.toNat + reg.size) := by
          intro a; rw [← hreg_eq]
          have h1 : st.rm.regions[r].size % 4096 = 0 := hent.2.1
          have h2 : st.rm.regions[r].canonBase.toNat % 4096 = 0 := hent.2.2.2.2.1
          omega
        have hfm_unm : ∀ a : BitVec 64, (st.fs.mem.unmapNonFrozenB reg.canonBase reg.size).cellAt a =
            if reg.canonBase.toNat ≤ a.toNat ∧ a.toNat < reg.canonBase.toNat + reg.size then none
            else st.fs.mem.cellAt a := by
          intro a
          rw [← FastMem.unmapNonFrozen_eq_batched,
            FastMem.unmapNonFrozen_agrees (fmToMemory_agrees st.fs.mem) reg.canonBase reg.size a]
          unfold Mem.unmapNonFrozen; dsimp only; simp only [bv64_sub_toNat_lt_iff hcwrap]
          by_cases hin : reg.canonBase.toNat ≤ a.toNat ∧ a.toNat < reg.canonBase.toNat + reg.size
          · have hk : a.toNat - reg.canonBase.toNat < st.rm.regions[r].size := by rw [hreg_eq]; omega
            have heq : st.rm.regions[r].canonBase + BitVec.ofNat 64 (a.toNat - reg.canonBase.toNat) = a := by
              rw [hreg_eq]; exact bv64_add_sub_cancel hin.1
            obtain ⟨vm, b, hcell⟩ := hag.canonValid.live_mapped_rw r hr hlive_r _ hk
            rw [heq] at hcell
            simp [hin, Mem.perm, fmToMemory, hcell, Option.frozen, hprw_nf]
          · simp only [hin, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
        have hs_unm : ∀ a : BitVec 64, (s.mem.unmapNonFrozen (env r) reg.size).cells a =
            if (env r).toNat ≤ a.toNat ∧ a.toNat < (env r).toNat + reg.size then none
            else s.mem.cells a := by
          intro a
          unfold Mem.unmapNonFrozen; dsimp only; simp only [bv64_sub_toNat_lt_iff hrwrap]
          by_cases hin : (env r).toNat ≤ a.toNat ∧ a.toNat < (env r).toNat + reg.size
          · have hk : a.toNat - (env r).toNat < reg.size := by omega
            have heq := bv64_add_sub_cancel hin.1
            have hpm := hperm_rw _ hk; rw [heq] at hpm
            simp [hin, hpm, Option.frozen, hprw_nf]
          · simp [hin]
        have hreg_base : reg.canonBase = st.rm.regions[r].canonBase := congrArg (·.canonBase) hreg_eq.symm
        have hreg_size : reg.size = st.rm.regions[r].size := congrArg (·.size) hreg_eq.symm
        set regs' := st.rm.regions.set r { reg with live := false }
        have hlen' : regs'.length = st.rm.regions.length := List.length_set
        have hget_ne : ∀ i (hi : i < regs'.length), i ≠ r →
            regs'[i] = st.rm.regions[i]'(by omega) := fun i hi hne =>
          List.getElem_set_ne (Ne.symm hne) hi
        have hget_eq : regs'[r]'(by rw [hlen']; exact hr) = { reg with live := false } :=
          List.getElem_set_self (by rw [hlen']; exact hr)
        have hbase_eq : ∀ i (hi : i < regs'.length),
            regs'[i].canonBase = (st.rm.regions[i]'(by omega)).canonBase ∧
            regs'[i].size = (st.rm.regions[i]'(by omega)).size := by
          intro i hi
          by_cases heq : i = r
          · subst heq; rw [hget_eq, hreg_eq]; exact ⟨rfl, rfl⟩
          · rw [hget_ne i hi heq]; exact ⟨rfl, rfl⟩
        have hlive_imp : ∀ i (hi : i < regs'.length),
            regs'[i].live = true → i ≠ r ∧ (st.rm.regions[i]'(by omega)).live = true := by
          intro i hi hli
          by_cases heq : i = r
          · subst heq; rw [hget_eq] at hli; cases hli
          · rw [hget_ne i hi heq] at hli; exact ⟨heq, hli⟩
        set mt' := clearMemTagLines st.rm.memTags (reg.canonBase.toNat / 64) (reg.size / 64)
        set rmMid := { st.rm with memTags := mt', regions := regs' }
        have hmid : RelocAgrees
            { fs := st.fs.setMem (st.fs.mem.unmapNonFrozenB reg.canonBase reg.size), rm := rmMid }
            env (s.setMem (s.mem.unmapNonFrozen (env r) reg.size)) := by
          rw [fastState_setMem_eq]
          refine { hag with
            regionsValid := {
              count_le := by dsimp only [rmMid]; rw [hlen']; exact hag.regionsValid.count_le
              next_ge := hag.regionsValid.next_ge
              next_mod := hag.regionsValid.next_mod
              next_le := hag.regionsValid.next_le
              entries := fun i hi => by
                dsimp only [rmMid] at hi ⊢
                have hb := hbase_eq i hi; rw [hb.1, hb.2]
                exact hag.regionsValid.entries i (by omega)
              disjoint := fun r1 r2 h1 h2 hne => by
                dsimp only [rmMid] at h1 h2 ⊢
                have hb1 := hbase_eq r1 h1; have hb2 := hbase_eq r2 h2
                rw [hb1.1, hb1.2, hb2.1, hb2.2]
                exact hag.regionsValid.disjoint r1 r2 (by omega) (by omega) hne
            }
            envValid := {
              bounds := fun i hi => by
                dsimp only [rmMid] at hi ⊢
                rw [(hbase_eq i hi).2]; exact hag.envValid.bounds i (by omega)
              live_disjoint := fun r1 r2 h1 h2 hne hl1 hl2 => by
                dsimp only [rmMid] at h1 h2 hl1 hl2 ⊢
                have hb1 := hbase_eq r1 h1; have hb2 := hbase_eq r2 h2
                rw [hb1.2, hb2.2]
                exact hag.envValid.live_disjoint r1 r2 (by omega) (by omega) hne
                  (hlive_imp r1 h1 hl1).2 (hlive_imp r2 h2 hl2).2
              disjoint_base := fun i hi hli off hoff ha => by
                dsimp only [rmMid] at hi hli hoff ⊢
                rw [hfm_unm]
                have hnot : ¬ (reg.canonBase.toNat ≤ (env i + BitVec.ofNat 64 off).toNat ∧
                    (env i + BitVec.ofNat 64 off).toNat < reg.canonBase.toNat + reg.size) := by
                  rw [← hreg_eq]; omega
                simp only [hnot, ↓reduceIte]
                exact hag.envValid.disjoint_base i (by omega) (hlive_imp i hi hli).2 off
                  ((hbase_eq i hi).2 ▸ hoff) ha
            }
            canonValid := {
              live_mapped_rw := fun i hi hli off hoff => by
                dsimp only [rmMid] at hi hli hoff ⊢
                obtain ⟨hne, hli_old⟩ := hlive_imp i hi hli
                have hb := hbase_eq i hi
                rw [hfm_unm, hb.1]
                have henti := hag.regionsValid.entries i (by omega)
                have hdis := hag.regionsValid.disjoint i r (by omega) hr hne
                have hcn := bv64_toNat_add_ofNat (a := (st.rm.regions[i]'(by omega)).canonBase)
                  (k := off) (by omega)
                have hnot : ¬ (reg.canonBase.toNat ≤ ((st.rm.regions[i]'(by omega)).canonBase + BitVec.ofNat 64 off).toNat ∧
                    ((st.rm.regions[i]'(by omega)).canonBase + BitVec.ofNat 64 off).toNat < reg.canonBase.toNat + reg.size) := by
                  rw [hreg_base, hreg_size]; omega
                simp only [hnot, ↓reduceIte]
                exact hag.canonValid.live_mapped_rw i (by omega) hli_old off (hb.2 ▸ hoff)
              upper_only_live := fun a ha hne => by
                dsimp only [rmMid]
                rw [hfm_unm] at hne
                by_cases hin : reg.canonBase.toNat ≤ a.toNat ∧ a.toNat < reg.canonBase.toNat + reg.size
                · simp [hin] at hne
                · simp only [hin, ↓reduceIte] at hne
                  obtain ⟨i, hi, hli, hlo, hhi⟩ := hag.canonValid.upper_only_live a ha hne
                  have hir : i ≠ r := fun heq => by subst heq; rw [hreg_eq] at hlo hhi; exact hin ⟨hlo, hhi⟩
                  exact ⟨i, by omega, by rw [hget_ne i (by omega) hir]; exact hli,
                    by rw [hget_ne i (by omega) hir]; exact hlo,
                    by rw [hget_ne i (by omega) hir]; exact hhi⟩
            }
            memAgrees := {
              live_region := fun i hi hli off hoff => by
                dsimp only [rmMid, mt', Arm64.CpuState.setMem] at hi hli hoff ⊢
                obtain ⟨hne, hli_old⟩ := hlive_imp i hi hli
                have hb := hbase_eq i hi
                rw [hfm_unm, hs_unm, hb.1]
                simp only [getMemByteTag_clearMemTagLines _ _ _ hlin, hline_iff]
                have henti := hag.regionsValid.entries i (by omega)
                have hbndi := hag.envValid.bounds i (by omega)
                have hdis_c := hag.regionsValid.disjoint i r (by omega) hr hne
                have hdis_r := hag.envValid.live_disjoint i r (by omega) hr hne hli_old hlive_r
                have hcn := bv64_toNat_add_ofNat (a := (st.rm.regions[i]'(by omega)).canonBase)
                  (k := off) (by omega)
                have hrn := bv64_toNat_add_ofNat (a := env i) (k := off) (by omega)
                have hnot_c : ¬ (reg.canonBase.toNat ≤ ((st.rm.regions[i]'(by omega)).canonBase + BitVec.ofNat 64 off).toNat ∧
                    ((st.rm.regions[i]'(by omega)).canonBase + BitVec.ofNat 64 off).toNat < reg.canonBase.toNat + reg.size) := by
                  rw [hreg_base, hreg_size]; omega
                have hnot_r : ¬ ((env r).toNat ≤ (env i + BitVec.ofNat 64 off).toNat ∧
                    (env i + BitVec.ofNat 64 off).toNat < (env r).toNat + reg.size) := by
                  rw [hreg_size]; omega
                simp only [hnot_c, hnot_r, ↓reduceIte]
                exact hag.memAgrees.live_region i (by omega) hli_old off (hb.2 ▸ hoff)
              non_region_base := fun a hnr ha => by
                dsimp only [rmMid, mt', Arm64.CpuState.setMem] at hnr ⊢
                rw [hfm_unm, hs_unm]
                simp only [getMemByteTag_clearMemTagLines _ _ _ hlin, hline_iff]
                have hnot_c : ¬ (reg.canonBase.toNat ≤ a.toNat ∧ a.toNat < reg.canonBase.toNat + reg.size) := by
                  rw [hreg_base, hreg_size]; omega
                simp only [hnot_c, ↓reduceIte]
                by_cases hin : (env r).toNat ≤ a.toNat ∧ a.toNat < (env r).toNat + reg.size
                · simp only [hin]
                  have hk : a.toNat - (env r).toNat < st.rm.regions[r].size := by rw [hreg_eq]; omega
                  have heq := bv64_add_sub_cancel hin.1
                  have hnone := hag.envValid.disjoint_base r hr hlive_r _ hk (by rw [heq]; exact ha)
                  rw [heq] at hnone; rw [hnone]; trivial
                · simp only [hin, ↓reduceIte]
                  have hnr_old : ∀ i (hi : i < st.rm.regions.length), ¬ InRealRegion st.rm.regions env a i hi := by
                    intro i hi hir
                    by_cases heq : i = r
                    · subst heq; unfold InRealRegion at hir; rw [hreg_eq] at hir; exact hin ⟨hir.2.1, hir.2.2⟩
                    · exact hnr i (by omega)
                        ⟨by rw [hget_ne i (by omega) heq]; exact hir.1, hir.2.1,
                         by rw [hget_ne i (by omega) heq]; exact hir.2.2⟩
                  exact hag.memAgrees.non_region_base a hnr_old ha
              non_region_upper := fun a hnr ha => by
                dsimp only [rmMid, Arm64.CpuState.setMem] at hnr ⊢
                rw [hs_unm]
                by_cases hin : (env r).toNat ≤ a.toNat ∧ a.toNat < (env r).toNat + reg.size
                · simp [hin]
                · simp only [hin, ↓reduceIte]
                  have hnr_old : ∀ i (hi : i < st.rm.regions.length), ¬ InRealRegion st.rm.regions env a i hi := by
                    intro i hi hir
                    by_cases heq : i = r
                    · subst heq; unfold InRealRegion at hir; rw [hreg_eq] at hir; exact hin ⟨hir.2.1, hir.2.2⟩
                    · exact hnr i (by omega)
                        ⟨by rw [hget_ne i (by omega) heq]; exact hir.1, hir.2.1,
                         by rw [hget_ne i (by omega) heq]; exact hir.2.2⟩
                  exact hag.memAgrees.non_region_upper a hnr_old ha
            }
          }
        have hpa := relocAgrees_setPhysMemAvail hmid
          (p1 := st.fs.physMemAvail + reg.size) (p2 := s.physMemAvail + reg.size)
          (by rw [hag.physMemAvail])
        have hres := relocAgrees_advancePC (relocAgrees_writeX0_concrete hpa 0#64)
        dsimp only at hres
        have hclean' : CellsHavePerm
            (((fastSetPhysMemAvail (st.fs.setMem (st.fs.mem.unmapNonFrozenB reg.canonBase reg.size))
              (st.fs.physMemAvail + reg.size)).writeReg64 Reg.x0 0#64).advancePC.mem) := by
          rw [advancePC_mem, writeReg64_mem, fastSetPhysMemAvail_mem, setMem_mem,
            ← FastMem.unmapNonFrozen_eq_batched]
          exact cellsHavePerm_unmapNonFrozen hclean reg.canonBase reg.size
        have htb_mid : TagsBounded rmMid := {
          gpr := fun idx h31 => by dsimp only [rmMid]; rw [hlen']; exact htb.gpr idx h31
          vreg := fun idx => by dsimp only [rmMid]; rw [hlen']; exact htb.vreg idx
          mem := fun a => by
            dsimp only [rmMid]; rw [hlen']; exact (tagsBounded_clearMemTagLines htb hlin).mem a
        }
        have htb' := tagsBounded_setGprTag htb_mid Reg.x0 (regTagBounded_concrete _)
        exact ⟨hres, hclean', htb', keepsFrozen_unmapNonFrozen s.mem (env r) reg.size, rfl, rfl, rfl⟩
      · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at heval; nomatch heval
  | none =>
    rw [hptr] at heval; dsimp only at heval
    by_cases hguard : (getGprTag st.rm Reg.x0 != .concrete || !st.rm.regions.isEmpty) = true
    · simp only [hguard, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hguard, Bool.false_eq_true, ↓reduceIte] at heval
    have hx0c : getGprTag st.rm Reg.x0 = .concrete := by
      cases h : getGprTag st.rm Reg.x0 <;> simp [h] at hguard ⊢
    have hempty : st.rm.regions = [] := by
      cases hr : st.rm.regions <;> simp [hr] at hguard ⊢
    have rx0 := readReg64_concrete hag hx0c
    set addr := untaggedAddr x0
    by_cases hbad : (addr.toNat % PAGE_SIZE != 0 || len == 0 || !decide (addr.toNat + size ≤ 2 ^ 48)) = true
    · simp only [hbad, ↓reduceIte, Option.some.injEq] at heval; subst heval
      have hexec : execMunmap s = (s.writeReg64 Reg.x0 (-EINVAL)).advancePC := by
        unfold execMunmap; dsimp only; rw [rx0, rx1]
        have hbad' : ((untaggedAddr (st.fs.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
            (st.fs.readReg64 Reg.x1).toNat == 0 ||
            !decide ((untaggedAddr (st.fs.readReg64 Reg.x0)).toNat +
              pageAlignUp (st.fs.readReg64 Reg.x1).toNat ≤ 2 ^ 48)) = true := hbad
        simp only [hbad', ↓reduceIte]
      rw [hexec]
      have hclean' : CellsHavePerm ((st.fs.writeReg64 Reg.x0 (-EINVAL)).advancePC.mem) := by
        rw [advancePC_mem, writeReg64_mem]; exact hclean
      exact ⟨relocAgrees_advancePC (relocAgrees_writeX0_concrete hag (-EINVAL)), hclean',
        tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _),
        keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
    have hbad_f := Bool.eq_false_iff.mpr hbad
    simp only [hbad_f, Bool.false_eq_true, ↓reduceIte] at heval
    by_cases hlim : (!decide (addr.toNat + size ≤ BASE_VA_LIMIT)) = true
    · simp only [hlim, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hlim, Bool.false_eq_true, ↓reduceIte] at heval
    have hbase_lim : addr.toNat + size ≤ BASE_VA_LIMIT :=
      Classical.byContradiction fun h => hlim (by simp [h])
    have hdead : st.rm.regions.all (!·.live) = true := by simp [hempty]
    have hperm_eq : ∀ a, (fmToMemory st.fs.mem).perm a = s.mem.perm a := fun a =>
      (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hag hdead a)).1
    have hall_eq : st.fs.mem.allPerm (fun p => !p.frozen) addr size =
        s.mem.allPerm (fun p => !p.frozen) addr size := by
      rw [FastMem.allPerm_eq (fmToMemory_agrees st.fs.mem)]
      exact allPerm_eq_of_range (fun k _ => hperm_eq _)
    have hcrw_eq : st.fs.mem.countRw addr size = s.mem.countRw addr size := by
      rw [FastMem.countRw_eq (fmToMemory_agrees st.fs.mem)]
      exact countPerm_eq_of_range (fun k _ => hperm_eq _)
    rw [← fastExecMunmap_eq_batched] at heval
    unfold fastExecMunmap at heval; dsimp only at heval
    have hbad_f' : ((untaggedAddr (st.fs.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
        (st.fs.readReg64 Reg.x1).toNat == 0 ||
        !decide ((untaggedAddr (st.fs.readReg64 Reg.x0)).toNat +
          pageAlignUp (st.fs.readReg64 Reg.x1).toNat ≤ 2 ^ 48)) = false := hbad_f
    simp only [hbad_f', Bool.false_eq_true, ↓reduceIte] at heval
    by_cases hnf : (!st.fs.mem.allPerm (fun p => !p.frozen) addr size) = true
    · have hnf' : (!st.fs.mem.allPerm (fun p => !p.frozen) (untaggedAddr (st.fs.readReg64 Reg.x0))
          (pageAlignUp (st.fs.readReg64 Reg.x1).toNat)) = true := hnf
      simp only [hnf', ↓reduceIte] at heval; nomatch heval
    have hnf_f' : (!st.fs.mem.allPerm (fun p => !p.frozen) (untaggedAddr (st.fs.readReg64 Reg.x0))
        (pageAlignUp (st.fs.readReg64 Reg.x1).toNat)) = false := Bool.eq_false_iff.mpr hnf
    simp only [hnf_f', Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
    subst heval
    have hnf_s : (!s.mem.allPerm (fun p => !p.frozen) addr size) = false := by
      rw [← hall_eq]; exact Bool.eq_false_iff.mpr hnf
    have hexec : execMunmap s =
        (((s.setMem (s.mem.unmapNonFrozen addr size)).setPhysMemAvail
          (s.physMemAvail + s.mem.countRw addr size)).writeReg64 Reg.x0 0#64).advancePC := by
      unfold execMunmap; dsimp only; rw [rx0, rx1]
      have hnf_s' : (!s.mem.allPerm (fun p => !p.frozen) (untaggedAddr (st.fs.readReg64 Reg.x0))
          (pageAlignUp (st.fs.readReg64 Reg.x1).toNat)) = false := hnf_s
      simp only [hbad_f', hnf_s', Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hexec]
    have haddr_mod : addr.toNat % 4096 = 0 := Classical.byContradiction fun h => hbad (by simp [PAGE_SIZE, h])
    have hsize_mod : size % 4096 = 0 := Nat.mul_mod_left _ _
    have hbase_lt64 : BASE_VA_LIMIT < 2 ^ 64 := by decide
    have hwrap : addr.toNat + size ≤ 2 ^ 64 := by omega
    have hlin : addr.toNat / 64 + size / 64 ≤ 2 ^ 58 := by omega
    have hline_iff : ∀ a : BitVec 64,
        (addr.toNat / 64 ≤ a.toNat / 64 ∧ a.toNat / 64 < addr.toNat / 64 + size / 64) ↔
        (addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size) := by
      intro a; omega
    have hmem_upd : RelocAgrees
        { fs := st.fs.setMem (st.fs.mem.unmapNonFrozen addr size)
          rm := { st.rm with memTags := clearMemTagLines st.rm.memTags (addr.toNat / 64) (size / 64) } }
        env (s.setMem (s.mem.unmapNonFrozen addr size)) := by
      apply relocAgrees_of_empty_mem_upd hag hempty
      · intro a ha
        rw [FastMem.unmapNonFrozen_agrees (fmToMemory_agrees st.fs.mem) addr size a]
        unfold Mem.unmapNonFrozen; dsimp only; simp only [bv64_sub_toNat_lt_iff hwrap]
        have hnot : ¬ (addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size) := by omega
        simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact Classical.byContradiction fun hne => by
          obtain ⟨r, hr, _⟩ := hag.canonValid.upper_only_live a ha hne
          rw [hempty] at hr; nomatch hr
      · intro a ha
        unfold Mem.unmapNonFrozen; dsimp only; simp only [bv64_sub_toNat_lt_iff hwrap]
        have hnot : ¬ (addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size) := by omega
        simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hag.memAgrees.non_region_upper a (fun _ hr => by rw [hempty] at hr; nomatch hr) ha
      · intro a ha
        rw [FastMem.unmapNonFrozen_agrees (fmToMemory_agrees st.fs.mem) addr size a]
        simp only [getMemByteTag_clearMemTagLines _ _ _ hlin, hline_iff]
        unfold Mem.unmapNonFrozen; dsimp only; simp only [bv64_sub_toNat_lt_iff hwrap, hperm_eq]
        by_cases hin : addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size
        · have hk : a.toNat - addr.toNat < size := by omega
          have heq := bv64_add_sub_cancel hin.1
          have h1 : s.mem.allPerm (fun p => !p.frozen) addr size = true := by
            rw [← hall_eq]
            cases h : st.fs.mem.allPerm (fun p => !p.frozen) addr size <;> simp [h] at hnf ⊢
          have h2 : (s.mem.perm a).frozen = false := by
            have h3 := allPerm_get h1 hk; rw [heq] at h3; simpa using h3
          simp [hin, h2]; trivial
        · simp only [hin, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact hag.memAgrees.non_region_base a (fun _ hr => by rw [hempty] at hr; nomatch hr) ha
    have hpa := relocAgrees_setPhysMemAvail hmem_upd
      (p1 := st.fs.physMemAvail + st.fs.mem.countRw addr size)
      (p2 := s.physMemAvail + s.mem.countRw addr size) (by rw [hag.physMemAvail, hcrw_eq])
    have hres := relocAgrees_advancePC (relocAgrees_writeX0_concrete hpa 0#64)
    dsimp only at hres
    have hclean' : CellsHavePerm
        (((fastSetPhysMemAvail (st.fs.setMem (st.fs.mem.unmapNonFrozen addr size))
          (st.fs.physMemAvail + st.fs.mem.countRw addr size)).writeReg64 Reg.x0 0#64).advancePC.mem) := by
      rw [advancePC_mem, writeReg64_mem, fastSetPhysMemAvail_mem, setMem_mem]
      exact cellsHavePerm_unmapNonFrozen hclean addr size
    have htb' := tagsBounded_setGprTag (tagsBounded_clearMemTagLines htb hlin) Reg.x0
      (regTagBounded_concrete _)
    exact ⟨hres, hclean', htb', keepsFrozen_unmapNonFrozen s.mem addr size, rfl, rfl, rfl⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMem
