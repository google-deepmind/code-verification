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

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed

open Arm64 (State Memory Mem Perm Reg pageAlignUp PAGE_SIZE
  MMAP_PROT_RW MMAP_PROT_NONE MMAP_FLAGS_PRIVATE_ANON MMAP_FLAGS_PRIVATE_ANON_STACK
  MMAP_FLAGS_PRIVATE_ANON_FIXED MMAP_MIN_ADDR execMmapRel execMmapAt)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls (fastExecMmap fastSetPhysMemAvail
  fastSetBrk)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecBatched (fastExecMmapB fastExecMmap_eq_batched)
open Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced (keepsFrozen_mapZero
  keepsFrozen_unmapNonFrozen keepsFrozen_setPermNonFrozen)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (withForcedExecStatus_eq withForcedNat_eq
  withForcedBV_eq)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (BASE_VA_LIMIT RelocState getGprTag setGprTag
  clearMemTagLines cellAgrees_concrete_iff RelocAgrees)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (fmToMemory fmToMemory_agrees
  CellsHavePerm TagsBounded regTagBounded_concrete bv64_add_sub_cancel bv64_sub_toNat_lt_iff
  advancePC_pc_beq_false getMemByteTag_clearMemTagLines tagsBounded_setGprTag
  tagsBounded_clearMemTagLines readReg64_concrete relocAgrees_advancePC
  relocAgrees_writeX0_concrete relocAgrees_setStatus relocAgrees_setPhysMemAvail
  relocAgrees_of_empty_mem_upd perm_eq_of_cellAgrees cellAgrees_of_all_dead)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf (allPerm_eq_of_range
  countPerm_eq_of_range allPerm_get cellsHavePerm_mapZero cellsHavePerm_unmapNonFrozen
  cellsHavePerm_setPermNonFrozen fastState_setMem_eq)

public section

theorem keepsFrozen_refl_mem (m : Memory) : m.KeepsFrozen m := fun _ _ => ⟨rfl, rfl, rfl⟩

theorem keepsFrozen_trans_mem {m1 m2 m3 : Memory}
    (h12 : m1.KeepsFrozen m2) (h23 : m2.KeepsFrozen m3) : m1.KeepsFrozen m3 := by
  intro a hf
  obtain ⟨hr1, hp1, hv1⟩ := h12 a hf
  have hf2 : m2.Frozen a := by unfold Mem.Frozen; rw [hp1]; exact hf
  obtain ⟨hr2, hp2, hv2⟩ := h23 a hf2
  exact ⟨hr2.trans hr1, hp2.trans hp1, hv2.trans hv1⟩

theorem fastSetPhysMemAvail_mem (fs : FastState) (p : Nat) :
    (fastSetPhysMemAvail fs p).mem = fs.mem := by
  unfold fastSetPhysMemAvail; rw [withForcedNat_eq, FastState.withFields_eq]

theorem fastSetPhysMemAvail_pc (fs : FastState) (p : Nat) :
    (fastSetPhysMemAvail fs p).pc = fs.pc := by
  unfold fastSetPhysMemAvail; rw [withForcedNat_eq, FastState.withFields_eq]

theorem fastSetBrk_mem (fs : FastState) (b : BitVec 64) :
    (fastSetBrk fs b).mem = fs.mem := by
  unfold fastSetBrk; rw [withForcedBV_eq, FastState.withFields_eq]

theorem fastSetBrk_pc (fs : FastState) (b : BitVec 64) :
    (fastSetBrk fs b).pc = fs.pc := by
  unfold fastSetBrk; rw [withForcedBV_eq, FastState.withFields_eq]

theorem writeReg64_mem (fs : FastState) (r : Reg) (v : BitVec 64) :
    (fs.writeReg64 r v).mem = fs.mem := by
  cases r with
  | xzr => rfl
  | sp => unfold FastState.writeReg64; dsimp only; split <;> rfl
  | gpr idx => unfold FastState.writeReg64; dsimp only; split <;> rfl

theorem writeReg64_pc (fs : FastState) (r : Reg) (v : BitVec 64) :
    (fs.writeReg64 r v).pc = fs.pc := by
  cases r with
  | xzr => rfl
  | sp => unfold FastState.writeReg64; dsimp only; split <;> rfl
  | gpr idx => unfold FastState.writeReg64; dsimp only; split <;> rfl

theorem advancePC_mem (fs : FastState) : fs.advancePC.mem = fs.mem := by
  unfold FastState.advancePC FastState.setPC; dsimp only; split <;> rfl

theorem setStatus_mem (fs : FastState) (st0 : Arm64.ExecStatus) :
    (fs.setStatus st0).mem = fs.mem := by
  unfold FastState.setStatus; rw [withForcedExecStatus_eq, FastState.withFields_eq]

theorem setMem_pc (fs : FastState) (fm : FastMem) :
    (fs.setMem fm).pc = fs.pc := by
  rw [fastState_setMem_eq]

theorem setMem_mem (fs : FastState) (fm : FastMem) :
    (fs.setMem fm).mem = fm := by
  rw [fastState_setMem_eq]

/-- Soundness of the `MAP_FIXED` branch of `relocExecMmap` when `st.rm.regions = []`. -/
theorem relocExecMmapFixed_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (rx1 : s.readReg64 Reg.x1 = st.fs.readReg64 Reg.x1)
    (rx2 : s.readReg64 Reg.x2 = st.fs.readReg64 Reg.x2)
    (rx3 : s.readReg64 Reg.x3 = st.fs.readReg64 Reg.x3)
    (rx5 : s.readReg64 Reg.x5 = st.fs.readReg64 Reg.x5)
    (hbad : ((st.fs.readReg64 Reg.x2 != MMAP_PROT_RW && st.fs.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
      (st.fs.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON &&
        st.fs.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        st.fs.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      st.fs.readReg64 Reg.x5 != 0#64) = false)
    (hlen0 : ((st.fs.readReg64 Reg.x1).toNat == 0) = false)
    (hfixed : (st.fs.readReg64 Reg.x3 == MMAP_FLAGS_PRIVATE_ANON_FIXED) = true)
    (hempty : st.rm.regions = []) (hx0c : getGprTag st.rm Reg.x0 = .concrete)
    (hbase_lim : (st.fs.readReg64 Reg.x0).toNat + pageAlignUp (st.fs.readReg64 Reg.x1).toNat ≤ BASE_VA_LIMIT)
    (heval : (match fastExecMmapB st.fs with
      | none => none
      | some fs' =>
        if fs'.pc == st.fs.pc then some { fs := fs', rm := st.rm }
        else
          let mt' := clearMemTagLines st.rm.memTags ((st.fs.readReg64 Reg.x0).toNat / 64)
            (pageAlignUp (st.fs.readReg64 Reg.x1).toNat / 64)
          some { fs := fs', rm := setGprTag { st.rm with memTags := mt' } Reg.x0 .concrete }) = some st') :
    (∃ s', execMmapRel s s') ∧
    ∀ s', execMmapRel s s' →
      ∃ env', RelocAgrees st' env' s' ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
        s.mem.KeepsFrozen s'.mem ∧
        s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.sigActions = s.sigActions := by
  rw [← fastExecMmap_eq_batched] at heval
  unfold fastExecMmap at heval
  dsimp only at heval
  simp only [hbad, hlen0, hfixed, Bool.false_eq_true, ↓reduceIte] at heval
  set len := (st.fs.readReg64 Reg.x1).toNat
  set prot := st.fs.readReg64 Reg.x2
  set addr := st.fs.readReg64 Reg.x0
  set size := pageAlignUp len
  have rx0 := readReg64_concrete hag hx0c
  have hdead : st.rm.regions.all (!·.live) = true := by simp [hempty]
  have hperm_eq : ∀ a, (fmToMemory st.fs.mem).perm a = s.mem.perm a := fun a =>
    (perm_eq_of_cellAgrees (cellAgrees_of_all_dead hag hdead a)).1
  by_cases hf3 : (addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
      !decide (addr.toNat + size ≤ 2 ^ 48)) = true
  · simp only [hf3, ↓reduceIte] at heval; nomatch heval
  have hf3_f := Bool.eq_false_iff.mpr hf3
  simp only [hf3_f, Bool.false_eq_true, ↓reduceIte] at heval
  have hall_eq : st.fs.mem.allPerm (fun p => !p.frozen) addr size =
      s.mem.allPerm (fun p => !p.frozen) addr size := by
    rw [FastMem.allPerm_eq (fmToMemory_agrees st.fs.mem)]
    exact allPerm_eq_of_range (fun k _ => hperm_eq _)
  have hcrw_eq : st.fs.mem.countRw addr size = s.mem.countRw addr size := by
    rw [FastMem.countRw_eq (fmToMemory_agrees st.fs.mem)]
    exact countPerm_eq_of_range (fun k _ => hperm_eq _)
  by_cases hf4 : (!st.fs.mem.allPerm (fun p => !p.frozen) addr size) = true
  · simp only [hf4, ↓reduceIte] at heval; nomatch heval
  have hf4_f := Bool.eq_false_iff.mpr hf4
  simp only [hf4_f, Bool.false_eq_true, ↓reduceIte] at heval
  have hdet : ∀ s', execMmapRel s s' ↔
      s' = execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size)
        (s.mem.countRw addr size) := by
    intro s'; unfold execMmapRel; dsimp only
    rw [rx0, rx1, rx2, rx3, rx5]
    change (if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
        (st.fs.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON &&
          st.fs.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
          st.fs.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
        st.fs.readReg64 Reg.x5 != 0#64 then _
      else if len == 0 then _
      else if st.fs.readReg64 Reg.x3 == MMAP_FLAGS_PRIVATE_ANON_FIXED then
        if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
            !decide (addr.toNat + size ≤ 2 ^ 48) then _
        else if !s.mem.allPerm (fun p => !p.frozen) addr size then _
        else s' = execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size)
          (s.mem.countRw addr size)
      else _) ↔ _
    simp only [hbad, hlen0, hfixed, hf3_f, ← hall_eq, hf4_f, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨_, (hdet _).mpr rfl⟩, fun s' hrel => ?_⟩
  rw [(hdet s').mp hrel]
  have haddr_mod : addr.toNat % PAGE_SIZE = 0 := Classical.byContradiction fun hne => hf3 (by simp [hne])
  have hsize_mod : size % PAGE_SIZE = 0 := Nat.mul_mod_left _ _
  have hbase_lt64 : BASE_VA_LIMIT < 2 ^ 64 := by decide
  have hwrap : addr.toNat + size ≤ 2 ^ 64 := by omega
  have hlin : addr.toNat / 64 + size / 64 ≤ 2 ^ 58 := by omega
  have hline_iff : ∀ a : BitVec 64,
      (addr.toNat / 64 ≤ a.toNat / 64 ∧ a.toNat / 64 < addr.toNat / 64 + size / 64) ↔
      (addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size) := by
    intro a; have hp : PAGE_SIZE = 4096 := rfl; rw [hp] at haddr_mod hsize_mod; omega
  have hkf_mz := keepsFrozen_trans_mem (keepsFrozen_unmapNonFrozen s.mem addr size)
    (keepsFrozen_mapZero _ addr size)
  have hnf_s : ∀ k < size, !(s.mem.perm (addr + BitVec.ofNat 64 k)).frozen = true := by
    intro k hk
    have h1 : s.mem.allPerm (fun p => !p.frozen) addr size = true := by
      rw [← hall_eq]
      cases h : st.fs.mem.allPerm (fun p => !p.frozen) addr size <;> simp [h] at hf4 ⊢
    exact allPerm_get h1 hk
  have hcell_unm_mz : ∀ a : BitVec 64,
      (((st.fs.mem.unmapNonFrozen addr size).mapZero addr size).cellAt a =
        if addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size then
          some (some (Perm.rw, {}), 0#8)
        else st.fs.mem.cellAt a) ∧
      (((s.mem.unmapNonFrozen addr size).mapZero addr size).cells a =
        if addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size then
          some (some (Perm.rw, {}), 0#8)
        else s.mem.cells a) := by
    intro a
    by_cases hin : addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size
    · have hk : a.toNat - addr.toNat < size := by omega
      have heq := bv64_add_sub_cancel hin.1
      have hnfa : (s.mem.perm a).frozen = false := by
        have h := hnf_s _ hk; rw [heq] at h; simpa using h
      have hnfb : ((fmToMemory st.fs.mem).perm a).frozen = false := by rw [hperm_eq]; exact hnfa
      have hunm_s : (s.mem.unmapNonFrozen addr size).cells a = none := by
        unfold Mem.unmapNonFrozen; dsimp only
        simp only [bv64_sub_toNat_lt_iff hwrap, hin, and_self, decide_true, Bool.true_and,
          hnfa, Bool.not_false, ↓reduceIte]
      have hunm_f : ((fmToMemory st.fs.mem).unmapNonFrozen addr size).cells a = none := by
        unfold Mem.unmapNonFrozen; dsimp only
        simp only [bv64_sub_toNat_lt_iff hwrap, hin, and_self, decide_true, Bool.true_and,
          hnfb, Bool.not_false, ↓reduceIte]
      have h1 := FastMem.mapZero_agrees
        (FastMem.unmapNonFrozen_agrees (fmToMemory_agrees st.fs.mem) addr size) addr size a
      rw [h1]
      simp only [Mem.mapZero, Mem.perm, hunm_s, hunm_f, bv64_sub_toNat_lt_iff hwrap, hin,
        and_self, decide_true, Bool.true_and, Option.mapped, ↓reduceIte,
        Arm64.VmMeta.defaultMeta]
      rfl
    · have h1 := FastMem.mapZero_agrees
        (FastMem.unmapNonFrozen_agrees (fmToMemory_agrees st.fs.mem) addr size) addr size a
      rw [h1]; unfold Mem.mapZero Mem.unmapNonFrozen; dsimp only
      simp only [bv64_sub_toNat_lt_iff hwrap, hin, decide_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, trivial⟩
  have hclean_mz : CellsHavePerm ((st.fs.mem.unmapNonFrozen addr size).mapZero addr size) :=
    cellsHavePerm_mapZero (cellsHavePerm_unmapNonFrozen hclean addr size) addr size
  have htb_clr : TagsBounded
      (setGprTag { st.rm with memTags := clearMemTagLines st.rm.memTags (addr.toNat / 64) (size / 64) }
        Reg.x0 .concrete) :=
    tagsBounded_setGprTag (tagsBounded_clearMemTagLines htb hlin) Reg.x0 (regTagBounded_concrete _)
  unfold execMmapAt
  by_cases hprot0 : (prot == MMAP_PROT_NONE) = true
  · simp only [hprot0, ↓reduceIte] at heval ⊢
    have hpc_adv : (((fastSetPhysMemAvail (st.fs.setMem
        (((st.fs.mem.unmapNonFrozen addr size).mapZero addr size).setPermNonFrozen
          addr size Perm.protNone)) (st.fs.physMemAvail + st.fs.mem.countRw addr size)).writeReg64
        Reg.x0 addr).advancePC.pc == st.fs.pc) = false :=
      advancePC_pc_beq_false (by rw [writeReg64_pc, fastSetPhysMemAvail_pc, setMem_pc])
    simp only [hpc_adv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval; subst heval
    have hsp_fm := FastMem.setPermNonFrozen_agrees
      (FastMem.mapZero_agrees (FastMem.unmapNonFrozen_agrees (fmToMemory_agrees st.fs.mem) addr size) addr size)
      addr size Perm.protNone
    have hmem_upd : RelocAgrees
        { fs := st.fs.setMem (((st.fs.mem.unmapNonFrozen addr size).mapZero addr size).setPermNonFrozen addr size Perm.protNone)
          rm := { st.rm with memTags := clearMemTagLines st.rm.memTags (addr.toNat / 64) (size / 64) } }
        env (s.setMem (((s.mem.unmapNonFrozen addr size).mapZero addr size).setPermNonFrozen addr size Perm.protNone)) := by
      apply relocAgrees_of_empty_mem_upd hag hempty
      · intro a ha
        rw [hsp_fm a]; unfold Mem.setPermNonFrozen; dsimp only
        simp only [bv64_sub_toNat_lt_iff hwrap]
        have hnot : ¬ (addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size) := by omega
        simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [← FastMem.mapZero_agrees (FastMem.unmapNonFrozen_agrees (fmToMemory_agrees st.fs.mem) addr size) addr size a]
        rw [(hcell_unm_mz a).1]; simp only [hnot, ↓reduceIte]
        exact Classical.byContradiction fun hne => by
          obtain ⟨r, hr, _⟩ := hag.canonValid.upper_only_live a ha hne
          rw [hempty] at hr; nomatch hr
      · intro a ha
        unfold Mem.setPermNonFrozen; dsimp only; simp only [bv64_sub_toNat_lt_iff hwrap]
        have hnot : ¬ (addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size) := by omega
        simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [(hcell_unm_mz a).2]; simp only [hnot, ↓reduceIte]
        exact hag.memAgrees.non_region_upper a (fun _ hr => by rw [hempty] at hr; nomatch hr) ha
      · intro a ha
        rw [hsp_fm a]
        simp only [getMemByteTag_clearMemTagLines _ _ _ hlin, hline_iff]
        unfold Mem.setPermNonFrozen; dsimp only; simp only [bv64_sub_toNat_lt_iff hwrap]
        have hmz1 := (hcell_unm_mz a).1
        have hmz2 := (hcell_unm_mz a).2
        rw [FastMem.mapZero_agrees (FastMem.unmapNonFrozen_agrees (fmToMemory_agrees st.fs.mem) addr size) addr size a] at hmz1
        by_cases hin : addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size
        · simp only [hin] at hmz1 hmz2
          simp only [hin, true_and, decide_true, Bool.true_and, Mem.perm, Mem.isLazyFree,
            Mem.isAnon, Mem.read8, hmz1, hmz2, Option.mapped, Option.frozen, Perm.frozen,
            ↓reduceIte, cellAgrees_concrete_iff]
        · simp only [hin, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          simp only [hin, ↓reduceIte] at hmz1 hmz2
          rw [hmz1, hmz2]
          exact hag.memAgrees.non_region_base a (fun _ hr => by rw [hempty] at hr; nomatch hr) ha
    have hclean' : CellsHavePerm
        (((fastSetPhysMemAvail (st.fs.setMem
          (((st.fs.mem.unmapNonFrozen addr size).mapZero addr size).setPermNonFrozen addr size Perm.protNone))
          (st.fs.physMemAvail + st.fs.mem.countRw addr size)).writeReg64 Reg.x0 addr).advancePC.mem) := by
      rw [advancePC_mem, writeReg64_mem, fastSetPhysMemAvail_mem, setMem_mem]
      exact cellsHavePerm_setPermNonFrozen hclean_mz addr size Perm.protNone
    have hkf := keepsFrozen_trans_mem hkf_mz (keepsFrozen_setPermNonFrozen _ addr size Perm.protNone)
    by_cases hrec : (s.mem.countRw addr size == 0) = true
    · have hrec0 : s.mem.countRw addr size = 0 := eq_of_beq hrec
      simp only [hrec, ↓reduceIte]
      have hpa := relocAgrees_setPhysMemAvail hmem_upd
        (p1 := st.fs.physMemAvail + st.fs.mem.countRw addr size) (p2 := s.physMemAvail)
        (by rw [hag.physMemAvail, hcrw_eq, hrec0, Nat.add_zero])
      have hres := relocAgrees_advancePC (relocAgrees_writeX0_concrete hpa addr)
      dsimp only at hres
      exact ⟨env, hres, hclean', htb_clr, hkf, rfl, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hrec, Bool.false_eq_true, ↓reduceIte]
      have hpa := relocAgrees_setPhysMemAvail hmem_upd
        (p1 := st.fs.physMemAvail + st.fs.mem.countRw addr size)
        (p2 := s.physMemAvail + s.mem.countRw addr size)
        (by rw [hag.physMemAvail, hcrw_eq])
      have hres := relocAgrees_advancePC (relocAgrees_writeX0_concrete hpa addr)
      dsimp only at hres
      exact ⟨env, hres, hclean', htb_clr, hkf, rfl, rfl, rfl⟩
  · simp only [Bool.eq_false_iff.mpr hprot0, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases hoom : (!decide (size ≤ st.fs.physMemAvail + st.fs.mem.countRw addr size)) = true
    · simp only [hoom, ↓reduceIte] at heval
      have hoom_s : (!decide (size ≤ s.physMemAvail + s.mem.countRw addr size)) = true := by
        rwa [← hag.physMemAvail, ← hcrw_eq]
      simp only [hoom_s, ↓reduceIte]
      have hpc_same : ((st.fs.setStatus .OutOfMemory).pc == st.fs.pc) = true := by
        unfold FastState.setStatus; rw [withForcedExecStatus_eq, FastState.withFields_eq]; simp
      simp only [hpc_same, ↓reduceIte, Option.some.injEq] at heval; subst heval
      have hclean' : CellsHavePerm (st.fs.setStatus .OutOfMemory).mem := by
        rw [setStatus_mem]; exact hclean
      exact ⟨env, relocAgrees_setStatus hag .OutOfMemory, hclean', htb,
        keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hoom, Bool.false_eq_true, ↓reduceIte] at heval
      have hoom_s : (!decide (size ≤ s.physMemAvail + s.mem.countRw addr size)) = false := by
        rw [← hag.physMemAvail, ← hcrw_eq]; exact Bool.eq_false_iff.mpr hoom
      simp only [hoom_s, Bool.false_eq_true, ↓reduceIte]
      have hpc_adv : (((fastSetPhysMemAvail (st.fs.setMem
          ((st.fs.mem.unmapNonFrozen addr size).mapZero addr size))
          (st.fs.physMemAvail + st.fs.mem.countRw addr size - size)).writeReg64
          Reg.x0 addr).advancePC.pc == st.fs.pc) = false :=
        advancePC_pc_beq_false (by rw [writeReg64_pc, fastSetPhysMemAvail_pc, setMem_pc])
      simp only [hpc_adv, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval; subst heval
      have hmem_upd : RelocAgrees
          { fs := st.fs.setMem ((st.fs.mem.unmapNonFrozen addr size).mapZero addr size)
            rm := { st.rm with memTags := clearMemTagLines st.rm.memTags (addr.toNat / 64) (size / 64) } }
          env (s.setMem ((s.mem.unmapNonFrozen addr size).mapZero addr size)) := by
        apply relocAgrees_of_empty_mem_upd hag hempty
        · intro a ha
          rw [(hcell_unm_mz a).1]
          have hnot : ¬ (addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size) := by omega
          simp only [hnot, ↓reduceIte]
          exact Classical.byContradiction fun hne => by
            obtain ⟨r, hr, _⟩ := hag.canonValid.upper_only_live a ha hne
            rw [hempty] at hr; nomatch hr
        · intro a ha
          rw [(hcell_unm_mz a).2]
          have hnot : ¬ (addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size) := by omega
          simp only [hnot, ↓reduceIte]
          exact hag.memAgrees.non_region_upper a (fun _ hr => by rw [hempty] at hr; nomatch hr) ha
        · intro a ha
          rw [(hcell_unm_mz a).1, (hcell_unm_mz a).2]
          simp only [getMemByteTag_clearMemTagLines _ _ _ hlin, hline_iff]
          by_cases hin : addr.toNat ≤ a.toNat ∧ a.toNat < addr.toNat + size
          · simp [hin, cellAgrees_concrete_iff]
          · simp only [hin, ↓reduceIte]
            exact hag.memAgrees.non_region_base a (fun _ hr => by rw [hempty] at hr; nomatch hr) ha
      have hclean' : CellsHavePerm
          (((fastSetPhysMemAvail (st.fs.setMem
            ((st.fs.mem.unmapNonFrozen addr size).mapZero addr size))
            (st.fs.physMemAvail + st.fs.mem.countRw addr size - size)).writeReg64
            Reg.x0 addr).advancePC.mem) := by
        rw [advancePC_mem, writeReg64_mem, fastSetPhysMemAvail_mem, setMem_mem]
        exact hclean_mz
      have hpa := relocAgrees_setPhysMemAvail hmem_upd
        (p1 := st.fs.physMemAvail + st.fs.mem.countRw addr size - size)
        (p2 := s.physMemAvail + s.mem.countRw addr size - size)
        (by rw [hag.physMemAvail, hcrw_eq])
      have hres := relocAgrees_advancePC (relocAgrees_writeX0_concrete hpa addr)
      dsimp only at hres
      exact ⟨env, hres, hclean', htb_clr, hkf_mz, rfl, rfl, rfl⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed
