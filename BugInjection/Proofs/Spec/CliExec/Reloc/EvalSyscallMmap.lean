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
import BugInjection.Proofs.Spec.CliExec.Reloc.VaGap
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf
import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmap

open Arm64 (State Mem Perm Reg pageAlignUp PAGE_SIZE
  MMAP_PROT_RW MMAP_PROT_NONE MMAP_FLAGS_PRIVATE_ANON MMAP_FLAGS_PRIVATE_ANON_STACK
  MMAP_FLAGS_PRIVATE_ANON_FIXED USER_VA_LIMIT EINVAL
  execMmapRel execMmapAt ValidMmapAddr)
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls (fastSetPhysMemAvail)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecBatched (fastExecMmapB)
open Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced (keepsFrozen_mapZero)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (BASE_VA_LIMIT MAX_REGION_SIZE MAX_REGIONS
  CANON_MMAP_STRIDE RegTag RelocMeta RelocState getGprTag setGprTag clearMemTagLines
  cellAgrees_concrete_iff regTag_agrees_ptr_iff InRealRegion RelocAgrees)
open BugInjection.Proofs.Spec.CliExec.Reloc.VaGap (exists_validMmapAddr_of_relocAgrees)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (fmToMemory fmToMemory_agrees
  CellsHavePerm cellAt_eq_none_of_perm_none TagsBounded byteTagBounded_mono regTagBounded_mono
  vregTagBounded_mono regTagBounded_concrete regTagBounded_ptr regTag_agrees_upd_env
  vregTag_agrees_upd_env cellAgrees_upd_env bv64_toNat_add_ofNat bv64_add_sub_cancel
  bv64_sub_toNat_lt_iff getMemByteTag_clearMemTagLines tagsBounded_setGprTag
  tagsBounded_clearMemTagLines readReg64_concrete relocAgrees_advancePC
  relocAgrees_writeX0_tag relocAgrees_writeX0_concrete relocAgrees_setPhysMemAvail
  perm_eq_of_cellAgrees not_inRealRegion_of_base_mapped)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf (allPerm_get
  cellsHavePerm_mapZero fastState_setMem_eq)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmapFixed (keepsFrozen_refl_mem
  fastSetPhysMemAvail_mem writeReg64_mem advancePC_mem setMem_mem relocExecMmapFixed_sound)

public section

/-- `SYS_mmap` (`222`) evaluator on `RelocState`. -/
@[expose] def relocExecMmap (st : RelocState) : Option RelocState :=
  if getGprTag st.rm Reg.x1 != .concrete || getGprTag st.rm Reg.x2 != .concrete ||
     getGprTag st.rm Reg.x3 != .concrete || getGprTag st.rm Reg.x5 != .concrete then
    none
  else
    let len := (st.fs.readReg64 Reg.x1).toNat
    let prot := st.fs.readReg64 Reg.x2
    let flags := st.fs.readReg64 Reg.x3
    if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
        (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
          flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
        st.fs.readReg64 Reg.x5 != 0#64 then
      none
    else if len == 0 then
      some { fs := (st.fs.writeReg64 Reg.x0 (-EINVAL)).advancePC
             rm := setGprTag st.rm Reg.x0 .concrete }
    else if flags == MMAP_FLAGS_PRIVATE_ANON_FIXED then
      let addr := st.fs.readReg64 Reg.x0
      let size := pageAlignUp len
      if !st.rm.regions.isEmpty || getGprTag st.rm Reg.x0 != .concrete ||
          !decide (addr.toNat + size ≤ BASE_VA_LIMIT) then
        none
      else
        match fastExecMmapB st.fs with
        | none => none
        | some fs' =>
          if fs'.pc == st.fs.pc then
            some { fs := fs', rm := st.rm }
          else
            let mt' := clearMemTagLines st.rm.memTags (addr.toNat / 64) (size / 64)
            some { fs := fs', rm := setGprTag { st.rm with memTags := mt' } Reg.x0 .concrete }
    else
      if prot != MMAP_PROT_RW then none
      else
        let size := pageAlignUp len
        let stride := max size CANON_MMAP_STRIDE
        if !decide (size ≤ MAX_REGION_SIZE) || !decide (size ≤ st.fs.physMemAvail) ||
            !decide (st.rm.regions.length < MAX_REGIONS) ||
            !decide (st.rm.nextCanonBase.toNat + stride ≤ USER_VA_LIMIT) then
          none
        else
          let base := st.rm.nextCanonBase
          let r := st.rm.regions.length
          let fm' := st.fs.mem.mapZeroB base size
          let fs' := ((fastSetPhysMemAvail (st.fs.setMem fm')
            (st.fs.physMemAvail - size)).writeReg64 Reg.x0 base).advancePC
          let mt' := clearMemTagLines st.rm.memTags (base.toNat / 64) (size / 64)
          let rm' := setGprTag
            { st.rm with
              memTags := mt'
              regions := st.rm.regions ++ [{ canonBase := base, size, live := true }]
              nextCanonBase := base + BitVec.ofNat 64 stride }
            Reg.x0 (.ptr r 0#64)
          some { fs := fs', rm := rm' }

/-- Demonic soundness of `relocExecMmap` against `Arm64.execMmapRel`. -/
theorem relocExecMmap_sound
    {st st' : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (heval : relocExecMmap st = some st') :
    (∃ s', execMmapRel s s') ∧
    ∀ s', execMmapRel s s' →
      ∃ env', RelocAgrees st' env' s' ∧ CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧
        s.mem.KeepsFrozen s'.mem ∧
        s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.sigActions = s.sigActions := by
  unfold relocExecMmap at heval; dsimp only at heval
  by_cases htags : (getGprTag st.rm Reg.x1 != .concrete || getGprTag st.rm Reg.x2 != .concrete ||
      getGprTag st.rm Reg.x3 != .concrete || getGprTag st.rm Reg.x5 != .concrete) = true
  · simp only [htags, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr htags, Bool.false_eq_true, ↓reduceIte] at heval
  have hx1c : getGprTag st.rm Reg.x1 = .concrete := by
    cases h : getGprTag st.rm Reg.x1 <;> simp [h] at htags ⊢
  have hx2c : getGprTag st.rm Reg.x2 = .concrete := by
    cases h : getGprTag st.rm Reg.x2 <;> simp [h] at htags ⊢
  have hx3c : getGprTag st.rm Reg.x3 = .concrete := by
    cases h : getGprTag st.rm Reg.x3 <;> simp [h] at htags ⊢
  have hx5c : getGprTag st.rm Reg.x5 = .concrete := by
    cases h : getGprTag st.rm Reg.x5 <;> simp [h] at htags ⊢
  have rx1 := readReg64_concrete hag hx1c
  have rx2 := readReg64_concrete hag hx2c
  have rx3 := readReg64_concrete hag hx3c
  have rx5 := readReg64_concrete hag hx5c
  by_cases hbad : ((st.fs.readReg64 Reg.x2 != MMAP_PROT_RW && st.fs.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
      (st.fs.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON &&
        st.fs.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        st.fs.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      st.fs.readReg64 Reg.x5 != 0#64) = true
  · simp only [hbad, ↓reduceIte] at heval; nomatch heval
  have hbad_f := Bool.eq_false_iff.mpr hbad
  simp only [hbad_f, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hlen0 : ((st.fs.readReg64 Reg.x1).toNat == 0) = true
  · simp only [hlen0, ↓reduceIte, Option.some.injEq] at heval; subst heval
    have hdet : ∀ s', execMmapRel s s' ↔ s' = (s.writeReg64 Reg.x0 (-EINVAL)).advancePC := by
      intro s'; unfold execMmapRel; dsimp only
      simp only [rx1, rx2, rx3, rx5, hbad_f, hlen0, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨_, (hdet _).mpr rfl⟩, fun s' hrel => ?_⟩
    rw [(hdet s').mp hrel]
    have hclean' : CellsHavePerm ((st.fs.writeReg64 Reg.x0 (-EINVAL)).advancePC.mem) := by
      rw [advancePC_mem, writeReg64_mem]; exact hclean
    exact ⟨env, relocAgrees_advancePC (relocAgrees_writeX0_concrete hag (-EINVAL)), hclean',
      tagsBounded_setGprTag htb Reg.x0 (regTagBounded_concrete _),
      keepsFrozen_refl_mem s.mem, rfl, rfl, rfl⟩
  have hlen0_f := Bool.eq_false_iff.mpr hlen0
  simp only [hlen0_f, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hfixed : (st.fs.readReg64 Reg.x3 == MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
  · simp only [hfixed, ↓reduceIte] at heval
    by_cases hguard : (!st.rm.regions.isEmpty || getGprTag st.rm Reg.x0 != .concrete ||
        !decide ((st.fs.readReg64 Reg.x0).toNat + pageAlignUp (st.fs.readReg64 Reg.x1).toNat ≤ BASE_VA_LIMIT)) = true
    · simp only [hguard, ↓reduceIte] at heval; nomatch heval
    simp only [Bool.eq_false_iff.mpr hguard, Bool.false_eq_true, ↓reduceIte] at heval
    have hempty : st.rm.regions = [] := by
      cases hr : st.rm.regions with
      | nil => rfl
      | cons _ _ => simp [hr] at hguard
    have hx0c : getGprTag st.rm Reg.x0 = .concrete := by
      cases h : getGprTag st.rm Reg.x0 <;> simp [h] at hguard ⊢
    have hbase_lim : (st.fs.readReg64 Reg.x0).toNat + pageAlignUp (st.fs.readReg64 Reg.x1).toNat ≤ BASE_VA_LIMIT :=
      Classical.byContradiction fun hc => hguard (by simp [hc])
    exact relocExecMmapFixed_sound hag hclean htb rx1 rx2 rx3 rx5 hbad_f hlen0_f hfixed hempty hx0c
      hbase_lim heval
  -- Non-fixed RW mmap
  have hfixed_f := Bool.eq_false_iff.mpr hfixed
  simp only [hfixed_f, Bool.false_eq_true, ↓reduceIte] at heval
  by_cases hprw : (st.fs.readReg64 Reg.x2 != MMAP_PROT_RW) = true
  · simp only [hprw, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hprw, Bool.false_eq_true, ↓reduceIte] at heval
  have hprot_eq : st.fs.readReg64 Reg.x2 = MMAP_PROT_RW :=
    Classical.byContradiction fun hne => hprw (bne_iff_ne.mpr hne)
  set len := (st.fs.readReg64 Reg.x1).toNat
  set size := pageAlignUp len
  set stride := max size CANON_MMAP_STRIDE
  by_cases hcond : (!decide (size ≤ MAX_REGION_SIZE) || !decide (size ≤ st.fs.physMemAvail) ||
      !decide (st.rm.regions.length < MAX_REGIONS) ||
      !decide (st.rm.nextCanonBase.toNat + stride ≤ USER_VA_LIMIT)) = true
  · simp only [hcond, ↓reduceIte] at heval; nomatch heval
  simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
  subst heval
  have hsize_max : size ≤ MAX_REGION_SIZE := Classical.byContradiction fun h => hcond (by simp [h])
  have hsize_phys : size ≤ st.fs.physMemAvail := Classical.byContradiction fun h => hcond (by simp [h])
  have hlen_lt : st.rm.regions.length < MAX_REGIONS := Classical.byContradiction fun h => hcond (by simp [h])
  have hnext_lim : st.rm.nextCanonBase.toNat + stride ≤ USER_VA_LIMIT :=
    Classical.byContradiction fun h => hcond (by simp [h])
  have hlen_pos : 0 < len := by
    have : len ≠ 0 := fun h => hlen0 (beq_iff_eq.mpr h); omega
  have hsize_pos : 0 < size := by dsimp only [size, pageAlignUp, PAGE_SIZE]; omega
  have hsize_mod : size % PAGE_SIZE = 0 := Nat.mul_mod_left _ _
  have hex_va := exists_validMmapAddr_of_relocAgrees hag hsize_pos hsize_mod hsize_max
  have hrel_iff : ∀ s', execMmapRel s s' ↔
      ∃ realBase, ValidMmapAddr s.mem realBase size ∧
        s' = execMmapAt s realBase size (st.fs.readReg64 Reg.x2) := by
    intro s'; unfold execMmapRel; dsimp only
    have hlen0_f' : ((st.fs.readReg64 Reg.x1).toNat == 0) = false := hlen0_f
    simp only [rx1, rx2, rx3, rx5, hbad_f, hlen0_f', hfixed_f, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => h.elim id (fun ⟨hn, _⟩ => absurd hex_va hn), Or.inl⟩
  refine ⟨let ⟨b, hb⟩ := hex_va; ⟨_, (hrel_iff _).mpr ⟨b, hb, rfl⟩⟩, fun s' hrel => ?_⟩
  obtain ⟨realBase, hvalid, rfl⟩ := (hrel_iff s').mp hrel
  unfold execMmapAt
  have hnot_pn : (st.fs.readReg64 Reg.x2 == MMAP_PROT_NONE) = false := by rw [hprot_eq]; decide
  have hphys_ok : (!decide (size ≤ s.physMemAvail)) = false := by
    rw [← hag.physMemAvail]; simp [hsize_phys]
  simp only [hnot_pn, Nat.add_zero, hphys_ok, Bool.false_eq_true, ↓reduceIte]
  set base := st.rm.nextCanonBase
  set r := st.rm.regions.length
  set env' : Nat → BitVec 64 := fun i => if i = r then realBase else env i
  have hlim48 : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnext_ge : BASE_VA_LIMIT ≤ base.toNat := hag.regionsValid.next_ge
  have hnext_mod : base.toNat % 4096 = 0 := hag.regionsValid.next_mod
  have hsize_mod4 : size % 4096 = 0 := hsize_mod
  have hstride_ge : size ≤ stride := Nat.le_max_left _ _
  have hstride_mod : stride % 4096 = 0 := by
    dsimp only [stride]
    by_cases h : size ≤ CANON_MMAP_STRIDE
    · rw [Nat.max_eq_right h]; decide
    · rw [Nat.max_eq_left (Nat.le_of_not_le h)]; exact hsize_mod4
  have hnew_next_nat : (base + BitVec.ofNat 64 stride).toNat = base.toNat + stride :=
    bv64_toNat_add_ofNat (by omega)
  have hcwrap : base.toNat + size ≤ 2 ^ 64 := by omega
  have hrwrap : realBase.toNat + size ≤ 2 ^ 64 := by have := hvalid.2.2.2.2.1; omega
  have hlin : base.toNat / 64 + size / 64 ≤ 2 ^ 58 := by omega
  have hline_iff : ∀ a : BitVec 64,
      (base.toNat / 64 ≤ a.toNat / 64 ∧ a.toNat / 64 < base.toNat / 64 + size / 64) ↔
      (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + size) := by
    intro a; omega
  have hfm_mz : ∀ a : BitVec 64, (st.fs.mem.mapZeroB base size).cellAt a =
      if base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + size then
        some (some (Perm.rw, {}), 0#8)
      else st.fs.mem.cellAt a := by
    intro a
    rw [← FastMem.mapZero_eq_batched, FastMem.mapZero_agrees (fmToMemory_agrees st.fs.mem) base size a]
    unfold Mem.mapZero; dsimp only; simp only [bv64_sub_toNat_lt_iff hcwrap]
    by_cases hin : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + size
    · have hunm : st.fs.mem.cellAt a = none := Classical.byContradiction fun hne => by
        obtain ⟨i, hi, _, _, hlt⟩ := hag.canonValid.upper_only_live a (by omega) hne
        have hlt2 : st.rm.regions[i].canonBase.toNat + st.rm.regions[i].size ≤ base.toNat :=
          (hag.regionsValid.entries i hi).2.2.2.2.2
        omega
      simp [hin, Mem.perm, fmToMemory, hunm, Option.mapped, Arm64.VmMeta.defaultMeta]
    · simp only [hin, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
  have hs_mz : ∀ a : BitVec 64, (s.mem.mapZero realBase size).cells a =
      if realBase.toNat ≤ a.toNat ∧ a.toNat < realBase.toNat + size then
        some (some (Perm.rw, {}), 0#8)
      else s.mem.cells a := by
    intro a
    unfold Mem.mapZero; dsimp only; simp only [bv64_sub_toNat_lt_iff hrwrap]
    by_cases hin : realBase.toNat ≤ a.toNat ∧ a.toNat < realBase.toNat + size
    · have hk : a.toNat - realBase.toNat < size := by omega
      have heq := bv64_add_sub_cancel hin.1
      have hunm := allPerm_get hvalid.2.2.2.2.2 hk
      rw [heq] at hunm
      simp [hin, hunm, Arm64.VmMeta.defaultMeta]
    · simp [hin]
  set regs' := st.rm.regions ++ [{ canonBase := base, size, live := true }]
  set mt' := clearMemTagLines st.rm.memTags (base.toNat / 64) (size / 64)
  set rmBase : RelocMeta :=
    { st.rm with memTags := mt', regions := regs', nextCanonBase := base + BitVec.ofNat 64 stride }
  have hlen' : regs'.length = r + 1 := by simp [regs', r]
  have hget_lt : ∀ i (hi : i < r), regs'[i]'(by omega) = st.rm.regions[i]'hi := fun i hi =>
    List.getElem_append_left hi
  have hget_eq : regs'[r]'(by omega) = { canonBase := base, size, live := true } := by
    simp [regs', r]
  have hmid : RelocAgrees { fs := st.fs.setMem (st.fs.mem.mapZeroB base size), rm := rmBase }
      env' (s.setMem (s.mem.mapZero realBase size)) := by
    rw [fastState_setMem_eq]
    refine {
      regionsValid := {
        count_le := by dsimp only [rmBase]; omega
        next_ge := by dsimp only [rmBase]; rw [hnew_next_nat]; omega
        next_mod := by dsimp only [rmBase]; change _ % 4096 = 0; rw [hnew_next_nat]; omega
        next_le := by dsimp only [rmBase]; rw [hnew_next_nat]; exact hnext_lim
        entries := fun i hi => by
          dsimp only [rmBase] at hi ⊢
          by_cases hlt : i < r
          · rw [hget_lt i hlt]
            have he := hag.regionsValid.entries i hlt
            have hbi : st.rm.regions[i].canonBase.toNat + st.rm.regions[i].size ≤ base.toNat :=
              he.2.2.2.2.2
            exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, by rw [hnew_next_nat]; omega⟩
          · have heq : i = r := by omega
            subst heq; rw [hget_eq]; dsimp only
            exact ⟨hsize_pos, hsize_mod, hsize_max, hnext_ge, hnext_mod, by rw [hnew_next_nat]; omega⟩
        disjoint := fun r1 r2 h1 h2 hne => by
          dsimp only [rmBase] at h1 h2 ⊢
          by_cases h1lt : r1 < r <;> by_cases h2lt : r2 < r
          · rw [hget_lt r1 h1lt, hget_lt r2 h2lt]; exact hag.regionsValid.disjoint r1 r2 h1lt h2lt hne
          · have : r2 = r := by omega
            subst this; rw [hget_lt r1 h1lt, hget_eq]
            exact Or.inl (hag.regionsValid.entries r1 h1lt).2.2.2.2.2
          · have : r1 = r := by omega
            subst this; rw [hget_eq, hget_lt r2 h2lt]
            exact Or.inr (hag.regionsValid.entries r2 h2lt).2.2.2.2.2
          · omega
      }
      envValid := {
        bounds := fun i hi => by
          dsimp only [rmBase] at hi ⊢
          by_cases hlt : i < r
          · rw [hget_lt i hlt]; dsimp only [env']
            simp only [Nat.ne_of_lt hlt, ↓reduceIte]
            exact hag.envValid.bounds i hlt
          · have : i = r := by omega
            subst this; rw [hget_eq]; dsimp only [env']; simp only [↓reduceIte]
            exact ⟨hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.1⟩
        live_disjoint := fun r1 r2 h1 h2 hne hl1 hl2 => by
          dsimp only [rmBase] at h1 h2 hl1 hl2 ⊢
          have hdis_old_new : ∀ i (hi : i < r), st.rm.regions[i].live = true →
              (env i).toNat + st.rm.regions[i].size ≤ realBase.toNat ∨
              realBase.toNat + size ≤ (env i).toNat := by
            intro i hi hli
            exact Classical.byContradiction fun hnot => by
              have hlt1 : realBase.toNat < (env i).toNat + st.rm.regions[i].size := by omega
              have hlt2 : (env i).toNat < realBase.toNat + size := by omega
              have hpos_i := (hag.regionsValid.entries i hi).1
              let m := max (env i).toNat realBase.toNat
              have hm_in_i : m - (env i).toNat < st.rm.regions[i].size := by
                dsimp only [m, max, Nat.instMax, maxOfLe]; split <;> omega
              have hm_in_r : m - realBase.toNat < size := by
                dsimp only [m, max, Nat.instMax, maxOfLe]; split <;> omega
              have hbndi := hag.envValid.bounds i hi
              have hm_eq_i : env i + BitVec.ofNat 64 (m - (env i).toNat) = BitVec.ofNat 64 m := by
                apply BitVec.eq_of_toNat_eq
                rw [bv64_toNat_add_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              have hm_eq_r : realBase + BitVec.ofNat 64 (m - realBase.toNat) = BitVec.ofNat 64 m := by
                apply BitVec.eq_of_toNat_eq
                rw [bv64_toNat_add_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              have hca := hag.memAgrees.live_region i hi hli (m - (env i).toNat) hm_in_i
              obtain ⟨vm, b, hcell⟩ := hag.canonValid.live_mapped_rw i hi hli (m - (env i).toNat) hm_in_i
              have hpm := (perm_eq_of_cellAgrees hca).1
              rw [hm_eq_i] at hpm
              have hmap1 : (s.mem.perm (BitVec.ofNat 64 m)).mapped = true := by
                rw [← hpm]; simp [Mem.perm, fmToMemory, hcell, Option.mapped]
              have hmap2 := allPerm_get hvalid.2.2.2.2.2 hm_in_r
              rw [hm_eq_r] at hmap2
              simp [hmap1] at hmap2
          by_cases h1lt : r1 < r <;> by_cases h2lt : r2 < r
          · rw [hget_lt r1 h1lt] at hl1 ⊢; rw [hget_lt r2 h2lt] at hl2 ⊢
            dsimp only [env']; simp only [Nat.ne_of_lt h1lt, Nat.ne_of_lt h2lt, ↓reduceIte]
            exact hag.envValid.live_disjoint r1 r2 h1lt h2lt hne hl1 hl2
          · have : r2 = r := by omega
            subst this; rw [hget_lt r1 h1lt] at hl1 ⊢; rw [hget_eq]
            dsimp only [env']; simp only [Nat.ne_of_lt h1lt, ↓reduceIte]
            exact hdis_old_new r1 h1lt hl1
          · have : r1 = r := by omega
            subst this; rw [hget_eq]; rw [hget_lt r2 h2lt] at hl2 ⊢
            dsimp only [env']; simp only [Nat.ne_of_lt h2lt, ↓reduceIte]
            exact (hdis_old_new r2 h2lt hl2).symm
          · omega
        disjoint_base := fun i hi hli off hoff ha => by
          dsimp only [rmBase] at hi hli hoff ⊢
          rw [hfm_mz]
          have hnot : ¬ (base.toNat ≤ (env' i + BitVec.ofNat 64 off).toNat ∧
              (env' i + BitVec.ofNat 64 off).toNat < base.toNat + size) := by omega
          simp only [hnot, ↓reduceIte]
          by_cases hlt : i < r
          · rw [hget_lt i hlt] at hli hoff; dsimp only [env'] at ha ⊢
            simp only [Nat.ne_of_lt hlt, ↓reduceIte] at ha ⊢
            exact hag.envValid.disjoint_base i hlt hli off hoff ha
          · have : i = r := by omega
            subst this; rw [hget_eq] at hoff; dsimp only [env'] at ha ⊢
            simp only [↓reduceIte] at ha ⊢
            exact Classical.byContradiction fun hne => by
              have hca := hag.memAgrees.non_region_base _
                (not_inRealRegion_of_base_mapped hag.envValid ha hne) ha
              have hpm := (perm_eq_of_cellAgrees hca).1
              have hunm := allPerm_get hvalid.2.2.2.2.2 hoff
              have hsn : s.mem.perm (realBase + BitVec.ofNat 64 off) = none := by
                cases hp : s.mem.perm (realBase + BitVec.ofNat 64 off) with
                | none => rfl
                | some _ => simp [hp, Option.mapped] at hunm
              rw [hsn] at hpm
              exact hne (cellAt_eq_none_of_perm_none hclean hpm)
      }
      canonValid := {
        live_mapped_rw := fun i hi hli off hoff => by
          dsimp only [rmBase] at hi hli hoff ⊢
          rw [hfm_mz]
          by_cases hlt : i < r
          · rw [hget_lt i hlt] at hli hoff ⊢
            have hent := hag.regionsValid.entries i hlt
            have hbi : st.rm.regions[i].canonBase.toNat + st.rm.regions[i].size ≤ base.toNat :=
              hent.2.2.2.2.2
            have hcn := bv64_toNat_add_ofNat (a := st.rm.regions[i].canonBase) (k := off) (by omega)
            have hnot : ¬ (base.toNat ≤ (st.rm.regions[i].canonBase + BitVec.ofNat 64 off).toNat ∧
                (st.rm.regions[i].canonBase + BitVec.ofNat 64 off).toNat < base.toNat + size) := by omega
            simp only [hnot, ↓reduceIte]
            exact hag.canonValid.live_mapped_rw i hlt hli off hoff
          · have : i = r := by omega
            subst this; rw [hget_eq] at hoff ⊢; dsimp only at hoff ⊢
            have hcn := bv64_toNat_add_ofNat (a := base) (k := off) (by omega)
            have hin : base.toNat ≤ (base + BitVec.ofNat 64 off).toNat ∧
                (base + BitVec.ofNat 64 off).toNat < base.toNat + size := by omega
            simp only [hin]
            exact ⟨{}, 0#8, rfl⟩
        upper_only_live := fun a ha hne => by
          dsimp only [rmBase]
          rw [hfm_mz] at hne
          by_cases hin : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + size
          · exact ⟨r, by omega, by rw [hget_eq], by rw [hget_eq]; exact hin.1, by rw [hget_eq]; exact hin.2⟩
          · simp only [hin] at hne
            obtain ⟨i, hi, hli, hlo, hhi⟩ := hag.canonValid.upper_only_live a ha hne
            exact ⟨i, by omega, by rw [hget_lt i hi]; exact hli,
              by rw [hget_lt i hi]; exact hlo, by rw [hget_lt i hi]; exact hhi⟩
      }
      memAgrees := {
        live_region := fun i hi hli off hoff => by
          dsimp only [rmBase, mt', Arm64.CpuState.setMem] at hi hli hoff ⊢
          rw [hfm_mz, hs_mz]
          simp only [getMemByteTag_clearMemTagLines _ _ _ hlin, hline_iff]
          by_cases hlt : i < r
          · rw [hget_lt i hlt] at hli hoff ⊢
            dsimp only [env']; simp only [Nat.ne_of_lt hlt, ↓reduceIte]
            have hent := hag.regionsValid.entries i hlt
            have hbi : st.rm.regions[i].canonBase.toNat + st.rm.regions[i].size ≤ base.toNat :=
              hent.2.2.2.2.2
            have hbndi := hag.envValid.bounds i hlt
            have hcn := bv64_toNat_add_ofNat (a := st.rm.regions[i].canonBase) (k := off) (by omega)
            have hnot_c : ¬ (base.toNat ≤ (st.rm.regions[i].canonBase + BitVec.ofNat 64 off).toNat ∧
                (st.rm.regions[i].canonBase + BitVec.ofNat 64 off).toNat < base.toNat + size) := by omega
            have hnot_r : ¬ (realBase.toNat ≤ (env i + BitVec.ofNat 64 off).toNat ∧
                (env i + BitVec.ofNat 64 off).toNat < realBase.toNat + size) := fun hin => by
              have hk : (env i + BitVec.ofNat 64 off).toNat - realBase.toNat < size := by omega
              have heq := bv64_add_sub_cancel hin.1
              have hunm := allPerm_get hvalid.2.2.2.2.2 hk
              rw [heq] at hunm
              obtain ⟨vm, b, hcell⟩ := hag.canonValid.live_mapped_rw i hlt hli off hoff
              have hpm := (perm_eq_of_cellAgrees (hag.memAgrees.live_region i hlt hli off hoff)).1
              rw [← hpm] at hunm; simp [Mem.perm, fmToMemory, hcell, Option.mapped] at hunm
            simp only [hnot_c, hnot_r, ↓reduceIte]
            exact cellAgrees_upd_env (htb.mem _) (hag.memAgrees.live_region i hlt hli off hoff)
          · have : i = r := by omega
            subst this; rw [hget_eq] at hoff ⊢; dsimp only at hoff ⊢
            dsimp only [env']; simp only [↓reduceIte]
            have hcn := bv64_toNat_add_ofNat (a := base) (k := off) (by omega)
            have hrn := bv64_toNat_add_ofNat (a := realBase) (k := off) (by omega)
            have hinc : base.toNat ≤ (base + BitVec.ofNat 64 off).toNat ∧
                (base + BitVec.ofNat 64 off).toNat < base.toNat + size := by omega
            have hinr : realBase.toNat ≤ (realBase + BitVec.ofNat 64 off).toNat ∧
                (realBase + BitVec.ofNat 64 off).toNat < realBase.toNat + size := by omega
            simp only [hinc, hinr, and_self, ↓reduceIte, cellAgrees_concrete_iff]
        non_region_base := fun a hnr ha => by
          dsimp only [rmBase, mt', Arm64.CpuState.setMem] at hnr ⊢
          rw [hfm_mz, hs_mz]
          simp only [getMemByteTag_clearMemTagLines _ _ _ hlin, hline_iff]
          have hnot_c : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + size) := by omega
          have hnot_r : ¬ (realBase.toNat ≤ a.toNat ∧ a.toNat < realBase.toNat + size) := fun hin =>
            hnr r (by omega) ⟨by rw [hget_eq], by dsimp only [env']; simp [hin.1],
              by dsimp only [env']; simp [hget_eq, hin.2]⟩
          simp only [hnot_c, hnot_r, ↓reduceIte]
          have hnr_old : ∀ i (hi : i < r), ¬ InRealRegion st.rm.regions env a i hi := fun i hi hir =>
            hnr i (by omega) ⟨by rw [hget_lt i hi]; exact hir.1,
              by dsimp only [env']; simp only [Nat.ne_of_lt hi, ↓reduceIte]; exact hir.2.1,
              by dsimp only [env']; simp only [Nat.ne_of_lt hi, ↓reduceIte]; rw [hget_lt i hi]; exact hir.2.2⟩
          exact cellAgrees_upd_env (htb.mem a) (hag.memAgrees.non_region_base a hnr_old ha)
        non_region_upper := fun a hnr ha => by
          dsimp only [rmBase, Arm64.CpuState.setMem] at hnr ⊢
          rw [hs_mz]
          have hnot_r : ¬ (realBase.toNat ≤ a.toNat ∧ a.toNat < realBase.toNat + size) := fun hin =>
            hnr r (by omega) ⟨by rw [hget_eq], by dsimp only [env']; simp [hin.1],
              by dsimp only [env']; simp [hget_eq, hin.2]⟩
          simp only [hnot_r, ↓reduceIte]
          have hnr_old : ∀ i (hi : i < r), ¬ InRealRegion st.rm.regions env a i hi := fun i hi hir =>
            hnr i (by omega) ⟨by rw [hget_lt i hi]; exact hir.1,
              by dsimp only [env']; simp only [Nat.ne_of_lt hi, ↓reduceIte]; exact hir.2.1,
              by dsimp only [env']; simp only [Nat.ne_of_lt hi, ↓reduceIte]; rw [hget_lt i hi]; exact hir.2.2⟩
          exact hag.memAgrees.non_region_upper a hnr_old ha
      }
      gprAgrees := fun idx h31 => regTag_agrees_upd_env (htb.gpr idx h31) (hag.gprAgrees idx h31)
      vregAgrees := fun idx => vregTag_agrees_upd_env (htb.vreg idx) (hag.vregAgrees idx)
      sp := hag.sp, pc := hag.pc, pstate := hag.pstate, tpidrEl0 := hag.tpidrEl0,
      fpsr := hag.fpsr, brkStart := hag.brkStart, brk := hag.brk,
      physMemAvail := hag.physMemAvail, fs := hag.fs, exclFails := hag.exclFails,
      trace := hag.trace, status := hag.status, sigAltStack := hag.sigAltStack
    }
  have hpa := relocAgrees_setPhysMemAvail hmid
    (p1 := st.fs.physMemAvail - size) (p2 := s.physMemAvail - size) (by rw [hag.physMemAvail])
  have hx0 : RegTag.Agrees env' base realBase (.ptr r 0#64) :=
    regTag_agrees_ptr_iff.mpr (by dsimp only [env']; simp)
  have hclean' : CellsHavePerm
      (((fastSetPhysMemAvail (st.fs.setMem (st.fs.mem.mapZeroB base size))
        (st.fs.physMemAvail - size)).writeReg64 Reg.x0 base).advancePC.mem) := by
    rw [advancePC_mem, writeReg64_mem, fastSetPhysMemAvail_mem, setMem_mem, ← FastMem.mapZero_eq_batched]
    exact cellsHavePerm_mapZero hclean base size
  have htb_mid : TagsBounded rmBase := {
    gpr := fun idx h31 => regTagBounded_mono (by simp [rmBase, regs']) (htb.gpr idx h31)
    vreg := fun idx => vregTagBounded_mono (by simp [rmBase, regs']) (htb.vreg idx)
    mem := fun a => byteTagBounded_mono (by simp [rmBase, regs'])
      ((tagsBounded_clearMemTagLines htb hlin).mem a)
  }
  have htb' : TagsBounded (setGprTag rmBase Reg.x0 (.ptr r 0#64)) :=
    tagsBounded_setGprTag htb_mid Reg.x0 (regTagBounded_ptr (by simp [rmBase, regs', r]) 0#64)
  have hres := relocAgrees_advancePC (relocAgrees_writeX0_tag hpa hx0)
  dsimp only at hres
  exact ⟨env', hres, hclean', htb', keepsFrozen_mapZero s.mem realBase size, rfl, rfl, rfl⟩

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallMmap
