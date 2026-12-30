/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Mm.Madvise
public import ProofLib.Core.ModelVmSyscallsCore

/-!
# Architecture-Neutral Virtual-Memory `madvise` Syscall Core (`ProofLib.Core.ModelVmMadviseCore`)

- **Layer / Role**: Internal engine VM syscall library (`ProofLib:Core`, zero ISA-specific
  imports).
- **Purpose**:
  1. Pointwise `AsmCore.Memory` preservation lemmas for `Mem.zeroNonFrozen` and
     `Mem.madvFreeNonFrozen`.
  2. Frame-preserving `LinuxMemRel` update lemmas for `MADV_DONTNEED` (`zeroNonFrozen`) and
     `MADV_FREE` (`madvFreeNonFrozen`), plus anonymous-range extraction (`fragAnonRange`).
  3. ISA-agnostic `LinuxSyscallStep` soundness theorems for `AsmCore.execMadvise`:
     `invalid_advice`, `zero`, `noop`, `wipeonfork`, `dontneed`, and `free`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore
open AsmCore.Process hiding pageAlignUp

local infixr:65 " ⊙ " => Iris.ORA.op
private local instance : Std.Associative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := LinuxMemFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

/-! ## 1. Pure `Memory` Pointwise Lemmas (`zeroNonFrozen` & `madvFreeNonFrozen`) -/

namespace LinuxMem

theorem zeroNonFrozen_keepsFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    KeepsFrozen m (m.zeroNonFrozen base len) := fun _ hf => by
  simp only [Mem.zeroNonFrozen, hf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem madvFreeNonFrozen_keepsFrozen (m : Memory) (base : BitVec 64) (len : Nat) :
    KeepsFrozen m (m.madvFreeNonFrozen base len) := fun _ hf => by
  simp only [Mem.madvFreeNonFrozen, hf, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem zeroNonFrozen_cells_in (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : (a - base).toNat < len)
    (hmp : (m.perm a).mapped = true) (hnf : (m.perm a).frozen = false) :
    (m.zeroNonFrozen base len).cells a =
      some ((m.perm a).map (fun p => (p, { lazyFree := false, anon := m.isAnon a })), 0#8) := by
  unfold Mem.zeroNonFrozen
  simp only [hidx, hmp, hnf, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]

theorem zeroNonFrozen_cells_out (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : ¬ (a - base).toNat < len) :
    (m.zeroNonFrozen base len).cells a = m.cells a := by
  unfold Mem.zeroNonFrozen
  simp only [hidx, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem zeroNonFrozen_perm (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.zeroNonFrozen base len).perm a = m.perm a := by
  have hc : (m.zeroNonFrozen base len).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some ((m.perm a).map (fun p => (p, { lazyFree := false, anon := m.isAnon a })), 0#8)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hmp : (m.perm a).mapped = true :=
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.2
    obtain ⟨p0, hp0⟩ : ∃ p0, m.perm a = some p0 := Option.isSome_iff_exists.mp hmp
    simp only [h, ↓reduceIte] at hc
    rw [hp0] at hc ⊢
    simp only [Mem.perm, hc, Option.map]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc
    simp only [Mem.perm, hc]

theorem zeroNonFrozen_isAnon (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.zeroNonFrozen base len).isAnon a = m.isAnon a := by
  have hc : (m.zeroNonFrozen base len).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some ((m.perm a).map (fun p => (p, { lazyFree := false, anon := m.isAnon a })), 0#8)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hmp : (m.perm a).mapped = true :=
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.2
    obtain ⟨p0, hp0⟩ : ∃ p0, m.perm a = some p0 := Option.isSome_iff_exists.mp hmp
    simp only [h, ↓reduceIte] at hc
    rw [hp0] at hc
    simp only [Mem.isAnon, hc, Option.map]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc
    simp only [Mem.isAnon, hc]

theorem zeroNonFrozen_userVaMapped {vaLimit : Nat} {m : Memory}
    (hva : UserVaMappedCore vaLimit m) (base : BitVec 64) (len : Nat) :
    UserVaMappedCore vaLimit (m.zeroNonFrozen base len) :=
  fun a hm => hva a (zeroNonFrozen_perm m base len a ▸ hm)

theorem madvFreeNonFrozen_cells_in (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : (a - base).toNat < len)
    (hmp : (m.perm a).mapped = true) (hnf : (m.perm a).frozen = false) :
    (m.madvFreeNonFrozen base len).cells a =
      some ((m.perm a).map (fun p => (p, { lazyFree := true, anon := m.isAnon a })), m.read8 a) := by
  unfold Mem.madvFreeNonFrozen
  simp only [hidx, hmp, hnf, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]

theorem madvFreeNonFrozen_cells_out (m : Memory) (base : BitVec 64) (len : Nat) {a : BitVec 64}
    (hidx : ¬ (a - base).toNat < len) :
    (m.madvFreeNonFrozen base len).cells a = m.cells a := by
  unfold Mem.madvFreeNonFrozen
  simp only [hidx, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem madvFreeNonFrozen_perm (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.madvFreeNonFrozen base len).perm a = m.perm a := by
  have hc : (m.madvFreeNonFrozen base len).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some ((m.perm a).map (fun p => (p, { lazyFree := true, anon := m.isAnon a })), m.read8 a)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hmp : (m.perm a).mapped = true :=
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.2
    obtain ⟨p0, hp0⟩ : ∃ p0, m.perm a = some p0 := Option.isSome_iff_exists.mp hmp
    simp only [h, ↓reduceIte] at hc
    rw [hp0] at hc ⊢
    simp only [Mem.perm, hc, Option.map]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc
    simp only [Mem.perm, hc]

theorem madvFreeNonFrozen_isAnon (m : Memory) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m.madvFreeNonFrozen base len).isAnon a = m.isAnon a := by
  have hc : (m.madvFreeNonFrozen base len).cells a =
      if (a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen then
        some ((m.perm a).map (fun p => (p, { lazyFree := true, anon := m.isAnon a })), m.read8 a)
      else m.cells a := rfl
  by_cases h : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
  · have hmp : (m.perm a).mapped = true :=
      (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1 |>.2
    obtain ⟨p0, hp0⟩ : ∃ p0, m.perm a = some p0 := Option.isSome_iff_exists.mp hmp
    simp only [h, ↓reduceIte] at hc
    rw [hp0] at hc
    simp only [Mem.isAnon, hc, Option.map]
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hc
    simp only [Mem.isAnon, hc]

theorem madvFreeNonFrozen_userVaMapped {vaLimit : Nat} {m : Memory}
    (hva : UserVaMappedCore vaLimit m) (base : BitVec 64) (len : Nat) :
    UserVaMappedCore vaLimit (m.madvFreeNonFrozen base len) :=
  fun a hm => hva a (madvFreeNonFrozen_perm m base len a ▸ hm)

end LinuxMem

/-! ## 2. `LinuxMemRel` Frame-Preserving Updates (`allAnon`, `zeroNonFrozen`, `madvFreeNonFrozen`) -/

section LinuxMemRelMadvise

variable {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}

/-- Extract `m.allAnon addr size = true` from `fragAnonRange addr size` on a mapped range. -/
theorem linuxMemRel_allAnon_of_fragAnonRange {addr : BitVec 64} {size : Nat} {frame : LinuxMemFrag}
    (hsize64 : size ≤ 2 ^ 64)
    (hall_mp : m.allPerm (·.mapped) addr size = true)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragAnonRange addr size ⊙ frame)) :
    m.allAnon addr size = true := by
  have hr_an := linuxMemRel_mono_left hrel
  refine LinuxMem.allAnon_of_pointwise fun i hi => ?_
  let a := addr + BitVec.ofNat 64 i
  have hsub : (a - addr).toNat = i := LinuxMem.sub_add_ofNat64_toNat (by omega)
  have hlt : (a - addr).toNat < size := by omega
  have hfan : (LinuxMemFrag.fragAnonRange addr size).os.anonMem a = some (Iris.toAgree ⟨true⟩) := by
    simp only [LinuxMemFrag.fragAnonRange, hsize64, hlt, ↓reduceIte]
  have hmp : (m.perm a).mapped = true := LinuxMem.pointwise_of_allPerm hall_mp hi
  exact (hr_an.2.2.1 a _ hfan).2.1 hmp

/-- Frame-preserving `zeroNonFrozen` update (`MADV_DONTNEED`) on an owned RW anonymous region
    `RawMunmapRegionCore f addr size size ⊙ fragAnonRange addr size`: yields zero-filled
    `fragPtsTo addr (.own 1) (List.replicate size 0#8)` (with `lazyFree = false`) and preserves
    `fragAnonRange addr size`. -/
theorem linuxMemRel_zeroNonFrozen_rw {f frame : LinuxMemFrag} {addr : BitVec 64} {size : Nat}
    (hr : RawMunmapRegionCore f addr size size)
    (hrel : LinuxMemRel cfg m os (f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame)) :
    m.allPerm (fun p => !p.frozen) addr size = true ∧
    m.allPerm (·.mapped) addr size = true ∧
    m.allAnon addr size = true ∧
    LinuxMemRel cfg (m.zeroNonFrozen addr size) os
      (LinuxMemFrag.fragPtsTo addr (.own 1) (List.replicate size 0#8) ⊙
        LinuxMemFrag.fragAnonRange addr size ⊙ frame) := by
  obtain ⟨hsize64, _, hall_nf, hall_mp, hcnt, _⟩ :=
    linuxMemRel_rawMunmapRegion_props hr (by
      rwa [show f ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  have hall_an : m.allAnon addr size = true :=
    linuxMemRel_allAnon_of_fragAnonRange hsize64 hall_mp (by
      rwa [show LinuxMemFrag.fragAnonRange addr size ⊙ (f ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  obtain ⟨g, hg, _, hrel_g⟩ :=
    isExclDataFragCore_of_rawMunmapRegionCore hr (by
      rwa [show f ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  refine ⟨hall_nf, hall_mp, hall_an, ?_⟩
  let bs : List (BitVec 8) := List.replicate size 0#8
  have hbs64 : bs.length ≤ 2 ^ 64 := by simp [bs, hsize64]
  have hperm_rw_in : ∀ a : BitVec 64, (a - addr).toNat < size → m.perm a = some Perm.rw := by
    intro a hidx
    have hbeq := LinuxMem.pointwise_of_countPerm_eq_len (p := (· == some Perm.rw)) hcnt hidx
    rw [LinuxMem.add_sub_toNat_cancel] at hbeq
    exact eq_of_beq hbeq
  refine linuxMemRel_of_mem_same_perm (f := g ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame))
    (LinuxMem.zeroNonFrozen_perm m addr size)
    (LinuxMem.zeroNonFrozen_isAnon m addr size)
    (LinuxMem.zeroNonFrozen_keepsFrozen m addr size)
    (by
      funext a
      change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).codeMem a •
          ((LinuxMemFrag.fragAnonRange addr size).codeMem a • frame.codeMem a) =
        g.codeMem a • ((LinuxMemFrag.fragAnonRange addr size).codeMem a • frame.codeMem a)
      rw [hg.hcode]; rfl)
    (by
      change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).os •
          ((LinuxMemFrag.fragAnonRange addr size).os • frame.os) =
        g.os • ((LinuxMemFrag.fragAnonRange addr size).os • frame.os)
      rw [hg.hos]; rfl)
    (fun a c hc => ?_) hrel_g
  change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a •
    ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c at hc
  change (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a • frame.dataMem a = some c at hc
  by_cases hidx : (a - addr).toNat < bs.length
  · have hidx_sz : (a - addr).toNat < size := by simpa [bs] using hidx
    obtain ⟨tag, hga⟩ := hg.hdata_in a hidx_sz
    obtain ⟨hfr_none, _⟩ := dataCellRel_op_excl_frame_none (m := m) (a := a) (tag := tag)
      (fc := frame.dataMem a) fun c0 hc0 => hrel_g.1 a c0 (by
        change g.dataMem a • ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c0
        change g.dataMem a • frame.dataMem a = some c0
        rw [hga]; exact hc0)
    have hfp : (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a =
        some (.inr (.own 1, Iris.toAgree ⟨0#8⟩)) := by
      simp only [LinuxMemFrag.fragPtsTo, hbs64, hidx, ↓reduceIte, ↓reduceDIte, bs, List.getElem_replicate]
    rw [hfp, hfr_none] at hc
    injection hc with hc_eq; subst hc_eq
    have hperm_a := hperm_rw_in a hidx_sz
    have hmp : (m.perm a).mapped = true := by rw [hperm_a]; rfl
    have hnf : (m.perm a).frozen = false := by rw [hperm_a]; rfl
    have hm'_cell := LinuxMem.zeroNonFrozen_cells_in m addr size hidx_sz hmp hnf
    rw [hperm_a] at hm'_cell
    refine ⟨Iris.DFrac.valid_own_one, 0#8, rfl, ?_, ?_, ?_⟩
    · simp [Mem.isLazyFree, hm'_cell]
    · simp [Mem.read8, hm'_cell]
    · simp [Mem.perm, hm'_cell]
  · have hidx_sz : ¬ (a - addr).toNat < size := by simpa [bs] using hidx
    have hfp : (LinuxMemFrag.fragPtsTo addr (.own 1) bs).dataMem a = none := by
      simp only [LinuxMemFrag.fragPtsTo, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
    rw [hfp] at hc
    have hdc : DataCellRel m a c := hrel_g.1 a c (by
      change g.dataMem a • ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c
      change g.dataMem a • frame.dataMem a = some c
      rw [hg.hdata_out a hidx_sz]; exact hc)
    exact LinuxMem.dataCellRel_congr_cells (LinuxMem.zeroNonFrozen_cells_out m addr size hidx_sz) hdc

private def fragProtNoneSel (isZero : Bool) (addr : BitVec 64) (size : Nat) : LinuxMemFrag :=
  if isZero then LinuxMemFrag.fragProtNoneZero addr size else LinuxMemFrag.fragProtNone addr size

/-- Frame-preserving `zeroNonFrozen` update (`MADV_DONTNEED` / `MADV_DONTNEED_LOCKED`) on a
    `PROT_NONE` anonymous region (`fragProtNone` or `fragProtNoneZero` paired with `fragAnonRange`):
    preserves `Perm.protNone` and zero-fills every byte, producing either `fragProtNone` or
    `fragProtNoneZero` while preserving `fragAnonRange`. -/
private theorem linuxMemRel_zeroNonFrozen_protNone_sel (isZeroIn isZeroOut : Bool)
    {frame : LinuxMemFrag} {addr : BitVec 64} {size : Nat}
    (hsize64 : size ≤ 2 ^ 64)
    (hrel : LinuxMemRel cfg m os
      (fragProtNoneSel isZeroIn addr size ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame)) :
    m.allPerm (fun p => !p.frozen) addr size = true ∧
    m.allPerm (·.mapped) addr size = true ∧
    m.allAnon addr size = true ∧
    LinuxMemRel cfg (m.zeroNonFrozen addr size) os
      (fragProtNoneSel isZeroOut addr size ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame) := by
  have hreg : RawMunmapRegionCore (fragProtNoneSel isZeroIn addr size) addr size 0 := by
    cases isZeroIn with
    | false => exact RawMunmapRegionCore.protNone addr size hsize64
    | true => exact RawMunmapRegionCore.protNoneZero addr size hsize64
  obtain ⟨_, _, hall_nf, hall_mp, _, _⟩ :=
    linuxMemRel_rawMunmapRegion_props hreg (by
      rwa [show fragProtNoneSel isZeroIn addr size ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame) =
        fragProtNoneSel isZeroIn addr size ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  have hall_an : m.allAnon addr size = true :=
    linuxMemRel_allAnon_of_fragAnonRange hsize64 hall_mp (by
      rwa [show LinuxMemFrag.fragAnonRange addr size ⊙ (fragProtNoneSel isZeroIn addr size ⊙ frame) =
        fragProtNoneSel isZeroIn addr size ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  refine ⟨hall_nf, hall_mp, hall_an, ?_⟩
  have hcode_eq :
      (fragProtNoneSel isZeroOut addr size ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame).codeMem =
      (fragProtNoneSel isZeroIn addr size ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame).codeMem := by
    cases isZeroIn <;> cases isZeroOut <;> rfl
  have hos_eq :
      (fragProtNoneSel isZeroOut addr size ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame).os =
      (fragProtNoneSel isZeroIn addr size ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame).os := by
    cases isZeroIn <;> cases isZeroOut <;> rfl
  refine linuxMemRel_of_mem_same_perm
    (f := fragProtNoneSel isZeroIn addr size ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame)
    (LinuxMem.zeroNonFrozen_perm m addr size)
    (LinuxMem.zeroNonFrozen_isAnon m addr size)
    (LinuxMem.zeroNonFrozen_keepsFrozen m addr size)
    hcode_eq hos_eq (fun a c hc => ?_) hrel
  change (fragProtNoneSel isZeroOut addr size).dataMem a •
    ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c at hc
  change (fragProtNoneSel isZeroOut addr size).dataMem a • frame.dataMem a = some c at hc
  by_cases hidx : (a - addr).toNat < size
  · have hfr_and_perm : frame.dataMem a = none ∧ m.perm a = some Perm.protNone := by
      cases isZeroIn with
      | false =>
        have hin : (fragProtNoneSel false addr size).dataMem a = some (.inl (.excl ⟨.protNone⟩)) := by
          simp only [fragProtNoneSel, Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.fragProtNone,
            hsize64, hidx]
        obtain ⟨hfr0, hdc⟩ := dataCellRel_op_excl_frame_none (m := m) (a := a) (tag := .protNone)
          (fc := frame.dataMem a) fun c0 hc0 => hrel.1 a c0 (by
            change (fragProtNoneSel false addr size).dataMem a •
              ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c0
            change (fragProtNoneSel false addr size).dataMem a • frame.dataMem a = some c0
            rw [hin]; exact hc0)
        exact ⟨hfr0, hdc.1⟩
      | true =>
        have hin : (fragProtNoneSel true addr size).dataMem a = some (.inl (.excl ⟨.protNoneZero⟩)) := by
          simp only [fragProtNoneSel, ↓reduceIte, LinuxMemFrag.fragProtNoneZero, hsize64, hidx]
        obtain ⟨hfr0, hdc⟩ := dataCellRel_op_excl_frame_none (m := m) (a := a) (tag := .protNoneZero)
          (fc := frame.dataMem a) fun c0 hc0 => hrel.1 a c0 (by
            change (fragProtNoneSel true addr size).dataMem a •
              ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c0
            change (fragProtNoneSel true addr size).dataMem a • frame.dataMem a = some c0
            rw [hin]; exact hc0)
        exact ⟨hfr0, hdc.1⟩
    obtain ⟨hfr0, hperm_a⟩ := hfr_and_perm
    have hmp : (m.perm a).mapped = true := by rw [hperm_a]; rfl
    have hnf : (m.perm a).frozen = false := by rw [hperm_a]; rfl
    have hm'_cell := LinuxMem.zeroNonFrozen_cells_in m addr size hidx hmp hnf
    rw [hperm_a] at hm'_cell
    cases isZeroOut with
    | false =>
      have hout : (fragProtNoneSel false addr size).dataMem a = some (.inl (.excl ⟨.protNone⟩)) := by
        simp only [fragProtNoneSel, Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.fragProtNone,
          hsize64, hidx]
      rw [hout, hfr0] at hc; injection hc with hc_eq; subst hc_eq
      exact ⟨by simp [Mem.perm, hm'_cell], by simp [Mem.isLazyFree, hm'_cell]⟩
    | true =>
      have hout : (fragProtNoneSel true addr size).dataMem a = some (.inl (.excl ⟨.protNoneZero⟩)) := by
        simp only [fragProtNoneSel, ↓reduceIte, LinuxMemFrag.fragProtNoneZero, hsize64, hidx]
      rw [hout, hfr0] at hc; injection hc with hc_eq; subst hc_eq
      exact ⟨by simp [Mem.perm, hm'_cell], by simp [Mem.read8, hm'_cell],
        by simp [Mem.isLazyFree, hm'_cell]⟩
  · have hout : (fragProtNoneSel isZeroOut addr size).dataMem a = none := by
      cases isZeroOut <;>
        simp only [fragProtNoneSel, Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.fragProtNone,
          LinuxMemFrag.fragProtNoneZero, hsize64, hidx]
    have hin : (fragProtNoneSel isZeroIn addr size).dataMem a = none := by
      cases isZeroIn <;>
        simp only [fragProtNoneSel, Bool.false_eq_true, ↓reduceIte, LinuxMemFrag.fragProtNone,
          LinuxMemFrag.fragProtNoneZero, hsize64, hidx]
    rw [hout] at hc
    have hdc : DataCellRel m a c := hrel.1 a c (by
      change (fragProtNoneSel isZeroIn addr size).dataMem a •
        ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c
      change (fragProtNoneSel isZeroIn addr size).dataMem a • frame.dataMem a = some c
      rw [hin]; exact hc)
    exact LinuxMem.dataCellRel_congr_cells (LinuxMem.zeroNonFrozen_cells_out m addr size hidx) hdc

/-- Frame-preserving `madvFreeNonFrozen` update (`MADV_FREE`) on an owned RW anonymous region
    `RawMunmapRegionCore f addr size size ⊙ fragAnonRange addr size`: marks `[addr, addr + size)`
    as `fragLazyFree addr size` and preserves `fragAnonRange addr size`. -/
theorem linuxMemRel_madvFreeNonFrozen_rw {f frame : LinuxMemFrag} {addr : BitVec 64} {size : Nat}
    (hr : RawMunmapRegionCore f addr size size)
    (hrel : LinuxMemRel cfg m os (f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame)) :
    m.allPerm (fun p => !p.frozen) addr size = true ∧
    m.allPerm (·.mapped) addr size = true ∧
    m.allAnon addr size = true ∧
    LinuxMemRel cfg (m.madvFreeNonFrozen addr size) os
      (LinuxMemFrag.fragLazyFree addr size ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame) := by
  obtain ⟨hsize64, _, hall_nf, hall_mp, hcnt, _⟩ :=
    linuxMemRel_rawMunmapRegion_props hr (by
      rwa [show f ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  have hall_an : m.allAnon addr size = true :=
    linuxMemRel_allAnon_of_fragAnonRange hsize64 hall_mp (by
      rwa [show LinuxMemFrag.fragAnonRange addr size ⊙ (f ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  obtain ⟨g, hg, _, hrel_g⟩ :=
    isExclDataFragCore_of_rawMunmapRegionCore hr (by
      rwa [show f ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame) =
        f ⊙ LinuxMemFrag.fragAnonRange addr size ⊙ frame by ac_rfl])
  refine ⟨hall_nf, hall_mp, hall_an, ?_⟩
  have hperm_rw_in : ∀ a : BitVec 64, (a - addr).toNat < size → m.perm a = some Perm.rw := by
    intro a hidx
    have hbeq := LinuxMem.pointwise_of_countPerm_eq_len (p := (· == some Perm.rw)) hcnt hidx
    rw [LinuxMem.add_sub_toNat_cancel] at hbeq
    exact eq_of_beq hbeq
  refine linuxMemRel_of_mem_same_perm (f := g ⊙ (LinuxMemFrag.fragAnonRange addr size ⊙ frame))
    (LinuxMem.madvFreeNonFrozen_perm m addr size)
    (LinuxMem.madvFreeNonFrozen_isAnon m addr size)
    (LinuxMem.madvFreeNonFrozen_keepsFrozen m addr size)
    (by
      funext a
      change (LinuxMemFrag.fragLazyFree addr size).codeMem a •
          ((LinuxMemFrag.fragAnonRange addr size).codeMem a • frame.codeMem a) =
        g.codeMem a • ((LinuxMemFrag.fragAnonRange addr size).codeMem a • frame.codeMem a)
      rw [hg.hcode]; rfl)
    (by
      change (LinuxMemFrag.fragLazyFree addr size).os •
          ((LinuxMemFrag.fragAnonRange addr size).os • frame.os) =
        g.os • ((LinuxMemFrag.fragAnonRange addr size).os • frame.os)
      rw [hg.hos]; rfl)
    (fun a c hc => ?_) hrel_g
  change (LinuxMemFrag.fragLazyFree addr size).dataMem a •
    ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c at hc
  change (LinuxMemFrag.fragLazyFree addr size).dataMem a • frame.dataMem a = some c at hc
  by_cases hidx : (a - addr).toNat < size
  · obtain ⟨tag, hga⟩ := hg.hdata_in a hidx
    obtain ⟨hfr_none, _⟩ := dataCellRel_op_excl_frame_none (m := m) (a := a) (tag := tag)
      (fc := frame.dataMem a) fun c0 hc0 => hrel_g.1 a c0 (by
        change g.dataMem a • ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c0
        change g.dataMem a • frame.dataMem a = some c0
        rw [hga]; exact hc0)
    have hfl : (LinuxMemFrag.fragLazyFree addr size).dataMem a = some (.inl (.excl ⟨.lazyFree⟩)) := by
      simp only [LinuxMemFrag.fragLazyFree, hsize64, hidx, ↓reduceIte]
    rw [hfl, hfr_none] at hc
    injection hc with hc_eq; subst hc_eq
    show (m.madvFreeNonFrozen addr size).perm a = some Perm.rw
    rw [LinuxMem.madvFreeNonFrozen_perm]
    exact hperm_rw_in a hidx
  · have hfl : (LinuxMemFrag.fragLazyFree addr size).dataMem a = none := by
      simp only [LinuxMemFrag.fragLazyFree, hsize64, hidx, ↓reduceIte]
    rw [hfl] at hc
    have hdc : DataCellRel m a c := hrel_g.1 a c (by
      change g.dataMem a • ((LinuxMemFrag.fragAnonRange addr size).dataMem a • frame.dataMem a) = some c
      change g.dataMem a • frame.dataMem a = some c
      rw [hg.hdata_out a hidx]; exact hc)
    exact LinuxMem.dataCellRel_congr_cells (LinuxMem.madvFreeNonFrozen_cells_out m addr size hidx) hdc

end LinuxMemRelMadvise

/-! ## 3. ISA-Agnostic `LinuxSyscallStep` Theorems for `AsmCore.execMadvise` -/

private theorem signExtend_truncate32_of_isMadviseNoopHint {x : BitVec 64}
    (h : isMadviseNoopHint x = true) :
    (x.truncate 32).signExtend 64 = x := by
  unfold isMadviseNoopHint at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide

private theorem execMadvise_noop_of_isMadviseNoopHint {x : BitVec 64}
    (h : isMadviseNoopHint x = true) :
    (x == MADV_NORMAL || x == MADV_RANDOM || x == MADV_SEQUENTIAL ||
     x == MADV_WILLNEED || x == MADV_DONTFORK || x == MADV_DOFORK ||
     x == MADV_HUGEPAGE || x == MADV_NOHUGEPAGE ||
     x == MADV_DONTDUMP || x == MADV_DODUMP || x == MADV_KEEPONFORK ||
     x == MADV_COLD || x == MADV_PAGEOUT) = true ∧
    (x == MADV_DONTNEED || x == MADV_DONTNEED_LOCKED) = false ∧
    (x == MADV_FREE) = false ∧
    (x == MADV_WIPEONFORK) = false ∧
    (x == MADV_MERGEABLE || x == MADV_UNMERGEABLE ||
     x == MADV_POPULATE_READ || x == MADV_POPULATE_WRITE ||
     x == MADV_COLLAPSE) = false := by
  unfold isMadviseNoopHint at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide

private theorem not_rel_advice_of_invalid {advice : BitVec 64}
    (hinv : isMadviseBehaviorValid advice = false) :
    (advice == MADV_MERGEABLE || advice == MADV_UNMERGEABLE ||
     advice == MADV_POPULATE_READ || advice == MADV_POPULATE_WRITE ||
     advice == MADV_COLLAPSE) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((h | h) | h) | h) | h <;> (rw [h] at hinv; cases hinv)

private theorem madvise_guards_of_le_vaLimit (env : LinuxSyscallEnv) {x0 x1 : BitVec 64}
    (hpg : x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < x1.toNat)
    (hlim : x0.toNat + pageAlignUp x1.toNat ≤ env.cfg.vaLimit) :
    env.abi.untagAddr x0 = x0 ∧
    (x0.toNat % PAGE_SIZE != 0 || !decide (x1.toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
      !decide (x0.toNat + pageAlignUp x1.toNat < 2 ^ 64)) = false ∧
    (x1.toNat == 0) = false ∧
    (!decide (x0.toNat + pageAlignUp x1.toNat ≤ env.abi.userVaLimit.toNat)) = false := by
  have hlim48 := env.cfg.vaLimit_le
  have hle_pg : x1.toNat ≤ pageAlignUp x1.toNat := le_pageAlignUp x1.toNat
  have hps : PAGE_SIZE = 4096 := rfl
  have hlen_bound : x1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by omega
  have hsum_lt64 : x0.toNat + pageAlignUp x1.toNat < 2 ^ 64 := by omega
  have hsum_lim : x0.toNat + pageAlignUp x1.toNat ≤ env.abi.userVaLimit.toNat := by
    rw [env.vaLimit_eq]; exact hlim
  refine ⟨env.untag_of_le x0 (by omega), ?_, ?_, ?_⟩
  · rw [decide_eq_true hlen_bound, decide_eq_true hsum_lt64]; simp [hpg]
  · exact beq_eq_false_iff_ne.mpr (by omega)
  · rw [decide_eq_true hsum_lim]; rfl

/-- `madvise` with any `advice` whose sign-extended 32-bit value fails Linux `7.3`'s upfront
    `madvise_behavior_valid` check: returns `-EINVAL` immediately before alignment, length, or
    VMA checks, preserving memory and `physMemAvail`. -/
theorem linuxStep_madvise_invalid_advice (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hinv : isMadviseBehaviorValid ((args.a2.truncate 32).signExtend 64) = false) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args {} onExit onOom
      (fun ret fPost => ret = -EINVAL ∧ fPost = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  unfold AsmCore.execMadvise
  dsimp only
  change (if !isMadviseBehaviorValid ((args.a2.truncate 32).signExtend 64) then
    SyscallResult.retVal m os (-EINVAL) else _) = SyscallResult.retVal m os (-EINVAL)
  rw [hinv]; rfl

/-- `madvise` with `len = 0` (`args.a1 = 0#64`) and any modeled `advice`: returns `0` without
    modifying memory or `physMemAvail`. -/
theorem linuxStep_madvise_zero (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED ∨ args.a2 = MADV_FREE ∨ args.a2 = MADV_WIPEONFORK ∨
      isMadviseNoopHint args.a2 = true)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64)
    (hlim : args.a0.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  have hse : (args.a2.truncate 32).signExtend 64 = args.a2 := by
    rcases hadv with hdn | hfr | hwf | hnoop
    · rw [hdn]; decide
    · rw [hfr]; decide
    · rw [hwf]; decide
    · exact signExtend_truncate32_of_isMadviseNoopHint hnoop
  have hvalid :
      (BitVec.ult args.a2 5#64 ||
       (!BitVec.ult args.a2 8#64 && BitVec.ult args.a2 26#64) ||
       (!BitVec.ult args.a2 100#64 && BitVec.ult args.a2 104#64)) = true := by
    change isMadviseBehaviorValid args.a2 = true
    rcases hadv with hdn | hfr | hwf | hnoop
    · rw [hdn]; rfl
    · rw [hfr]; rfl
    · rw [hwf]; rfl
    · exact isMadviseBehaviorValid_of_isMadviseNoopHint hnoop
  have hadv_ok :
      (!(args.a2 == MADV_DONTNEED || args.a2 == MADV_DONTNEED_LOCKED) &&
       args.a2 != MADV_FREE && args.a2 != MADV_WIPEONFORK &&
       !(args.a2 == MADV_NORMAL || args.a2 == MADV_RANDOM || args.a2 == MADV_SEQUENTIAL ||
         args.a2 == MADV_WILLNEED || args.a2 == MADV_DONTFORK || args.a2 == MADV_DOFORK ||
         args.a2 == MADV_HUGEPAGE || args.a2 == MADV_NOHUGEPAGE ||
         args.a2 == MADV_DONTDUMP || args.a2 == MADV_DODUMP || args.a2 == MADV_KEEPONFORK ||
         args.a2 == MADV_COLD || args.a2 == MADV_PAGEOUT)) = false := by
    rcases hadv with hdn | hfr | hwf | hnoop
    · rw [hdn]; decide
    · rw [hfr]; decide
    · rw [hwf]; decide
    · rw [(execMadvise_noop_of_isMadviseNoopHint hnoop).1]; simp
  have hlim48 := env.cfg.vaLimit_le
  have heinval_f :
      (args.a0.toNat % PAGE_SIZE != 0 || !decide ((0#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
        !decide (args.a0.toNat + pageAlignUp (0#64).toNat < 2 ^ 64)) = false := by
    have hp0 : pageAlignUp (0#64).toNat = 0 := by decide
    have hlen_bound : (0#64).toNat ≤ 2 ^ 64 - PAGE_SIZE := by decide
    have hlt64 : args.a0.toNat + pageAlignUp (0#64).toNat < 2 ^ 64 := by omega
    rw [decide_eq_true hlen_bound, decide_eq_true hlt64]
    simp [hpg]
  have hlen_eq : ((0#64).toNat == 0) = true := by decide
  unfold AsmCore.execMadvise
  dsimp only
  rw [hlen0, hse]
  simp only [hvalid, hadv_ok, heinval_f, hlen_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- `madvise` with `MADV_DONTNEED_LOCKED` (`24`) and zero length (`args.a1 = 0#64`): no-op
    returning `0` without modifying memory or requiring byte ownership. -/
theorem linuxStep_madvise_dontneed_locked_zero (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED_LOCKED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64)
    (hlim : args.a0.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  have hse : (args.a2.truncate 32).signExtend 64 = args.a2 := by rw [hadv]; decide
  have hvalid :
      (BitVec.ult args.a2 5#64 ||
       (!BitVec.ult args.a2 8#64 && BitVec.ult args.a2 26#64) ||
       (!BitVec.ult args.a2 100#64 && BitVec.ult args.a2 104#64)) = true := by
    rw [hadv]; decide
  have hadv_ok :
      (!(args.a2 == MADV_DONTNEED || args.a2 == MADV_DONTNEED_LOCKED) &&
       args.a2 != MADV_FREE && args.a2 != MADV_WIPEONFORK &&
       !(args.a2 == MADV_NORMAL || args.a2 == MADV_RANDOM || args.a2 == MADV_SEQUENTIAL ||
         args.a2 == MADV_WILLNEED || args.a2 == MADV_DONTFORK || args.a2 == MADV_DOFORK ||
         args.a2 == MADV_HUGEPAGE || args.a2 == MADV_NOHUGEPAGE ||
         args.a2 == MADV_DONTDUMP || args.a2 == MADV_DODUMP || args.a2 == MADV_KEEPONFORK ||
         args.a2 == MADV_COLD || args.a2 == MADV_PAGEOUT)) = false := by
    rw [hadv]; decide
  have hlim48 := env.cfg.vaLimit_le
  have heinval_f :
      (args.a0.toNat % PAGE_SIZE != 0 || !decide ((0#64).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
        !decide (args.a0.toNat + pageAlignUp (0#64).toNat < 2 ^ 64)) = false := by
    have hp0 : pageAlignUp (0#64).toNat = 0 := by decide
    have hlen_bound : (0#64).toNat ≤ 2 ^ 64 - PAGE_SIZE := by decide
    have hlt64 : args.a0.toNat + pageAlignUp (0#64).toNat < 2 ^ 64 := by omega
    rw [decide_eq_true hlen_bound, decide_eq_true hlt64]
    simp [hpg]
  have hlen_eq : ((0#64).toNat == 0) = true := by decide
  unfold AsmCore.execMadvise
  dsimp only
  rw [hlen0, hse]
  simp only [hvalid, hadv_ok, heinval_f, hlen_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- `madvise` with any behavioral, transparent-hugepage (`MADV_HUGEPAGE`, `MADV_NOHUGEPAGE`),
    coredump (`MADV_DONTDUMP`, `MADV_DODUMP`), or `MADV_KEEPONFORK` no-op hint on an owned
    anonymous mapped region `RawMunmapRegionCore f args.a0 size refund ⊙ fragAnonRange args.a0 size`:
    returns `0` and preserves `f ⊙ fragAnonRange args.a0 size` and `physMemAvail`. -/
theorem linuxStep_madvise_noop (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : isMadviseNoopHint args.a2 = true)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrel0 : LinuxMemRel env.cfg m os (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) := hrel
  obtain ⟨hsize64, _, hall_nf, hall_mp, _, _⟩ := linuxMemRel_rawMunmapRegion_props hreg hrel0
  have hnostk : os.touchesUnfaultedStack m args.a0 size = false :=
    touchesUnfaultedStack_false_of_fragAnonRange hsize64 (by
      rwa [show LinuxMemFrag.fragAnonRange args.a0 size ⊙ f =
        f ⊙ LinuxMemFrag.fragAnonRange args.a0 size by ac_rfl])
  obtain ⟨hadv_noop, hne_dn, hne_fr, hne_wf, _⟩ := execMadvise_noop_of_isMadviseNoopHint hadv
  obtain ⟨hunt, heinval_f, hlen_beq, hlim_f⟩ := madvise_guards_of_le_vaLimit env hpg hlen_pos hlim
  have hse := signExtend_truncate32_of_isMadviseNoopHint hadv
  have hvalid :
      (BitVec.ult args.a2 5#64 ||
       (!BitVec.ult args.a2 8#64 && BitVec.ult args.a2 26#64) ||
       (!BitVec.ult args.a2 100#64 && BitVec.ult args.a2 104#64)) = true :=
    isMadviseBehaviorValid_of_isMadviseNoopHint hadv
  have hres : AsmCore.execMadvise env.abi args m os = SyscallResult.retVal m os 0#64 := by
    unfold AsmCore.execMadvise
    dsimp only
    rw [hunt, hse]
    dsimp only [size] at hnostk
    simp only [hvalid, hadv_noop, heinval_f, hlen_beq, hlim_f, hall_nf, hall_mp, hnostk,
      hne_dn, hne_fr, hne_wf,
      Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    f ⊙ LinuxMemFrag.fragAnonRange args.a0 size, fun _ h => h, rfl, rfl⟩

/-- `madvise` with `MADV_WIPEONFORK` (`18`) on an owned anonymous mapped region
    `RawMunmapRegionCore f args.a0 size refund ⊙ fragAnonRange args.a0 size`: returns `0` and
    preserves `f ⊙ fragAnonRange args.a0 size` and `physMemAvail`. -/
theorem linuxStep_madvise_wipeonfork (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_WIPEONFORK)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨hsize64, _, hall_nf, hall_mp, _, _⟩ :=
    linuxMemRel_rawMunmapRegion_props hreg hrel
  have hall_an : m.allAnon args.a0 size = true :=
    linuxMemRel_allAnon_of_fragAnonRange hsize64 hall_mp (by
      rwa [show LinuxMemFrag.fragAnonRange args.a0 size ⊙ f =
        f ⊙ LinuxMemFrag.fragAnonRange args.a0 size by ac_rfl])
  have hnostk : os.touchesUnfaultedStack m args.a0 size = false :=
    touchesUnfaultedStack_false_of_fragAnonRange hsize64 (by
      rwa [show LinuxMemFrag.fragAnonRange args.a0 size ⊙ f =
        f ⊙ LinuxMemFrag.fragAnonRange args.a0 size by ac_rfl])
  obtain ⟨hunt, heinval_f, hlen_beq, hlim_f⟩ := madvise_guards_of_le_vaLimit env hpg hlen_pos hlim
  have hse : (MADV_WIPEONFORK.truncate 32).signExtend 64 = MADV_WIPEONFORK := by decide
  have hvalid :
      (BitVec.ult MADV_WIPEONFORK 5#64 ||
       (!BitVec.ult MADV_WIPEONFORK 8#64 && BitVec.ult MADV_WIPEONFORK 26#64) ||
       (!BitVec.ult MADV_WIPEONFORK 100#64 && BitVec.ult MADV_WIPEONFORK 104#64)) = true := by decide
  have hne_dn : (MADV_WIPEONFORK == MADV_DONTNEED || MADV_WIPEONFORK == MADV_DONTNEED_LOCKED) = false := by decide
  have hne_fr : (MADV_WIPEONFORK == MADV_FREE) = false := by decide
  have hwf_eq : (MADV_WIPEONFORK == MADV_WIPEONFORK) = true := by decide
  have hres : AsmCore.execMadvise env.abi args m os = SyscallResult.retVal m os 0#64 := by
    unfold AsmCore.execMadvise
    dsimp only
    rw [hadv, hunt, hse]
    dsimp only [size] at hall_an hnostk
    simp only [hvalid, heinval_f, hlen_beq, hlim_f, hall_nf, hall_mp, hall_an, hnostk,
      hne_dn, hne_fr, hwf_eq, bne_self_eq_false,
      Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    f ⊙ LinuxMemFrag.fragAnonRange args.a0 size, fun _ h => h, rfl, rfl⟩

/-- Shared `MADV_DONTNEED` (`4`) / `MADV_DONTNEED_LOCKED` (`24`) proof helper. -/
private theorem linuxStep_madvise_dontneed_gen (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED ∨ args.a2 = MADV_DONTNEED_LOCKED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrel0 : LinuxMemRel env.cfg m os (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ {}) := by
    simpa only [LinuxMemFrag.op_empty] using hrel
  obtain ⟨hall_nf, hall_mp, hall_an, _⟩ := linuxMemRel_zeroNonFrozen_rw hreg hrel0
  have hnostk : os.touchesUnfaultedStack m args.a0 size = false :=
    touchesUnfaultedStack_false_of_fragAnonRange (rawMunmapRegionCore_bounds hreg).1 (by
      rwa [show LinuxMemFrag.fragAnonRange args.a0 size ⊙ f =
        f ⊙ LinuxMemFrag.fragAnonRange args.a0 size by ac_rfl])
  obtain ⟨hunt, heinval_f, hlen_beq, hlim_f⟩ := madvise_guards_of_le_vaLimit env hpg hlen_pos hlim
  have hse : (args.a2.truncate 32).signExtend 64 = args.a2 := by
    rcases hadv with h | h <;> (rw [h]; decide)
  have hvalid :
      (BitVec.ult args.a2 5#64 ||
       (!BitVec.ult args.a2 8#64 && BitVec.ult args.a2 26#64) ||
       (!BitVec.ult args.a2 100#64 && BitVec.ult args.a2 104#64)) = true := by
    rcases hadv with h | h <;> (rw [h]; decide)
  have hdn_eq : (args.a2 == MADV_DONTNEED || args.a2 == MADV_DONTNEED_LOCKED) = true := by
    rcases hadv with h | h <;> (rw [h]; decide)
  have hne_wf : (args.a2 == MADV_WIPEONFORK) = false := by
    rcases hadv with h | h <;> (rw [h]; decide)
  have hres : AsmCore.execMadvise env.abi args m os =
      SyscallResult.retVal (m.zeroNonFrozen args.a0 size) os 0#64 := by
    unfold AsmCore.execMadvise
    dsimp only
    rw [hunt, hse]
    dsimp only [size] at hall_nf hall_mp hall_an hnostk ⊢
    simp only [hvalid, hdn_eq, heinval_f, hlen_beq, hlim_f, hall_nf, hall_mp, hall_an, hnostk,
      hne_wf, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  refine ⟨LinuxMem.zeroNonFrozen_keepsFrozen m args.a0 size, rfl, rfl, rfl,
    LinuxMem.zeroNonFrozen_userVaMapped hva args.a0 size, hsig,
    LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
      LinuxMemFrag.fragAnonRange args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  have hfr' : LinuxMemRel env.cfg m os (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame) := by
    rwa [show f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame =
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame by ac_rfl]
  have hupd := (linuxMemRel_zeroNonFrozen_rw hreg hfr').2.2.2
  rwa [show (LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
        LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame =
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
        LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame by ac_rfl]

/-- `madvise` with `MADV_DONTNEED` (`4`) on an owned RW anonymous region
    `RawMunmapRegionCore f args.a0 size size ⊙ fragAnonRange args.a0 size`: synchronously
    zero-fills `[args.a0, args.a0 + size)` to
    `fragPtsTo args.a0 (.own 1) (List.replicate size 0#8)` (clearing any prior `lazyFree` state),
    preserves `fragAnonRange args.a0 size` and `physMemAvail`, and returns `0`. -/
theorem linuxStep_madvise_dontneed (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxStep_madvise_dontneed_gen env (Or.inl hadv) hpg hlen_pos hlim hreg

/-- `madvise` with `MADV_DONTNEED_LOCKED` (`24`) on an owned RW anonymous region: identical
    semantics to `MADV_DONTNEED` in the unlocked-page model. -/
theorem linuxStep_madvise_dontneed_locked (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED_LOCKED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxStep_madvise_dontneed_gen env (Or.inr hadv) hpg hlen_pos hlim hreg

/-- Shared `MADV_DONTNEED` / `MADV_DONTNEED_LOCKED` helper on a `PROT_NONE` anonymous range
    (`fragProtNone` or `fragProtNoneZero` paired with `fragAnonRange`). -/
private theorem linuxStep_madvise_dontneed_protNone_gen (isZeroIn isZeroOut : Bool)
    (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED ∨ args.a2 = MADV_DONTNEED_LOCKED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (fragProtNoneSel isZeroIn args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size)
      onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = fragProtNoneSel isZeroOut args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : size ≤ 2 ^ 64 := by dsimp only [size]; omega
  have hrel0 : LinuxMemRel env.cfg m os
      (fragProtNoneSel isZeroIn args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ {}) := by
    simpa only [LinuxMemFrag.op_empty] using hrel
  obtain ⟨hall_nf, hall_mp, hall_an, _⟩ :=
    linuxMemRel_zeroNonFrozen_protNone_sel isZeroIn isZeroOut hsize64 hrel0
  have hnostk : os.touchesUnfaultedStack m args.a0 size = false :=
    touchesUnfaultedStack_false_of_fragAnonRange hsize64 (by
      rwa [show LinuxMemFrag.fragAnonRange args.a0 size ⊙ fragProtNoneSel isZeroIn args.a0 size =
        fragProtNoneSel isZeroIn args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size by ac_rfl])
  obtain ⟨hunt, heinval_f, hlen_beq, hlim_f⟩ := madvise_guards_of_le_vaLimit env hpg hlen_pos hlim
  have hse : (args.a2.truncate 32).signExtend 64 = args.a2 := by
    rcases hadv with h | h <;> (rw [h]; decide)
  have hvalid :
      (BitVec.ult args.a2 5#64 ||
       (!BitVec.ult args.a2 8#64 && BitVec.ult args.a2 26#64) ||
       (!BitVec.ult args.a2 100#64 && BitVec.ult args.a2 104#64)) = true := by
    rcases hadv with h | h <;> (rw [h]; decide)
  have hdn_eq : (args.a2 == MADV_DONTNEED || args.a2 == MADV_DONTNEED_LOCKED) = true := by
    rcases hadv with h | h <;> (rw [h]; decide)
  have hne_wf : (args.a2 == MADV_WIPEONFORK) = false := by
    rcases hadv with h | h <;> (rw [h]; decide)
  have hres : AsmCore.execMadvise env.abi args m os =
      SyscallResult.retVal (m.zeroNonFrozen args.a0 size) os 0#64 := by
    unfold AsmCore.execMadvise
    dsimp only
    rw [hunt, hse]
    dsimp only [size] at hall_nf hall_mp hall_an hnostk ⊢
    simp only [hvalid, hdn_eq, heinval_f, hlen_beq, hlim_f, hall_nf, hall_mp, hall_an, hnostk,
      hne_wf, Bool.not_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  refine ⟨LinuxMem.zeroNonFrozen_keepsFrozen m args.a0 size, rfl, rfl, rfl,
    LinuxMem.zeroNonFrozen_userVaMapped hva args.a0 size, hsig,
    fragProtNoneSel isZeroOut args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  have hfr' : LinuxMemRel env.cfg m os
      (fragProtNoneSel isZeroIn args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame) := by
    rwa [show fragProtNoneSel isZeroIn args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame =
      (fragProtNoneSel isZeroIn args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame by ac_rfl]
  have hupd := (linuxMemRel_zeroNonFrozen_protNone_sel isZeroIn isZeroOut hsize64 hfr').2.2.2
  rwa [show (fragProtNoneSel isZeroOut args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame =
      fragProtNoneSel isZeroOut args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame by ac_rfl]

/-- `madvise` with `MADV_DONTNEED_LOCKED` (`24`) on an owned `PROT_NONE` anonymous region
    `fragProtNone args.a0 size ⊙ fragAnonRange args.a0 size`: returns `0` and preserves
    `fragProtNone args.a0 size ⊙ fragAnonRange args.a0 size`. -/
theorem linuxStep_madvise_dontneed_locked_protNone (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED_LOCKED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size)
      onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxStep_madvise_dontneed_protNone_gen false false env (Or.inr hadv) hpg hlen_pos hlim

/-- `madvise` with `MADV_DONTNEED_LOCKED` (`24`) on an owned zero-filled `PROT_NONE` anonymous
    region `fragProtNoneZero args.a0 size ⊙ fragAnonRange args.a0 size`: returns `0` and preserves
    `fragProtNoneZero args.a0 size ⊙ fragAnonRange args.a0 size`. -/
theorem linuxStep_madvise_dontneed_locked_protNoneZero (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED_LOCKED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (LinuxMemFrag.fragProtNoneZero args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size)
      onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragProtNoneZero args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxStep_madvise_dontneed_protNone_gen true true env (Or.inr hadv) hpg hlen_pos hlim

/-- `madvise` with `MADV_FREE` (`8`) on an owned RW anonymous region
    `RawMunmapRegionCore f args.a0 size size ⊙ fragAnonRange args.a0 size`: marks
    `[args.a0, args.a0 + size)` as `fragLazyFree args.a0 size`, preserves
    `fragAnonRange args.a0 size` and `physMemAvail`, and returns `0`. -/
theorem linuxStep_madvise_free (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_FREE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragLazyFree args.a0 size ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrel0 : LinuxMemRel env.cfg m os (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ {}) := by
    simpa only [LinuxMemFrag.op_empty] using hrel
  obtain ⟨hall_nf, hall_mp, hall_an, _⟩ := linuxMemRel_madvFreeNonFrozen_rw hreg hrel0
  have hnostk : os.touchesUnfaultedStack m args.a0 size = false :=
    touchesUnfaultedStack_false_of_fragAnonRange (rawMunmapRegionCore_bounds hreg).1 (by
      rwa [show LinuxMemFrag.fragAnonRange args.a0 size ⊙ f =
        f ⊙ LinuxMemFrag.fragAnonRange args.a0 size by ac_rfl])
  obtain ⟨hunt, heinval_f, hlen_beq, hlim_f⟩ := madvise_guards_of_le_vaLimit env hpg hlen_pos hlim
  have hse : (MADV_FREE.truncate 32).signExtend 64 = MADV_FREE := by decide
  have hvalid :
      (BitVec.ult MADV_FREE 5#64 ||
       (!BitVec.ult MADV_FREE 8#64 && BitVec.ult MADV_FREE 26#64) ||
       (!BitVec.ult MADV_FREE 100#64 && BitVec.ult MADV_FREE 104#64)) = true := by decide
  have hne_dn : (MADV_FREE == MADV_DONTNEED || MADV_FREE == MADV_DONTNEED_LOCKED) = false := by decide
  have hfr_eq : (MADV_FREE == MADV_FREE) = true := by decide
  have hne_wf : (MADV_FREE == MADV_WIPEONFORK) = false := by decide
  have hres : AsmCore.execMadvise env.abi args m os =
      SyscallResult.retVal (m.madvFreeNonFrozen args.a0 size) os 0#64 := by
    unfold AsmCore.execMadvise
    dsimp only
    rw [hadv, hunt, hse]
    dsimp only [size] at hall_nf hall_mp hall_an hnostk ⊢
    simp only [hvalid, heinval_f, hlen_beq, hlim_f, hall_nf, hall_mp, hall_an, hnostk,
      hne_dn, hfr_eq, hne_wf, bne_self_eq_false,
      Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  refine ⟨LinuxMem.madvFreeNonFrozen_keepsFrozen m args.a0 size, rfl, rfl, rfl,
    LinuxMem.madvFreeNonFrozen_userVaMapped hva args.a0 size, hsig,
    LinuxMemFrag.fragLazyFree args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  have hfr' : LinuxMemRel env.cfg m os (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame) := by
    rwa [show f ⊙ LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame =
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame by ac_rfl]
  have hupd := (linuxMemRel_madvFreeNonFrozen_rw hreg hfr').2.2.2
  rwa [show (LinuxMemFrag.fragLazyFree args.a0 size ⊙
        LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame =
      LinuxMemFrag.fragLazyFree args.a0 size ⊙
        LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame by ac_rfl]

/-! ## 4. Relational `AsmCore.execMadviseRel` Lifting & Parallel Step Theorems -/

/-- Lift any deterministic `AsmCore.execMadvise` step to `AsmCore.execMadviseRel` whenever the
    sign-extended 32-bit `advice` is not one of the five relational advice values
    (`MADV_MERGEABLE`, `MADV_UNMERGEABLE`, `MADV_POPULATE_READ`, `MADV_POPULATE_WRITE`,
    `MADV_COLLAPSE`). -/
theorem linuxSyscallStep_execMadviseRel_of_det {env : LinuxSyscallEnv} {args : SyscallArgs}
    {fPre : LinuxMemFrag} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} {post : BitVec 64 → LinuxMemFrag → Prop}
    (hdet :
      let advice := (args.a2.truncate 32).signExtend 64
      (advice == MADV_MERGEABLE || advice == MADV_UNMERGEABLE ||
       advice == MADV_POPULATE_READ || advice == MADV_POPULATE_WRITE ||
       advice == MADV_COLLAPSE) = false)
    (hstep : LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMadvise) args fPre onExit onOom post) :
    LinuxSyscallStep env AsmCore.execMadviseRel args fPre onExit onOom post := by
  intro m os hva hsig hrel
  have heq : ∀ P, AsmCore.execMadviseRel env.abi args m os P ↔
      SyscallHandlerRel.ofFn AsmCore.execMadvise env.abi args m os P := fun P => by
    unfold AsmCore.execMadviseRel SyscallHandlerRel.ofFn
    dsimp only at hdet ⊢
    simp only [hdet, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨⟨r0, htot⟩, hsafe⟩ := hstep m os hva hsig hrel
  exact ⟨⟨r0, fun P hP => (heq P).mpr (htot P hP)⟩, fun P hP => hsafe P ((heq P).mp hP)⟩

theorem linuxStep_madviseRel_invalid_advice (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hinv : isMadviseBehaviorValid ((args.a2.truncate 32).signExtend 64) = false) :
    LinuxSyscallStep env AsmCore.execMadviseRel args {} onExit onOom
      (fun ret fPost => ret = -EINVAL ∧ fPost = {}) :=
  linuxSyscallStep_execMadviseRel_of_det (not_rel_advice_of_invalid hinv)
    (linuxStep_madvise_invalid_advice env hinv)

theorem linuxStep_madviseRel_zero (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED ∨ args.a2 = MADV_FREE ∨ args.a2 = MADV_WIPEONFORK ∨
      isMadviseNoopHint args.a2 = true)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64)
    (hlim : args.a0.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStep env AsmCore.execMadviseRel args {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) :=
  linuxSyscallStep_execMadviseRel_of_det (by
    rcases hadv with h | h | h | h
    · rw [h]; decide
    · rw [h]; decide
    · rw [h]; decide
    · dsimp only
      rw [signExtend_truncate32_of_isMadviseNoopHint h]
      exact (execMadvise_noop_of_isMadviseNoopHint h).2.2.2.2)
    (linuxStep_madvise_zero env hadv hpg hlen0 hlim)

theorem linuxStep_madviseRel_noop (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : isMadviseNoopHint args.a2 = true)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMadviseRel args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxSyscallStep_execMadviseRel_of_det (by
    dsimp only
    rw [signExtend_truncate32_of_isMadviseNoopHint hadv]
    exact (execMadvise_noop_of_isMadviseNoopHint hadv).2.2.2.2)
    (linuxStep_madvise_noop env hadv hpg hlen_pos hlim hreg)

theorem linuxStep_madviseRel_wipeonfork (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_WIPEONFORK)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMadviseRel args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxSyscallStep_execMadviseRel_of_det (by rw [hadv]; decide)
    (linuxStep_madvise_wipeonfork env hadv hpg hlen_pos hlim hreg)

theorem linuxStep_madviseRel_dontneed (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMadviseRel args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxSyscallStep_execMadviseRel_of_det (by rw [hadv]; decide)
    (linuxStep_madvise_dontneed env hadv hpg hlen_pos hlim hreg)

theorem linuxStep_madviseRel_dontneed_locked (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED_LOCKED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMadviseRel args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxSyscallStep_execMadviseRel_of_det (by rw [hadv]; decide)
    (linuxStep_madvise_dontneed_locked env hadv hpg hlen_pos hlim hreg)

theorem linuxStep_madviseRel_dontneed_locked_zero (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED_LOCKED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64)
    (hlim : args.a0.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStep env AsmCore.execMadviseRel args {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) :=
  linuxSyscallStep_execMadviseRel_of_det (by rw [hadv]; decide)
    (linuxStep_madvise_dontneed_locked_zero env hadv hpg hlen0 hlim)

theorem linuxStep_madviseRel_dontneed_locked_protNone (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED_LOCKED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMadviseRel args
      (LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size)
      onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxSyscallStep_execMadviseRel_of_det (by rw [hadv]; decide)
    (linuxStep_madvise_dontneed_locked_protNone env hadv hpg hlen_pos hlim)

theorem linuxStep_madviseRel_dontneed_locked_protNoneZero (env : LinuxSyscallEnv) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_DONTNEED_LOCKED)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMadviseRel args
      (LinuxMemFrag.fragProtNoneZero args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size)
      onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragProtNoneZero args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxSyscallStep_execMadviseRel_of_det (by rw [hadv]; decide)
    (linuxStep_madvise_dontneed_locked_protNoneZero env hadv hpg hlen_pos hlim)

theorem linuxStep_madviseRel_free (env : LinuxSyscallEnv) {args : SyscallArgs}
    {f : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hadv : args.a2 = MADV_FREE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) (pageAlignUp args.a1.toNat)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env AsmCore.execMadviseRel args
      (f ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragLazyFree args.a0 size ⊙
          LinuxMemFrag.fragAnonRange args.a0 size) :=
  linuxSyscallStep_execMadviseRel_of_det (by rw [hadv]; decide)
    (linuxStep_madvise_free env hadv hpg hlen_pos hlim hreg)

end AtomSep
