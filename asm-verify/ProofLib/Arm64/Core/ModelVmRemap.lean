/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ModelVmProtect
import ProofLib.Core.ModelVmRemapCore
import ProofLib.Arm64.Core.Model

/-!
# Raw Virtual-Memory Syscall Soundness: `MAP_FIXED` `mmap` & `mremap` (`ProofLib.Core.ModelVmRemap`)

- **Layer / Role**: Internal engine VM syscall model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core`).
- **Purpose**: AArch64 `RawStepAt4Oom` soundness wrappers for `MAP_FIXED` `SYS_mmap` (`222`) and
  `SYS_mremap` (`216`), delegating all memory and VA-slot transitions to the architecture-neutral
  `ProofLib.Core.ModelVmSyscallsCore` and `ProofLib.Core.ModelVmRemapCore` `*_oom` rules via
  `rawStepAt4Oom_of_linuxSyscallStepOom_eq`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64

local infixr:65 " ⊙ " => Iris.ORA.op
private local instance : Std.Associative (α := MachineFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := MachineFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

/-! ## 1. `MAP_FIXED` `SYS_mmap` (`222`) -/

/-- In-place `mapZero` after `unmapNonFrozen` on an already-mapped `[addr, addr + size)` range:
    consumes **zero** `vaSlots` because every slot `j` unmapped in `s.mem` was already disjoint
    from `[addr, addr + size)`. -/
theorem machineRelProp_setMem_mapZero_inplace {s : State} {addr : BitVec 64} {size : Nat}
    {bf : MachineFrag}
    (hnowrap : addr.toNat + size ≤ 2 ^ 64)
    (hall_mp : s.mem.allPerm (·.mapped) addr size = true)
    (hcanMap1 : (s.mem.unmapNonFrozen addr size).canMap addr size = true)
    (hvas0 : VaSlotsRel s.mem bf.vaSlots)
    (hrel1 : MachineRelProp (s.setMem (s.mem.unmapNonFrozen addr size)) bf) :
    MachineRelProp { s with mem := (s.mem.unmapNonFrozen addr size).mapZero addr size,
                            os := s.os.clearStackRange addr size }
      (fragPtsToUninit addr size ⊙ fragAnonRange addr size ⊙ bf) := by
  rw [machineRelProp_iff_linux] at hrel1 ⊢
  refine ⟨hrel1.1, hrel1.2.1, hrel1.2.2.1, ?_, ?_⟩
  · rcases hrel1.2.2.2.1 with ⟨hic_code, hic_rx⟩
    refine ⟨fun a ag hc => ?_, fun a rr hrr => ?_⟩
    · have hc' : bf.codeMem a = some ag := by
        change ((none : Option CodeCellUR) • (none : Option CodeCellUR)) • bf.codeMem a = some ag at hc
        rw [show ((none : Option CodeCellUR) • (none : Option CodeCellUR)) = none from rfl] at hc
        have hlu : (none : Option CodeCellUR) • bf.codeMem a = bf.codeMem a := Iris.UORA.unit_left_id
        rwa [hlu] at hc
      exact hic_code a ag hc'
    · have hrr' : bf.rxStage a = some rr := by
        change ((none : Option RxStageUR) • (none : Option RxStageUR)) • bf.rxStage a = some rr at hrr
        rw [show ((none : Option RxStageUR) • (none : Option RxStageUR)) = none from rfl] at hrr
        have hlu : (none : Option RxStageUR) • bf.rxStage a = bf.rxStage a := Iris.UORA.unit_left_id
        rwa [hlu] at hrr
      obtain ⟨b, hag, hperm, hlf, hrd, hrank⟩ := hic_rx a rr hrr'
      dsimp only [arm64LinuxCpuView, CpuState.setMem] at hperm hlf hrd hrank
      have hcell : ((s.mem.unmapNonFrozen addr size).mapZero addr size).cells a =
          (s.mem.unmapNonFrozen addr size).cells a :=
        LinuxMem.mapZero_cells_mapped _ addr size (by
          change ((s.mem.unmapNonFrozen addr size).perm a).mapped = true
          rw [hperm]; rfl)
      refine ⟨b, hag, ?_, ?_, ?_, hrank⟩
      · dsimp only [arm64LinuxCpuView]; unfold Mem.perm; rw [hcell]; exact hperm
      · dsimp only [arm64LinuxCpuView]; unfold Mem.isLazyFree; rw [hcell]; exact hlf
      · dsimp only [arm64LinuxCpuView]; unfold Mem.read8; rw [hcell]; exact hrd
  · have hlin := linuxMemRel_mapZero_inplace false hnowrap hall_mp hcanMap1 hvas0 hrel1.2.2.2.2
    rw [toLinux_op, toLinux_op, ← ofLinux_fragPtsToUninit, ← ofLinux_fragAnonRange,
      toLinux_ofLinux, toLinux_ofLinux]
    simpa only [CpuState.setMem, Bool.false_eq_true, ↓reduceIte] using hlin

/-- `MAP_FIXED` anonymous `SYS_mmap` (`222`) with `PROT_NONE` overwriting an owned
    `RawMunmapRegion f rb.x0 size refund`: refunds `fragPhysMem refund`, consumes `0` `vaSlots`,
    produces `fragProtNone rb.x0 size ∗ fragAnonRange rb.x0 size`, and returns `rb.x0`. -/
theorem step_sys_mmap_fixed_protNone_raw {pc : BitVec 64} {rb : MachineRegs}
    {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f)
      iprop(ownFrag (fragRegs { rb with x0 := rb.x0 }) ∗
            ownFrag (fragProtNone rb.x0 size) ∗
            ownFrag (fragAnonRange rb.x0 size) ∗
            ownFrag (fragPhysMem refund)) := by
  intro size
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_fixed_protNone_oom arm64SyscallEnv hprot hflags hoff0 hpg hmin hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragProtNone, ofLinux_fragAnonRange, ofLinux_fragPhysMem,
        ownFrag_op]
      exact .rfl)
    (hcodePost := fun _ fPost ⟨_, hf⟩ a ag hc => by
      subst hf
      simp only [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragProtNone, LinuxMemFrag.fragAnonRange,
        LinuxMemFrag.fragPhysMem] at hc
      cases hc)

/-- `MAP_FIXED` anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` overwriting an owned
    `RawMunmapRegion f rb.x0 size refund` and net commitment `fragPhysMem (size - refund)`:
    consumes `0` `vaSlots`, produces `fragPtsToUninit rb.x0 size ∗ fragAnonRange rb.x0 size`,
    and returns `rb.x0` (or terminates with `.OutOfMemory` when `allowOom = true` and physical
    memory is exhausted). -/
theorem step_sys_mmap_fixed_rw_raw {pc : BitVec 64} {rb : MachineRegs}
    {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗ ownFrag (fragPhysMem (size - refund)))
      iprop(ownFrag (fragRegs { rb with x0 := rb.x0 }) ∗
            ownFrag (fragPtsToUninit rb.x0 size) ∗
            ownFrag (fragAnonRange rb.x0 size)) := by
  intro size
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPhysMem, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mmap_dispatch
    (fun _ => linuxStep_mmap_fixed_rw_oom arm64SyscallEnv hprot hflags hoff0 hpg hmin hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ownFrag_op]
      exact .rfl)
    (hcodePost := fun _ fPost ⟨_, hf⟩ a ag hc => by
      subst hf
      simp only [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragAnonRange] at hc
      cases hc)

/-! ## 2. `SYS_mremap` (`216`) -/

private theorem syscall_standard_mremap_dispatch :
    ∀ s s' : State, s.readReg64 .x8 = SYS_MREMAP →
      Syscall.standard s s' →
      AsmCore.execMremapRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
        (fun r => s' = Arm64.applySyscallResult s r) :=
  fun _ _ hx8 hs' => (syscall_standard_of_find hx8 rfl).mp hs'

/-- `SYS_mremap` (`216`) with `MREMAP_MAYMOVE` (`1`) growing an anonymous writable allocation
    `[rb.x0, rb.x0 + oldAligned)` (with initialized prefix `bs` and uninitialized tail) to
    `newAligned ≤ g.maxVmaBytes`: disjunctively either succeeds at `newBase` (moving `bs`,
    zero-extending to `newAligned`, and returning `newBase`) OR returns `errRet ∈ {-ENOMEM, EFAULT_RET}`
    (non-deterministic refusal, leaving all input resources untouched).
    Because `vaSlotsAt g 2` guarantees `∃ newBase, ValidMmapAddr ...` and
    `fragPhysMem (newAligned - oldAligned)` covers the growth, `.OutOfMemory` is unreachable. -/
theorem step_sys_mremap_maymove_raw_at (g : VaGranularity) {pc : BitVec 64} {rb : MachineRegs}
    {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : pageAlignUp rb.x1.toNat ≤ pageAlignUp rb.x2.toNat)
    (hnew : pageAlignUp rb.x2.toNat ≤ g.maxVmaBytes)
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
            ownFrag (fragPhysMem (newAligned - oldAligned)) ∗
            ownFrag (fragVaSlotsAt g 2))
      iprop((∃ newBase : BitVec 64,
              ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
              ownFrag (fragRegs { rb with x0 := newBase }) ∗
              ownFrag (fragPtsTo newBase (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length)) ∗
              ownFrag (fragAnonRange newBase newAligned) ∗
              ownFrag (fragMappedPageRange (newBase.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE))) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
              ownFrag (fragPhysMem (newAligned - oldAligned)) ∗
              ownFrag (fragVaSlotsAt g 2))) := by
  intro oldAligned newAligned
  have htake : bs.take newAligned = bs := List.take_of_length_le (by omega)
  have hmin_eq : min bs.length newAligned = bs.length := Nat.min_eq_left (by omega)
  have href0 : oldAligned - newAligned = 0 := Nat.sub_eq_zero_of_le hgrow
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
        ofLinux_fragMappedPageRange, ofLinux_fragVaSlotsAt, ofLinux_fragPhysMem, ← ownFrag_op]
      exact .of_eq (congrArg ownFrag (by ac_rfl)))
    hnr syscall_standard_mremap_dispatch
    (fun _ => linuxStep_mremap_maymove_at_oom arm64SyscallEnv g hflags hpg hold_pos hnew_pos hnew hold_lim hbs_le)
    (fun ret fPost h => by
      rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | ⟨herr, hf⟩
      · subst hf
        dsimp only [arm64ArgsOfRegs]
        dsimp only [oldAligned, newAligned] at htake hmin_eq href0
        rw [htake, hmin_eq, href0, LinuxMemFrag.fragPhysMem_zero, LinuxMemFrag.op_empty]
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
          ofLinux_fragMappedPageRange, ownFrag_op]
        exact (Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg_r, hlim_r⟩ .rfl)).trans
          Iris.BI.or_intro_l
      · subst hf
        refine (Iris.BI.exists_intro_trans ret (pure_sep_intro_l herr ?_)).trans Iris.BI.or_intro_r
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
          ofLinux_fragMappedPageRange, ofLinux_fragVaSlotsAt, ofLinux_fragPhysMem, ← ownFrag_op]
        exact .of_eq (congrArg ownFrag (by ac_rfl)))
    (hcodePost := fun _ fPost h a ag hc => by
      rcases h with ⟨_, _, _, hf⟩ | ⟨_, hf⟩ <;> (subst hf; simp only [LinuxMemFrag.op_codeMem,
        LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragAnonRange,
        LinuxMemFrag.fragMappedPageRange, LinuxMemFrag.fragVaSlotsAt, LinuxMemFrag.fragPhysMem] at hc; cases hc))

theorem step_sys_mremap_maymove_raw {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : pageAlignUp rb.x1.toNat ≤ pageAlignUp rb.x2.toNat)
    (hnew36 : pageAlignUp rb.x2.toNat ≤ 2 ^ 36)
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
            ownFrag (fragPhysMem (newAligned - oldAligned)) ∗
            ownFrag (fragVaSlots 2))
      iprop((∃ newBase : BitVec 64,
              ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
              ownFrag (fragRegs { rb with x0 := newBase }) ∗
              ownFrag (fragPtsTo newBase (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length)) ∗
              ownFrag (fragAnonRange newBase newAligned) ∗
              ownFrag (fragMappedPageRange (newBase.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE))) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
              ownFrag (fragPhysMem (newAligned - oldAligned)) ∗
              ownFrag (fragVaSlots 2))) :=
  step_sys_mremap_maymove_raw_at .gib64 halign hnr hflags hpg hold_pos hnew_pos hgrow hnew36
    hold_lim hbs_le

/-- `vmaToken`-accounting `SYS_mremap` (`216`, `MREMAP_MAYMOVE`): moves
    `fragVmaTokenAt g rb.x0 oldAligned` onto `fragVmaTokenAt g newBase newAligned` on success while
    **returning** `fragVaSlotsAt g 2` (`0` net `vaSlots` consumed), and preserves all input
    resources on refusal (`-ENOMEM` or `EFAULT_RET`). -/
theorem step_sys_mremap_maymove_vma_raw_at (g : VaGranularity) {pc : BitVec 64} {rb : MachineRegs}
    {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : pageAlignUp rb.x1.toNat ≤ pageAlignUp rb.x2.toNat)
    (hnew : pageAlignUp rb.x2.toNat ≤ g.maxVmaBytes)
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
            ownFrag (fragVmaTokenAt g rb.x0 oldAligned) ∗
            ownFrag (fragPhysMem (newAligned - oldAligned)) ∗
            ownFrag (fragVaSlotsAt g 2))
      iprop((∃ newBase : BitVec 64,
              ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
              ownFrag (fragRegs { rb with x0 := newBase }) ∗
              ownFrag (fragPtsTo newBase (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length)) ∗
              ownFrag (fragAnonRange newBase newAligned) ∗
              ownFrag (fragMappedPageRange (newBase.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt g newBase newAligned) ∗
              ownFrag (fragVaSlotsAt g 2)) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt g rb.x0 oldAligned) ∗
              ownFrag (fragPhysMem (newAligned - oldAligned)) ∗
              ownFrag (fragVaSlotsAt g 2))) := by
  intro oldAligned newAligned
  have htake : bs.take newAligned = bs := List.take_of_length_le (by omega)
  have hmin_eq : min bs.length newAligned = bs.length := Nat.min_eq_left (by omega)
  have href0 : oldAligned - newAligned = 0 := Nat.sub_eq_zero_of_le hgrow
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
        ofLinux_fragMappedPageRange, ofLinux_fragVmaTokenAt, ofLinux_fragVaSlotsAt,
        ofLinux_fragPhysMem, ← ownFrag_op]
      exact .of_eq (congrArg ownFrag (by ac_rfl)))
    hnr syscall_standard_mremap_dispatch
    (fun _ => linuxStep_mremap_maymove_vma_at_oom arm64SyscallEnv g hflags hpg hold_pos hnew_pos hnew hold_lim
      hbs_le)
    (fun ret fPost h => by
      rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | ⟨herr, hf⟩
      · subst hf
        dsimp only [arm64ArgsOfRegs]
        dsimp only [oldAligned, newAligned] at htake hmin_eq href0
        rw [htake, hmin_eq, href0, LinuxMemFrag.fragPhysMem_zero, LinuxMemFrag.op_empty]
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
          ofLinux_fragMappedPageRange, ofLinux_fragVmaTokenAt, ofLinux_fragVaSlotsAt, ownFrag_op]
        exact (Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg_r, hlim_r⟩ .rfl)).trans
          Iris.BI.or_intro_l
      · subst hf
        refine (Iris.BI.exists_intro_trans ret (pure_sep_intro_l herr ?_)).trans Iris.BI.or_intro_r
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
          ofLinux_fragMappedPageRange, ofLinux_fragVmaTokenAt, ofLinux_fragVaSlotsAt,
          ofLinux_fragPhysMem, ← ownFrag_op]
        exact .of_eq (congrArg ownFrag (by ac_rfl)))
    (hcodePost := fun _ fPost h a ag hc => by
      rcases h with ⟨_, _, _, hf⟩ | ⟨_, hf⟩ <;> (
        subst hf
        simp only [LinuxMemFrag.op_codeMem,
          LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragAnonRange,
          LinuxMemFrag.fragMappedPageRange, LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragVaSlotsAt,
          LinuxMemFrag.fragPhysMem] at hc
        cases hc))

/-- `vmaToken`-accounting `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) up to `g.maxLargeVmaBytes`:
    consumes `delta := vmaTokenSlotCost g newAligned - vmaTokenSlotCost g oldAligned` slots out of
    `k + delta` (requiring `0 < k + delta` and `g.largeMmapReserve newAligned ≤ k + delta`),
    leaving `fragVaSlotsAt g k` on success and preserving all input resources on refusal. -/
theorem step_sys_mremap_maymove_vma_large_raw_at (g : VaGranularity) {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : pageAlignUp rb.x1.toNat ≤ pageAlignUp rb.x2.toNat)
    (hnew : pageAlignUp rb.x2.toNat ≤ g.maxLargeVmaBytes)
    (hk_pos : 0 < k + (vmaTokenSlotCost g (pageAlignUp rb.x2.toNat) -
      vmaTokenSlotCost g (pageAlignUp rb.x1.toNat)))
    (hk_res : g.largeMmapReserve (pageAlignUp rb.x2.toNat) ≤
      k + (vmaTokenSlotCost g (pageAlignUp rb.x2.toNat) -
        vmaTokenSlotCost g (pageAlignUp rb.x1.toNat)))
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    let delta := vmaTokenSlotCost g newAligned - vmaTokenSlotCost g oldAligned
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
            ownFrag (fragVmaTokenAt g rb.x0 oldAligned) ∗
            ownFrag (fragPhysMem (newAligned - oldAligned)) ∗
            ownFrag (fragVaSlotsAt g (k + delta)))
      iprop((∃ newBase : BitVec 64,
              ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
              ownFrag (fragRegs { rb with x0 := newBase }) ∗
              ownFrag (fragPtsTo newBase (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length)) ∗
              ownFrag (fragAnonRange newBase newAligned) ∗
              ownFrag (fragMappedPageRange (newBase.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt g newBase newAligned) ∗
              ownFrag (fragVaSlotsAt g k)) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt g rb.x0 oldAligned) ∗
              ownFrag (fragPhysMem (newAligned - oldAligned)) ∗
              ownFrag (fragVaSlotsAt g (k + delta)))) := by
  intro oldAligned newAligned delta
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
        ofLinux_fragMappedPageRange, ofLinux_fragVmaTokenAt, ofLinux_fragPhysMem,
        ofLinux_fragVaSlotsAt, ownFrag_op]
      exact .rfl)
    hnr syscall_standard_mremap_dispatch
    (fun _ => linuxStep_mremap_maymove_vma_large_at_oom arm64SyscallEnv g (fun _ => ⟨by decide, by decide⟩)
      hflags hpg hold_pos hnew_pos hgrow hnew hk_pos hk_res hold_lim hbs_le)
    (fun ret fPost h => by
      rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | ⟨herr, hf⟩
      · subst hf
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
          ofLinux_fragMappedPageRange, ofLinux_fragVmaTokenAt, ofLinux_fragVaSlotsAt, ownFrag_op]
        exact (Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg_r, hlim_r⟩ .rfl)).trans
          Iris.BI.or_intro_l
      · subst hf
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
          ofLinux_fragMappedPageRange, ofLinux_fragVmaTokenAt, ofLinux_fragPhysMem,
          ofLinux_fragVaSlotsAt, ownFrag_op]
        exact (Iris.BI.exists_intro_trans ret (pure_sep_intro_l herr .rfl)).trans
          Iris.BI.or_intro_r)
    (hcodePost := fun _ fPost h a ag hc => by
      rcases h with ⟨_, _, _, hf⟩ | ⟨_, hf⟩ <;> (
        subst hf
        simp only [LinuxMemFrag.op_codeMem,
          LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragAnonRange,
          LinuxMemFrag.fragMappedPageRange, LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragVaSlotsAt,
          LinuxMemFrag.fragPhysMem] at hc
        cases hc))

theorem step_sys_mremap_maymove_vma_raw {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : pageAlignUp rb.x1.toNat ≤ pageAlignUp rb.x2.toNat)
    (hnew36 : pageAlignUp rb.x2.toNat ≤ 2 ^ 36)
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
            ownFrag (fragVmaToken rb.x0 oldAligned) ∗
            ownFrag (fragPhysMem (newAligned - oldAligned)) ∗
            ownFrag (fragVaSlots 2))
      iprop((∃ newBase : BitVec 64,
              ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
              ownFrag (fragRegs { rb with x0 := newBase }) ∗
              ownFrag (fragPtsTo newBase (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length)) ∗
              ownFrag (fragAnonRange newBase newAligned) ∗
              ownFrag (fragMappedPageRange (newBase.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaToken newBase newAligned) ∗
              ownFrag (fragVaSlots 2)) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaToken rb.x0 oldAligned) ∗
              ownFrag (fragPhysMem (newAligned - oldAligned)) ∗
              ownFrag (fragVaSlots 2))) :=
  step_sys_mremap_maymove_vma_raw_at .gib64 halign hnr hflags hpg hold_pos hnew_pos hgrow hnew36
    hold_lim hbs_le

/-- Unlimited-size OOM-mode `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) growing an anonymous writable
    allocation `[rb.x0, rb.x0 + oldAligned)` to any `newAligned ≥ oldAligned` (no upper bound on
    `rb.x2.toNat`, zero physical memory required, zero VA slots consumed): either moves the
    mapping to `newBase` (with `newBase + newAligned ≤ USER_VA_LIMIT`), refuses cleanly with
    `errRet ∈ {-ENOMEM, EFAULT_RET, -EINVAL}` (preserving all input resources), or transitions to
    `.OutOfMemory`. -/
theorem step_sys_mremap_maymove_oom_raw {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : pageAlignUp rb.x1.toNat ≤ pageAlignUp rb.x2.toNat)
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag fragOomAllowed ∗
            ownFrag (fragVaSlotsAt .gib64 1) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)))
      iprop((∃ newBase : BitVec 64,
              ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
              ownFrag (fragRegs { rb with x0 := newBase }) ∗
              ownFrag fragOomAllowed ∗
              ownFrag (fragVaSlotsAt .gib64 1) ∗
              ownFrag (fragPtsTo newBase (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length)) ∗
              ownFrag (fragAnonRange newBase newAligned) ∗
              ownFrag (fragMappedPageRange (newBase.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE))) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET ∨ errRet = -EINVAL⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag fragOomAllowed ∗
              ownFrag (fragVaSlotsAt .gib64 1) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)))) := by
  intro oldAligned newAligned
  have htake : bs.take newAligned = bs := List.take_of_length_le (by omega)
  have hmin_eq : min bs.length newAligned = bs.length := Nat.min_eq_left (by omega)
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by
      simp only [ofLinux_op, ofLinux_fragOomAllowed, ofLinux_fragVaSlotsAt, ofLinux_fragPtsTo,
        ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ofLinux_fragMappedPageRange, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mremap_dispatch
    (fun _ => linuxStep_mremap_maymove_oom arm64SyscallEnv hflags hpg hold_pos hnew_pos hold_lim hbs_le)
    (fun ret fPost h => by
      rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | ⟨herr, hf⟩
      · subst hf
        dsimp only [arm64ArgsOfRegs]
        dsimp only [oldAligned, newAligned] at htake hmin_eq
        rw [htake, hmin_eq]
        simp only [ofLinux_op, ofLinux_fragOomAllowed, ofLinux_fragVaSlotsAt, ofLinux_fragPtsTo,
          ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ofLinux_fragMappedPageRange, ownFrag_op]
        exact (Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg_r, hlim_r⟩ .rfl)).trans
          Iris.BI.or_intro_l
      · subst hf
        refine (Iris.BI.exists_intro_trans ret (pure_sep_intro_l herr ?_)).trans Iris.BI.or_intro_r
        simp only [ofLinux_op, ofLinux_fragOomAllowed, ofLinux_fragVaSlotsAt, ofLinux_fragPtsTo,
          ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ofLinux_fragMappedPageRange, ownFrag_op]; exact .rfl)
    (hcodePost := fun _ fPost h a ag hc => by
      rcases h with ⟨_, _, _, hf⟩ | ⟨_, hf⟩ <;> (subst hf; simp only [LinuxMemFrag.op_codeMem,
        LinuxMemFrag.fragOomAllowed, LinuxMemFrag.fragVaSlotsAt, LinuxMemFrag.fragPtsTo,
        LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragAnonRange, LinuxMemFrag.fragMappedPageRange] at hc; cases hc))

/-- Unlimited-size OOM-mode `vmaToken`-accounting `SYS_mremap` (`216`, `MREMAP_MAYMOVE`). -/
theorem step_sys_mremap_maymove_vma_oom_raw {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : pageAlignUp rb.x1.toNat ≤ pageAlignUp rb.x2.toNat)
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag fragOomAllowed ∗
            ownFrag (fragVaSlotsAt .gib64 1) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
            ownFrag (fragVmaTokenAt .gib64 rb.x0 oldAligned))
      iprop((∃ newBase : BitVec 64,
              ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
              ownFrag (fragRegs { rb with x0 := newBase }) ∗
              ownFrag fragOomAllowed ∗
              ownFrag (fragVaSlotsAt .gib64 1) ∗
              ownFrag (fragPtsTo newBase (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length)) ∗
              ownFrag (fragAnonRange newBase newAligned) ∗
              ownFrag (fragMappedPageRange (newBase.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt .gib64 newBase newAligned)) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET ∨ errRet = -EINVAL⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag fragOomAllowed ∗
              ownFrag (fragVaSlotsAt .gib64 1) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt .gib64 rb.x0 oldAligned))) := by
  intro oldAligned newAligned
  have htake : bs.take newAligned = bs := List.take_of_length_le (by omega)
  have hmin_eq : min bs.length newAligned = bs.length := Nat.min_eq_left (by omega)
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by
      simp only [ofLinux_op, ofLinux_fragOomAllowed, ofLinux_fragVaSlotsAt, ofLinux_fragPtsTo,
        ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ofLinux_fragMappedPageRange,
        ofLinux_fragVmaTokenAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mremap_dispatch
    (fun _ => linuxStep_mremap_maymove_vma_oom arm64SyscallEnv hflags hpg hold_pos hnew_pos hold_lim hbs_le)
    (fun ret fPost h => by
      rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | ⟨herr, hf⟩
      · subst hf
        dsimp only [arm64ArgsOfRegs]
        dsimp only [oldAligned, newAligned] at htake hmin_eq
        rw [htake, hmin_eq]
        simp only [ofLinux_op, ofLinux_fragOomAllowed, ofLinux_fragVaSlotsAt, ofLinux_fragPtsTo,
          ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ofLinux_fragMappedPageRange,
          ofLinux_fragVmaTokenAt, ownFrag_op]
        exact (Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg_r, hlim_r⟩ .rfl)).trans
          Iris.BI.or_intro_l
      · subst hf
        refine (Iris.BI.exists_intro_trans ret (pure_sep_intro_l herr ?_)).trans Iris.BI.or_intro_r
        simp only [ofLinux_op, ofLinux_fragOomAllowed, ofLinux_fragVaSlotsAt, ofLinux_fragPtsTo,
          ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ofLinux_fragMappedPageRange,
          ofLinux_fragVmaTokenAt, ownFrag_op]; exact .rfl)
    (hcodePost := fun _ fPost h a ag hc => by
      rcases h with ⟨_, _, _, hf⟩ | ⟨_, hf⟩ <;> (
        subst hf
        simp only [LinuxMemFrag.op_codeMem,
          LinuxMemFrag.fragOomAllowed, LinuxMemFrag.fragVaSlotsAt, LinuxMemFrag.fragPtsTo,
          LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragAnonRange, LinuxMemFrag.fragMappedPageRange,
          LinuxMemFrag.fragVmaTokenAt] at hc
        cases hc))

/-- General-size (growing or shrinking) unlimited-size OOM-mode `vmaToken`-accounting `SYS_mremap`
    (`216`, `MREMAP_MAYMOVE`): preserves `bs.take newAligned` (`keepLen := min bs.length newAligned`)
    and `ptsToUninit (newBase + keepLen) (newAligned - keepLen)` on success, or leaves all input
    resources intact on refusal (`-ENOMEM`, `EFAULT_RET`, `-EINVAL`). -/
theorem step_sys_mremap_maymove_any_vma_oom_raw {pc : BitVec 64} {rb : MachineRegs}
    {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    let keepLen := min bs.length newAligned
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag fragOomAllowed ∗
            ownFrag (fragVaSlotsAt .gib64 1) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
            ownFrag (fragVmaTokenAt .gib64 rb.x0 oldAligned))
      iprop((∃ newBase : BitVec 64,
              ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
              ownFrag (fragRegs { rb with x0 := newBase }) ∗
              ownFrag fragOomAllowed ∗
              ownFrag (fragVaSlotsAt .gib64 1) ∗
              ownFrag (fragPtsTo newBase (.own 1) (bs.take newAligned)) ∗
              ownFrag (fragPtsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen)) ∗
              ownFrag (fragAnonRange newBase newAligned) ∗
              ownFrag (fragMappedPageRange (newBase.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt .gib64 newBase newAligned)) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET ∨ errRet = -EINVAL⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag fragOomAllowed ∗
              ownFrag (fragVaSlotsAt .gib64 1) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt .gib64 rb.x0 oldAligned))) := by
  intro oldAligned newAligned keepLen
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by
      simp only [ofLinux_op, ofLinux_fragOomAllowed, ofLinux_fragVaSlotsAt, ofLinux_fragPtsTo,
        ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ofLinux_fragMappedPageRange,
        ofLinux_fragVmaTokenAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_mremap_dispatch
    (fun _ => linuxStep_mremap_maymove_vma_oom arm64SyscallEnv hflags hpg hold_pos hnew_pos hold_lim hbs_le)
    (fun ret fPost h => by
      rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | ⟨herr, hf⟩
      · subst hf
        dsimp only [arm64ArgsOfRegs]
        simp only [ofLinux_op, ofLinux_fragOomAllowed, ofLinux_fragVaSlotsAt, ofLinux_fragPtsTo,
          ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ofLinux_fragMappedPageRange,
          ofLinux_fragVmaTokenAt, ownFrag_op]
        exact (Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg_r, hlim_r⟩ .rfl)).trans
          Iris.BI.or_intro_l
      · subst hf
        refine (Iris.BI.exists_intro_trans ret (pure_sep_intro_l herr ?_)).trans Iris.BI.or_intro_r
        simp only [ofLinux_op, ofLinux_fragOomAllowed, ofLinux_fragVaSlotsAt, ofLinux_fragPtsTo,
          ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ofLinux_fragMappedPageRange,
          ofLinux_fragVmaTokenAt, ownFrag_op]; exact .rfl)
    (hcodePost := fun _ fPost h a ag hc => by
      rcases h with ⟨_, _, _, hf⟩ | ⟨_, hf⟩ <;> (
        subst hf
        simp only [LinuxMemFrag.op_codeMem,
          LinuxMemFrag.fragOomAllowed, LinuxMemFrag.fragVaSlotsAt, LinuxMemFrag.fragPtsTo,
          LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragAnonRange, LinuxMemFrag.fragMappedPageRange,
          LinuxMemFrag.fragVmaTokenAt] at hc
        cases hc))

/-- Shrinking specialization of `step_sys_mremap_maymove_any_vma_oom_raw`
    (`pageAlignUp rb.x2.toNat ≤ pageAlignUp rb.x1.toNat`). -/
theorem step_sys_mremap_maymove_shrink_vma_oom_raw {pc : BitVec 64} {rb : MachineRegs}
    {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (_hshrink : pageAlignUp rb.x2.toNat ≤ pageAlignUp rb.x1.toNat)
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    let keepLen := min bs.length newAligned
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag fragOomAllowed ∗
            ownFrag (fragVaSlotsAt .gib64 1) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
            ownFrag (fragVmaTokenAt .gib64 rb.x0 oldAligned))
      iprop((∃ newBase : BitVec 64,
              ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
              ownFrag (fragRegs { rb with x0 := newBase }) ∗
              ownFrag fragOomAllowed ∗
              ownFrag (fragVaSlotsAt .gib64 1) ∗
              ownFrag (fragPtsTo newBase (.own 1) (bs.take newAligned)) ∗
              ownFrag (fragPtsToUninit (newBase + BitVec.ofNat 64 keepLen) (newAligned - keepLen)) ∗
              ownFrag (fragAnonRange newBase newAligned) ∗
              ownFrag (fragMappedPageRange (newBase.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt .gib64 newBase newAligned)) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET ∨ errRet = -EINVAL⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag fragOomAllowed ∗
              ownFrag (fragVaSlotsAt .gib64 1) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt .gib64 rb.x0 oldAligned))) :=
  step_sys_mremap_maymove_any_vma_oom_raw halign hnr hflags hpg hold_pos hnew_pos hold_lim hbs_le

/-- `vmaToken`-accounting `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) shrinking an anonymous allocation
    (`newAligned ≤ oldAligned`, `bs.length ≤ oldAligned`): moves `fragVmaTokenAt g rb.x0 oldAligned`
    onto `fragVmaTokenAt g newBase newAligned`, truncates `bs` to `bs.take newAligned`, refunds
    `fragPhysMem (oldAligned - newAligned)`, and returns `fragVaSlotsAt g 2` on success while
    preserving all input resources (including full `bs`) on refusal. -/
theorem step_sys_mremap_maymove_shrink_vma_raw_at (g : VaGranularity) {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hshrink : pageAlignUp rb.x2.toNat ≤ pageAlignUp rb.x1.toNat)
    (hnew : pageAlignUp rb.x2.toNat ≤ g.maxVmaBytes)
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
            ownFrag (fragVmaTokenAt g rb.x0 oldAligned) ∗
            ownFrag (fragVaSlotsAt g 2))
      iprop((∃ newBase : BitVec 64,
              ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
              ownFrag (fragRegs { rb with x0 := newBase }) ∗
              ownFrag (fragPtsTo newBase (.own 1) (bs.take newAligned)) ∗
              ownFrag (fragPtsToUninit (newBase + BitVec.ofNat 64 (bs.take newAligned).length)
                (newAligned - (bs.take newAligned).length)) ∗
              ownFrag (fragAnonRange newBase newAligned) ∗
              ownFrag (fragMappedPageRange (newBase.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt g newBase newAligned) ∗
              ownFrag (fragPhysMem (oldAligned - newAligned)) ∗
              ownFrag (fragVaSlotsAt g 2)) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaTokenAt g rb.x0 oldAligned) ∗
              ownFrag (fragVaSlotsAt g 2))) := by
  intro oldAligned newAligned
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
        ofLinux_fragMappedPageRange, ofLinux_fragVmaTokenAt, ofLinux_fragVaSlotsAt, ownFrag_op]
      exact .rfl)
    hnr syscall_standard_mremap_dispatch
    (fun _ => linuxStep_mremap_maymove_shrink_vma_at_oom arm64SyscallEnv g hflags hpg hold_pos hnew_pos hshrink
      hnew hold_lim hbs_le)
    (fun ret fPost h => by
      rcases h with ⟨hmin, hpg_r, hlim_r, hf⟩ | ⟨herr, hf⟩
      · subst hf
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
          ofLinux_fragMappedPageRange, ofLinux_fragVmaTokenAt, ofLinux_fragPhysMem,
          ofLinux_fragVaSlotsAt, ownFrag_op]
        exact (Iris.BI.exists_intro_trans ret (pure_sep_intro_l ⟨hmin, hpg_r, hlim_r⟩ .rfl)).trans
          Iris.BI.or_intro_l
      · subst hf
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
          ofLinux_fragMappedPageRange, ofLinux_fragVmaTokenAt, ofLinux_fragVaSlotsAt, ownFrag_op]
        exact (Iris.BI.exists_intro_trans ret (pure_sep_intro_l herr .rfl)).trans
          Iris.BI.or_intro_r)
    (hcodePost := fun _ fPost h a ag hc => by
      rcases h with ⟨_, _, _, hf⟩ | ⟨_, hf⟩ <;> (
        subst hf
        simp only [LinuxMemFrag.op_codeMem,
          LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragAnonRange,
          LinuxMemFrag.fragMappedPageRange, LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragVaSlotsAt,
          LinuxMemFrag.fragPhysMem] at hc
        cases hc))

theorem step_sys_mremap_maymove_shrink_vma_raw {pc : BitVec 64} {rb : MachineRegs}
    {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hshrink : pageAlignUp rb.x2.toNat ≤ pageAlignUp rb.x1.toNat)
    (hnew36 : pageAlignUp rb.x2.toNat ≤ 2 ^ 36)
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
            ownFrag (fragVmaToken rb.x0 oldAligned) ∗
            ownFrag (fragVaSlots 2))
      iprop((∃ newBase : BitVec 64,
              ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
               newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
              ownFrag (fragRegs { rb with x0 := newBase }) ∗
              ownFrag (fragPtsTo newBase (.own 1) (bs.take newAligned)) ∗
              ownFrag (fragPtsToUninit (newBase + BitVec.ofNat 64 (bs.take newAligned).length)
                (newAligned - (bs.take newAligned).length)) ∗
              ownFrag (fragAnonRange newBase newAligned) ∗
              ownFrag (fragMappedPageRange (newBase.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaToken newBase newAligned) ∗
              ownFrag (fragPhysMem (oldAligned - newAligned)) ∗
              ownFrag (fragVaSlots 2)) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)) ∗
              ownFrag (fragVmaToken rb.x0 oldAligned) ∗
              ownFrag (fragVaSlots 2))) :=
  step_sys_mremap_maymove_shrink_vma_raw_at .gib64 halign hnr hflags hpg hold_pos hnew_pos hshrink
    hnew36 hold_lim hbs_le

/-- `SYS_mremap` (`216`, `flags = 0`) shrinking `[rb.x0, rb.x0 + oldAligned)` in-place
    (`newAligned ≤ oldAligned`, `bs.length ≤ oldAligned`): truncates `bs` to `bs.take newAligned`
    at `rb.x0` and refunds `fragPhysMem (oldAligned - newAligned)` with `0` `fragVaSlots` /
    `fragVmaToken` needed on success, or returns `-ENOMEM` / `EFAULT_RET` leaving all input
    resources intact. -/
theorem step_sys_mremap_shrink_zero_raw {pc : BitVec 64} {rb : MachineRegs}
    {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hshrink : pageAlignUp rb.x2.toNat ≤ pageAlignUp rb.x1.toNat)
    (hold_lim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ pageAlignUp rb.x1.toNat) :
    let oldAligned := pageAlignUp rb.x1.toNat
    let newAligned := pageAlignUp rb.x2.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
            ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
            ownFrag (fragAnonRange rb.x0 oldAligned) ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)))
      iprop((ownFrag (fragRegs { rb with x0 := rb.x0 }) ∗
             ownFrag (fragPtsTo rb.x0 (.own 1) (bs.take newAligned)) ∗
             ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 (bs.take newAligned).length)
               (newAligned - (bs.take newAligned).length)) ∗
             ownFrag (fragAnonRange rb.x0 newAligned) ∗
             ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (newAligned / PAGE_SIZE)) ∗
             ownFrag (fragPhysMem (oldAligned - newAligned))) ∨
            (∃ errRet : BitVec 64,
              ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
              ownFrag (fragRegs { rb with x0 := errRet }) ∗
              ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗
              ownFrag (fragPtsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length)) ∗
              ownFrag (fragAnonRange rb.x0 oldAligned) ∗
              ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (oldAligned / PAGE_SIZE)))) := by
  intro oldAligned newAligned
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by
      simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
        ofLinux_fragMappedPageRange, ownFrag_op]
      exact .rfl)
    hnr syscall_standard_mremap_dispatch
    (fun _ => linuxStep_mremap_shrink_zero_oom arm64SyscallEnv hflags hpg hold_pos hnew_pos hshrink hold_lim
      hbs_le)
    (fun ret fPost h => by
      rcases h with ⟨hret, hf⟩ | ⟨herr, hf⟩
      · subst hret; subst hf
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
          ofLinux_fragMappedPageRange, ofLinux_fragPhysMem, ownFrag_op]
        exact Iris.BI.or_intro_l
      · subst hf
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange,
          ofLinux_fragMappedPageRange, ownFrag_op]
        exact (Iris.BI.exists_intro_trans ret (pure_sep_intro_l herr .rfl)).trans
          Iris.BI.or_intro_r)
    (hcodePost := fun _ fPost h a ag hc => by
      rcases h with ⟨_, hf⟩ | ⟨_, hf⟩
      · subst hf; simp only [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo,
          LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragAnonRange,
          LinuxMemFrag.fragMappedPageRange, LinuxMemFrag.fragPhysMem] at hc
        cases hc
      · subst hf; simp only [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo,
          LinuxMemFrag.fragPtsToUninit, LinuxMemFrag.fragAnonRange,
          LinuxMemFrag.fragMappedPageRange] at hc
        cases hc)

end AtomSep
