/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ModelVmSyscalls
public import ProofLib.Arm64.Core.ModelSyscallsPpoll
import ProofLib.Core.ModelVmProtectCore

/-!
# Raw Virtual-Memory Syscall Soundness: `mprotect` & `munmap` (`ProofLib.Core.ModelVmProtect`)

- **Layer / Role**: Internal engine VM syscall model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core`).
- **Purpose**: AArch64 `RawStepAt4Oom` soundness wrappers for `SYS_mprotect` (`226`) and
  `SYS_munmap` (`215` via composable `RawMunmapRegion`), delegating all memory and VA-slot
  transitions to the architecture-neutral `ProofLib.Core.ModelVmProtectCore` `*_oom` rules via
  `rawStepAt4Oom_of_linuxSyscallStepOom_eq`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64

local infixr:65 " ⊙ " => Iris.ORA.op

/-! ## 1. `SYS_mprotect` (`226`) -/

private theorem syscall_standard_mprotect_raw {s s' : State}
    (hx8 : s.readReg64 .x8 = SYS_MPROTECT) (hs' : Syscall.standard s s') :
    s' = Arm64.execMprotect s :=
  syscall_standard_of_det_fn hx8 rfl hs'

/-- Shared AArch64 `SYS_mprotect` bridge for cases where `Arm64.execMprotect` does not dirty
    `s.icache` (non-`PROT_READ|PROT_EXEC` calls, `len = 0`, or idempotent `RX → RX`). -/
private theorem rawStepAt4Oom_of_mprotect_no_dirty
    {pc : BitVec 64} {rb : MachineRegs} {fPre : LinuxMemFrag}
    {postCore : BitVec 64 → LinuxMemFrag → Prop}
    {P Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag (fragRegs rb • ofLinux fPre))
    (hnr : rb.x8 = SYS_MPROTECT)
    (hnoDirty : ∀ (allowOom : Bool) (s : State), MachineRegs.ofState s = rb →
      LinuxMemRelOom arm64VaSlotConfig allowOom s.mem s.os fPre →
      Arm64.execMprotect s =
        Arm64.applySyscallResult s
          (AsmCore.execMprotect Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os))
    (hstep : ∀ allowOom : Bool,
      LinuxSyscallStepOom arm64SyscallEnv allowOom
        (AsmCore.SyscallHandlerRel.ofFn AsmCore.execMprotect) (arm64ArgsOfRegs rb) fPre
        (fun _ => False) (fun _ _ => False) postCore)
    (hpost : ∀ ret fPost, postCore ret fPost →
      ownFrag (fragRegs { rb with x0 := ret } • ofLinux fPost) ⊢ Q)
    (hcodePost : ∀ ret fPost, postCore ret fPost →
      ∀ a ag, fPost.codeMem a = some ag → fPre.codeMem a = some ag) :
    RawStepAt4Oom 0xd4000001#32 pc P Q := by
  refine rawStepAt4Oom_of_rel_svc_va_sig halign hP
    fun allowOom s hva hsig hrun hpc hrel_b sRaw hsRaw => ?_
  have hrb : MachineRegs.ofState s = rb :=
    ((machineRelPropOomCore_iff_linux arm64LinuxCpuView allowOom s
      (fragRegs rb • ofLinux fPre)).mp hrel_b).1
  have hlin : LinuxMemRelOom arm64VaSlotConfig allowOom s.mem s.os fPre := by
    have h2 := ((machineRelPropOomCore_iff_linux arm64LinuxCpuView allowOom s
      (fragRegs rb • ofLinux fPre)).mp hrel_b).2.2.2.2
    simp only [toLinuxCore_op, toLinuxCore_ofLinuxCore] at h2
    have hfr : toLinuxCore (fragRegs rb) = {} := rfl
    rwa [hfr, LinuxMemFrag.empty_op] at h2
  have hsRaw_eq0 : sRaw = Arm64.applySyscallResult s
      (AsmCore.execMprotect Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os) := by
    rw [syscall_standard_mprotect_raw (readReg64_x8 hrb ▸ hnr) hsRaw]
    exact hnoDirty allowOom s hrb hlin
  have hh : AsmCore.SyscallHandlerRel.ofFn AsmCore.execMprotect Arm64.arm64Abi
      (arm64ArgsOfRegs rb) s.mem s.os (fun r => sRaw = Arm64.applySyscallResult s r) := by
    rw [← arm64Args_eq_of_regs hrb]
    exact hsRaw_eq0
  obtain ⟨_, hsafety⟩ := hstep allowOom s.mem s.os hva ((sigStateInv_iff_core s).mp hsig) hlin
  obtain ⟨r, hsRaw_eq, hf, hout⟩ := hsafety _ hh
  rcases hout with ⟨_, _, hFalse⟩ | ⟨hoom_r, hallow | hFalse⟩ |
      ⟨hrun_r, hwr_r, hadv_r, _hva', _hsig', fPost, hupd, hpost_r⟩
  · exact False.elim hFalse
  · refine Or.inl ⟨hallow.1, ?_, ?_⟩
    · dsimp only [wrapSvcState]
      rw [hsRaw_eq]
      dsimp only [Arm64.applySyscallResult]
      rw [hoom_r]
    · dsimp only [wrapSvcState]
      rw [hsRaw_eq]
      dsimp only [Arm64.applySyscallResult]
      exact Mem.ext (funext fun a => by dsimp only; split <;> simp [hallow.2])
  · exact False.elim hFalse
  · refine Or.inr ?_
    have hwrap : wrapSvcState s sRaw = { sRaw with exclMon := none } :=
      wrapSvcState_eq_of_keepsFrozen (by rw [hsRaw_eq]; exact hf) (by rw [hsRaw_eq])
        (by rw [hsRaw_eq]; intro _ _ h; exact h) (by rw [hsRaw_eq])
    rw [hwrap]
    have hrun' : sRaw.status = .Running := by
      rw [hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hrun_r]; exact hrun
    have hpc' : sRaw.pc = pc + 4#64 := by
      rw [hsRaw_eq]; dsimp only [Arm64.applySyscallResult]; rw [hadv_r, hpc]; rfl
    have hregs' : MachineRegs.ofState sRaw = { rb with x0 := r.ret } := by
      have h1 : MachineRegs.ofState sRaw = MachineRegs.ofState (s.writeReg64 Reg.x0 r.ret) := by
        rw [hsRaw_eq]
        dsimp only [Arm64.applySyscallResult]
        rw [hwr_r]
        rfl
      rw [h1, MachineRegs.ofState_writeReg64, hrb]
      rfl
    refine ⟨hrun', hpc', fragRegs { rb with x0 := r.ret } • ofLinux fPost,
      machineRelPropOom_upd_linux hregs' (by rw [hsRaw_eq]) (by rw [hsRaw_eq])
        (by rw [hsRaw_eq]; exact hupd)
        (by rw [hsRaw_eq]; intro _; exact Nat.le_refl _)
        (fun a ag hc => Or.inl (hcodePost r.ret fPost hpost_r a ag hc)),
      trivial,
      hpost r.ret fPost hpost_r⟩

private theorem execMprotect_no_dirty_of_prot_ne_rx {s : State} {rb : MachineRegs}
    (hrb : MachineRegs.ofState s = rb) (hne : rb.x2 ≠ MMAP_PROT_RX) :
    Arm64.execMprotect s =
      Arm64.applySyscallResult s
        (AsmCore.execMprotect Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os) := by
  have hx2 : s.readReg64 .x2 = rb.x2 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
  have hfalse : (s.readReg64 .x2 == MMAP_PROT_RX) = false := by
    rw [hx2]; exact Bool.eq_false_iff.mpr fun h => hne (beq_iff_eq.mp h)
  unfold Arm64.execMprotect Arm64.execMprotectDirtySpan
  dsimp only [Arm64.arm64Args]
  simp only [hfalse, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- `SYS_mprotect` (`226`) with `len = 0`: returns `0` without modifying memory when `addr` is
    page-aligned within `[0, USER_VA_LIMIT]` and `prot ∈ {PROT_NONE, PROT_READ | PROT_WRITE}`. -/
theorem step_sys_mprotect_zero_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_NONE ∨ rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen0 : rb.x1 = 0#64)
    (hlim : rb.x0.toNat ≤ USER_VA_LIMIT) :
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 })) := by
  have hne : rb.x2 ≠ MMAP_PROT_RX := by rcases hprot with h | h <;> rw [h] <;> decide
  refine rawStepAt4Oom_of_mprotect_no_dirty (fPre := {}) halign
    (by simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]; exact Iris.BI.sep_emp.mpr)
    hnr (fun _ _ hrb _ => execMprotect_no_dirty_of_prot_ne_rx hrb hne)
    (fun _ => linuxStep_mprotect_zero_oom hprot hpg hlen0 hlim)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]
      exact Iris.BI.sep_emp.mp)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by subst hf; exact hc)

/-- `SYS_mprotect` (`226`) setting `PROT_NONE` on `fragPtsToUninit rb.x0 size`: charges `0`
    physical memory, refunds `0` physical memory, and produces `fragProtNone rb.x0 size`. -/
theorem step_sys_mprotect_uninit_to_protNone_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x0 size) ∗ ownFrag (fragAnonRange rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragProtNone rb.x0 size) ∗ ownFrag (fragAnonRange rb.x0 size)) := by
  intro size
  have hne : rb.x2 ≠ MMAP_PROT_RX := by rw [hprot]; decide
  refine rawStepAt4Oom_of_mprotect_no_dirty halign
    (by simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ownFrag_op]; exact .rfl)
    hnr (fun _ _ hrb _ => execMprotect_no_dirty_of_prot_ne_rx hrb hne)
    (fun _ => linuxStep_mprotect_uninit_to_protNone_oom hprot hpg hlen_pos hlim)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragProtNone, ofLinux_fragAnonRange, ownFrag_op]
      exact .rfl)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by subst hf; cases hc)

/-- `SYS_mprotect` (`226`) setting `PROT_READ | PROT_WRITE` on `fragProtNone rb.x0 size`: charges
    `fragPhysMem size` (`countRw = 0`) and produces `fragPtsToUninit rb.x0 size` (or terminates
    with `.OutOfMemory` when `allowOom = true` and physical memory is exhausted). -/
theorem step_sys_mprotect_protNone_to_uninit_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragProtNone rb.x0 size) ∗ ownFrag (fragPhysMem size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPtsToUninit rb.x0 size)) := by
  intro size
  have hne : rb.x2 ≠ MMAP_PROT_RX := by rw [hprot]; decide
  refine rawStepAt4Oom_of_mprotect_no_dirty halign
    (by simp only [ofLinux_op, ofLinux_fragProtNone, ofLinux_fragPhysMem, ownFrag_op]; exact .rfl)
    hnr (fun _ _ hrb _ => execMprotect_no_dirty_of_prot_ne_rx hrb hne)
    (fun _ => linuxStep_mprotect_protNone_to_uninit_oom hprot hpg hlen_pos hlim)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_fragPtsToUninit, ownFrag_op]
      exact .rfl)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by subst hf; cases hc)

/-- `SYS_mprotect` (`226`) setting `PROT_READ | PROT_WRITE` on already-writable
    `fragPtsToUninit rb.x0 size`: charges `0` physical memory (`countRw = size`) and preserves
    `fragPtsToUninit rb.x0 size`. -/
theorem step_sys_mprotect_uninit_to_uninit_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x0 size) ∗ ownFrag (fragAnonRange rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPtsToUninit rb.x0 size) ∗ ownFrag (fragAnonRange rb.x0 size)) := by
  intro size
  have hne : rb.x2 ≠ MMAP_PROT_RX := by rw [hprot]; decide
  refine rawStepAt4Oom_of_mprotect_no_dirty halign
    (by simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ownFrag_op]; exact .rfl)
    hnr (fun _ _ hrb _ => execMprotect_no_dirty_of_prot_ne_rx hrb hne)
    (fun _ => linuxStep_mprotect_uninit_to_uninit_oom hprot hpg hlen_pos hlim)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragAnonRange, ownFrag_op]
      exact .rfl)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by subst hf; cases hc)

/-- `SYS_mprotect` (`226`) with `PROT_READ | PROT_EXEC` (`0x5`) on `fragCodeAt rb.x0 bs`
    (`bs.length = pageAlignUp rb.x1.toNat`): returns `0` without modifying memory, I-cache state,
    or charging `physMem` (handles both `rb.x1 = 0` and `0 < rb.x1.toNat`). -/
theorem step_sys_mprotect_rx_raw {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RX)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_len : bs.length = pageAlignUp rb.x1.toNat) :
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragCodeAt rb.x0 bs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragCodeAt rb.x0 bs)) := by
  refine rawStepAt4Oom_of_mprotect_no_dirty halign
    (by simp only [ofLinux_fragCodeAt, ownFrag_op]; exact .rfl)
    hnr (fun allowOom s hrb hlin => ?_)
    (fun _ => linuxStep_mprotect_rx_oom hprot hpg hlim hbs_len)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_fragCodeAt, ownFrag_op]
      exact .rfl)
    (fun _ _ ⟨_, hf⟩ _ _ hc => by subst hf; exact hc)
  have hx0 : s.readReg64 .x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
  have hx1 : s.readReg64 .x1 = rb.x1 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
  have huntag : untaggedAddr rb.x0 = rb.x0 := untaggedAddr_of_le_userVaLimit (by omega)
  by_cases hlen0 : rb.x1.toNat = 0
  · unfold Arm64.execMprotect Arm64.execMprotectDirtySpan
    dsimp only [Arm64.arm64Args, Arm64.arm64Abi]
    rw [hx0, hx1, huntag]
    simp [hlen0]
  · have hpos : 0 < pageAlignUp rb.x1.toNat := by
      unfold pageAlignUp PAGE_SIZE; omega
    have hle64 : bs.length ≤ 2 ^ 64 := by
      have : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega
    have h0lt : (rb.x0 - rb.x0).toNat < bs.length := by
      rw [BitVec.sub_self]; simp; omega
    have hc0 : (LinuxMemFrag.fragCodeAt rb.x0 bs).codeMem rb.x0 =
        some (Iris.toAgree ⟨bs[(rb.x0 - rb.x0).toNat]'h0lt⟩) := by
      simp only [LinuxMemFrag.fragCodeAt, hle64, h0lt, ↓reduceIte, ↓reduceDIte]
    obtain ⟨_, _, hperm0, _, _⟩ := hlin.2.1 rb.x0 _ hc0
    have hall_false : ∀ n, 0 < n → s.mem.allPerm (· == some Perm.rw) rb.x0 n = false := by
      intro n hn
      apply Bool.eq_false_iff.mpr
      intro hall
      have h0p := allPerm_at_offset_core hall hn
      change (s.mem.perm (rb.x0 + 0#64) == some Perm.rw) = true at h0p
      rw [BitVec.add_zero, hperm0] at h0p
      cases h0p
    have hall_sz : s.mem.allPerm (· == some Perm.rw) rb.x0 (pageAlignUp rb.x1.toNat) = false :=
      hall_false _ hpos
    have hpref_false : (AsmCore.mappedPagePrefix s.mem rb.x0 (pageAlignUp rb.x1.toNat) != 0 &&
        s.mem.allPerm (· == some Perm.rw) rb.x0 (AsmCore.mappedPagePrefix s.mem rb.x0 (pageAlignUp rb.x1.toNat))) = false := by
      by_cases hp0 : AsmCore.mappedPagePrefix s.mem rb.x0 (pageAlignUp rb.x1.toNat) = 0
      · simp [hp0]
      · simp [hall_false _ (Nat.pos_of_ne_zero hp0)]
    have hnone : ∀ sr, Arm64.execMprotectDirtySpan s sr = none := by
      intro sr
      unfold Arm64.execMprotectDirtySpan
      dsimp only [Arm64.arm64Args, Arm64.arm64Abi]
      rw [hx0, hx1, huntag]
      simp only [hall_sz, hpref_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      split
      · split <;> rfl
      · rfl
    unfold Arm64.execMprotect
    dsimp only
    rw [hnone]

/-- One-way W^X `SYS_mprotect` (`226`) with `PROT_READ | PROT_EXEC` (`0x5`) on AArch64:
    transitions exclusive writable `fragPtsTo rb.x0 (.own 1) bs`
    (`bs.length = pageAlignUp rb.x1.toNat`) into persistent read-execute `fragRxStage .dirty rb.x0 bs`,
    marking the newly frozen range `.dirty` in `s.icache` so explicit ARMv8-A cache maintenance
    (`DC CVAU → DSB ISH → IC IVAU → DSB ISH → ISB`) is required before instruction fetch. -/
theorem step_sys_mprotect_rw_to_rx_raw {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RX)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_len : bs.length = pageAlignUp rb.x1.toNat) :
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x0 (.own 1) bs) ∗ ownFrag (fragAnonRange rb.x0 bs.length))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragRxStage .dirty rb.x0 bs) ∗ ownFrag (fragAnonRange rb.x0 bs.length)) := by
  refine rawStepAt4Oom_of_rel_svc_va_sig
    (b := fragRegs rb • ofLinux (LinuxMemFrag.fragPtsTo rb.x0 (.own 1) bs • LinuxMemFrag.fragAnonRange rb.x0 bs.length)) halign
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragAnonRange, ownFrag_op]; exact .rfl)
    fun allowOom s hva hsig hrun hpc hrel_b sRaw hsRaw => ?_
  have hrb_lin := (machineRelPropOomCore_iff_linux arm64LinuxCpuView allowOom s
    (fragRegs rb • ofLinux (LinuxMemFrag.fragPtsTo rb.x0 (.own 1) bs • LinuxMemFrag.fragAnonRange rb.x0 bs.length))).mp hrel_b
  rcases hrb_lin with ⟨hrb_raw, _, _, _, h2⟩
  have hrb : MachineRegs.ofState s = rb := hrb_raw
  have hlin : LinuxMemRelOom arm64VaSlotConfig allowOom s.mem s.os
      (LinuxMemFrag.fragPtsTo rb.x0 (.own 1) bs • LinuxMemFrag.fragAnonRange rb.x0 bs.length) := by
    simp only [toLinuxCore_op, toLinuxCore_ofLinuxCore] at h2
    have hfr : toLinuxCore (fragRegs rb) = {} := rfl
    rwa [hfr, LinuxMemFrag.empty_op] at h2
  have hsRaw_mprot : sRaw = Arm64.execMprotect s :=
    syscall_standard_mprotect_raw (readReg64_x8 hrb ▸ hnr) hsRaw
  let r := AsmCore.execMprotect Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
  let sBase := Arm64.applySyscallResult s r
  have hstep := linuxStep_mprotect_rw_to_rx_oom (env := arm64SyscallEnv) (allowOom := allowOom)
    (args := arm64ArgsOfRegs rb) (bs := bs) (onExit := fun _ => False) (onOom := fun _ _ => False)
    hprot hpg hlim hbs_len
  obtain ⟨_, hsafety⟩ := hstep s.mem s.os hva ((sigStateInv_iff_core s).mp hsig) hlin
  have hr_mem : AsmCore.SyscallHandlerRel.ofFn AsmCore.execMprotect Arm64.arm64Abi
      (arm64ArgsOfRegs rb) s.mem s.os (fun r0 => r0 = r) := by
    rw [← arm64Args_eq_of_regs hrb]; rfl
  obtain ⟨r0, hr0_eq, hf, hout⟩ := hsafety _ hr_mem
  subst hr0_eq
  rcases hout with ⟨_, _, hFalse⟩ | ⟨hoom_r, hallow | hFalse⟩ |
      ⟨hrun_r, hwr_r, hadv_r, _hva', _hsig', fPost, hupd, hret0, hfPost⟩
  · exact False.elim hFalse
  · refine Or.inl ⟨hallow.1, ?_, ?_⟩
    · dsimp only [wrapSvcState]
      rw [hsRaw_mprot]; unfold Arm64.execMprotect; dsimp only
      have hb : sBase.status = .OutOfMemory := by
        dsimp only [sBase, Arm64.applySyscallResult]; rw [hoom_r]
      split <;> exact hb
    · dsimp only [wrapSvcState]
      rw [hsRaw_mprot]; unfold Arm64.execMprotect; dsimp only
      have hbm : (Arm64.applySyscallResult s r).mem = s.mem := hallow.2
      exact Mem.ext (funext fun a => by
        dsimp only; split
        · rfl
        · split <;> exact congrArg (fun m => m.cells a) hbm)
  · exact False.elim hFalse
  · subst hfPost
    refine Or.inr ?_
    have hle64 : bs.length ≤ 2 ^ 64 := by
      have : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
      omega
    have hperm_rw : ∀ a, (a - rb.x0).toNat < bs.length → s.mem.perm a = some Perm.rw := by
      intro a hidx
      have hd : (LinuxMemFrag.fragPtsTo rb.x0 (.own 1) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree ⟨bs[(a - rb.x0).toNat]'hidx⟩)) := by
        simp only [LinuxMemFrag.fragPtsTo, hle64, hidx, ↓reduceIte, ↓reduceDIte]
      have hlin_pts := linuxMemRelOom_mono_left hlin
      rcases hlin_pts with ⟨hlin_data, _⟩
      obtain ⟨_, _, _, _, _, hperm⟩ := hlin_data a _ hd
      exact hperm
    have hsRaw_mem : sRaw.mem = r.mem := by
      rw [hsRaw_mprot]; unfold Arm64.execMprotect; dsimp only; split <;> rfl
    have hsRaw_os : sRaw.os = r.os := by
      rw [hsRaw_mprot]; unfold Arm64.execMprotect; dsimp only; split <;> rfl
    have hsRaw_tpidr : sRaw.tpidrEl0 = s.tpidrEl0 := by
      rw [hsRaw_mprot]; unfold Arm64.execMprotect; dsimp only; split <;> rfl
    have hsRaw_excl : sRaw.exclFails = s.exclFails := by
      rw [hsRaw_mprot]; unfold Arm64.execMprotect; dsimp only; split <;> rfl
    have hsRaw_status : sRaw.status = .Running := by
      have hb : sBase.status = .Running := by
        dsimp only [sBase, Arm64.applySyscallResult]; rw [hrun_r]; exact hrun
      rw [hsRaw_mprot]; unfold Arm64.execMprotect; dsimp only; split <;> exact hb
    have hsRaw_pc : sRaw.pc = pc + 4#64 := by
      have hb : sBase.pc = pc + 4#64 := by
        dsimp only [sBase, Arm64.applySyscallResult]; rw [hadv_r, hpc]; rfl
      rw [hsRaw_mprot]; unfold Arm64.execMprotect; dsimp only; split <;> exact hb
    have hsRaw_regs : MachineRegs.ofState sRaw = { rb with x0 := 0#64 } := by
      have hb : MachineRegs.ofState sBase = { rb with x0 := 0#64 } := by
        have h1 : MachineRegs.ofState sBase = MachineRegs.ofState (s.writeReg64 Reg.x0 0#64) := by
          dsimp only [sBase, Arm64.applySyscallResult]; rw [hwr_r, hret0]; rfl
        rw [h1, MachineRegs.ofState_writeReg64, hrb]; rfl
      rw [hsRaw_mprot]; unfold Arm64.execMprotect; dsimp only; split <;> exact hb
    have hsRaw_icache_out : ∀ a, ¬ (a - rb.x0).toNat < bs.length → sRaw.icache a = s.icache a := by
      intro a hout
      have hx0 : s.readReg64 .x0 = rb.x0 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have hx1 : s.readReg64 .x1 = rb.x1 := by rw [← MachineRegs.readReg64_ofState, hrb]; rfl
      have huntag : untaggedAddr rb.x0 = rb.x0 := untaggedAddr_of_le_userVaLimit (by omega)
      have hret_ne_enomem : (r.ret == -AsmCore.ENOMEM) = false := by rw [hret0]; decide
      have hspan_cases :
          Arm64.execMprotectDirtySpan s r = none ∨
          Arm64.execMprotectDirtySpan s r = some (rb.x0, bs.length) := by
        unfold Arm64.execMprotectDirtySpan
        dsimp only [Arm64.arm64Args, Arm64.arm64Abi]
        rw [hx0, hx1, huntag, hret_ne_enomem, ← hbs_len]
        split
        · split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · exact Or.inl rfl
      rw [hsRaw_mprot]; unfold Arm64.execMprotect; dsimp only
      rcases hspan_cases with h | h
      · rw [h]
      · rw [h]; simp only [CpuState.dirtyIcacheRange, hout, ↓reduceIte]
    have hsRaw_cpu : sRaw.cpu = s.cpu := by
      rw [hsRaw_mprot]; unfold Arm64.execMprotect; dsimp only; split <;> rfl
    have hwrap : wrapSvcState s sRaw = { sRaw with exclMon := none } := by
      refine wrapSvcState_eq_of_keepsFrozen (by rw [hsRaw_mem]; exact hf) hsRaw_tpidr (fun a hfr hsy => ?_)
        hsRaw_cpu
      have hout : ¬ (a - rb.x0).toNat < bs.length := fun hin => by
        have hp := hperm_rw a hin
        rw [hp] at hfr; cases hfr
      rw [hsRaw_icache_out a hout, hsy]
    rw [hwrap]
    refine ⟨hsRaw_status, hsRaw_pc,
      fragRegs { rb with x0 := 0#64 } • (fragRxStage .dirty rb.x0 bs • fragAnonRange rb.x0 bs.length),
      fun bf hrel_bf => ?_, trivial, by rw [ownFrag_op, ownFrag_op]⟩
    change MachineRelPropOomCore arm64LinuxCpuView allowOom _ _ at hrel_bf ⊢
    rw [machineRelPropOomCore_iff_linux] at hrel_bf ⊢
    rcases hrel_bf with ⟨hregs_bf, htp_bf, hexcl_bf, hic_bf, hlin_bf⟩
    have hlin_in : LinuxMemRelOom arm64VaSlotConfig allowOom s.mem s.os
        ((LinuxMemFrag.fragPtsTo rb.x0 (.own 1) bs • LinuxMemFrag.fragAnonRange rb.x0 bs.length) • toLinuxCore bf) := by
      simp only [toLinuxCore_op, toLinuxCore_ofLinuxCore] at hlin_bf
      have hfr : toLinuxCore (fragRegs rb) = {} := rfl
      rwa [hfr, LinuxMemFrag.empty_op] at hlin_bf
    have hlin_code_out : LinuxMemRelOom arm64VaSlotConfig allowOom r.mem r.os
        ((LinuxMemFrag.fragCodeAt rb.x0 bs • LinuxMemFrag.fragAnonRange rb.x0 bs.length) • toLinuxCore bf) :=
      hupd (toLinuxCore bf) hlin_in
    have hlin_rx_out : LinuxMemRelOom arm64VaSlotConfig allowOom sRaw.mem sRaw.os
        (toLinuxCore ((fragRegs { rb with x0 := 0#64 } • (fragRxStage .dirty rb.x0 bs • fragAnonRange rb.x0 bs.length)) • bf)) := by
      rw [hsRaw_mem, hsRaw_os]
      simp only [toLinuxCore_op]
      have hf1 : toLinuxCore (fragRegs { rb with x0 := 0#64 }) = {} := rfl
      have hf2 : toLinuxCore (fragRxStage .dirty rb.x0 bs) = {} := rfl
      have hf3 : toLinuxCore (fragAnonRange rb.x0 bs.length) = LinuxMemFrag.fragAnonRange rb.x0 bs.length := rfl
      rw [hf1, hf2, hf3, LinuxMemFrag.empty_op, LinuxMemFrag.empty_op]
      have hcomm : (LinuxMemFrag.fragCodeAt rb.x0 bs • LinuxMemFrag.fragAnonRange rb.x0 bs.length) • toLinuxCore bf =
          (LinuxMemFrag.fragAnonRange rb.x0 bs.length • toLinuxCore bf) • LinuxMemFrag.fragCodeAt rb.x0 bs := by
        rw [← Iris.ORA.assoc, Iris.ORA.comm]
      rw [hcomm] at hlin_code_out
      exact linuxMemRelOom_mono_left hlin_code_out
    refine ⟨?_, ?_, ?_, ?_, hlin_rx_out⟩
    · change ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) at hregs_bf
      obtain ⟨hbf_none, _⟩ := exclOptRel_op_some_frame_none hregs_bf
      change ExclOptRel (fun r => MachineRegs.ofState sRaw = r)
        ((fragRegs { rb with x0 := 0#64 }).regs • bf.regs)
      rw [hbf_none]; exact hsRaw_regs
    · dsimp only [arm64LinuxCpuView] at htp_bf ⊢; rw [hsRaw_tpidr]; exact htp_bf
    · dsimp only [arm64LinuxCpuView] at hexcl_bf ⊢; rw [hsRaw_excl]; exact hexcl_bf
    · rcases hic_bf with ⟨hic_code, hic_rx⟩
      rcases hlin_in with ⟨_, hlin_in_code, _⟩
      rcases hlin_code_out with ⟨_, hlin_out_code, _⟩
      refine ⟨fun a ag hag => ?_, fun a rr hrr => ?_⟩
      · have hbf_c : bf.codeMem a = some ag := by
          change ((none : Option CodeCellUR) • ((none : Option CodeCellUR) • (none : Option CodeCellUR))) • bf.codeMem a = some ag at hag
          rw [show ((none : Option CodeCellUR) • ((none : Option CodeCellUR) • (none : Option CodeCellUR))) = none from rfl] at hag
          have hlu : (none : Option CodeCellUR) • bf.codeMem a = bf.codeMem a := Iris.UORA.unit_left_id
          rwa [hlu] at hag
        have hpre_c : ((fragRegs rb • ofLinux (LinuxMemFrag.fragPtsTo rb.x0 (.own 1) bs • LinuxMemFrag.fragAnonRange rb.x0 bs.length)) • bf).codeMem a =
            some ag := by
          change ((none : Option CodeCellUR) • (none : Option CodeCellUR)) • bf.codeMem a = some ag
          rw [show ((none : Option CodeCellUR) • (none : Option CodeCellUR)) = none from rfl, hbf_c]; rfl
        have hout : ¬ (a - rb.x0).toNat < bs.length := fun hin => by
          obtain ⟨_, _, hprx, _, _⟩ := hlin_in_code a ag (by
            change ((none : Option CodeCellUR) • (none : Option CodeCellUR)) • bf.codeMem a = some ag
            rw [show ((none : Option CodeCellUR) • (none : Option CodeCellUR)) = none from rfl, hbf_c]; rfl)
          rw [hperm_rw a hin] at hprx; cases hprx
        change 5 ≤ (sRaw.icache a).rank
        rw [hsRaw_icache_out a hout]
        exact hic_code a ag hpre_c
      · change ((none : Option RxStageUR) • ((fragRxStage .dirty rb.x0 bs).rxStage a • (none : Option RxStageUR))) • bf.rxStage a =
            some rr at hrr
        have hlu0 : (none : Option RxStageUR) • ((fragRxStage .dirty rb.x0 bs).rxStage a • (none : Option RxStageUR)) =
            (fragRxStage .dirty rb.x0 bs).rxStage a := by
          cases (fragRxStage .dirty rb.x0 bs).rxStage a <;> rfl
        rw [hlu0] at hrr
        by_cases hidx : (a - rb.x0).toNat < bs.length
        · have hbf_rx_none : bf.rxStage a = none := by
            cases hbf : bf.rxStage a with
            | none => rfl
            | some rbf =>
              have hpre_r : ((fragRegs rb • ofLinux (LinuxMemFrag.fragPtsTo rb.x0 (.own 1) bs • LinuxMemFrag.fragAnonRange rb.x0 bs.length)) • bf).rxStage a =
                  some rbf := by
                change ((none : Option RxStageUR) • (none : Option RxStageUR)) • bf.rxStage a = some rbf
                rw [show ((none : Option RxStageUR) • (none : Option RxStageUR)) = none from rfl, hbf]; rfl
              obtain ⟨_, _, hprx, _, _, _⟩ := hic_rx a rbf hpre_r
              dsimp only [arm64LinuxCpuView] at hprx
              rw [hperm_rw a hidx] at hprx; cases hprx
          have hfrag_a : (fragRxStage .dirty rb.x0 bs).rxStage a =
              some (Iris.toAgree ⟨bs[(a - rb.x0).toNat]'hidx⟩, ⟨0⟩) := by
            simp only [fragRxStage, fragRxStageCore, hle64, hidx, ↓reduceIte, ↓reduceDIte]; rfl
          rw [hfrag_a, hbf_rx_none] at hrr
          injection hrr with hreq; subst hreq
          have hca : (LinuxMemFrag.fragCodeAt rb.x0 bs).codeMem a =
              some (Iris.toAgree ⟨bs[(a - rb.x0).toNat]'hidx⟩) := by
            simp only [LinuxMemFrag.fragCodeAt, hle64, hidx, ↓reduceIte, ↓reduceDIte]
          have hbf_c_none : bf.codeMem a = none := by
            cases hbfc : bf.codeMem a with
            | none => rfl
            | some agbf =>
              obtain ⟨_, _, hprx, _, _⟩ := hlin_in_code a agbf (by
                change ((none : Option CodeCellUR) • (none : Option CodeCellUR)) • bf.codeMem a = some agbf
                rw [show ((none : Option CodeCellUR) • (none : Option CodeCellUR)) = none from rfl, hbfc]; rfl)
              rw [hperm_rw a hidx] at hprx; cases hprx
          obtain ⟨b', hag', hperm', hlf', hrd'⟩ := hlin_out_code a _ (by
            change ((LinuxMemFrag.fragCodeAt rb.x0 bs).codeMem a • (none : Option CodeCellUR)) • bf.codeMem a = _
            rw [hca, hbf_c_none]; rfl)
          have hb_eq : bs[(a - rb.x0).toNat]'hidx = b' :=
            congrArg DiscreteVal.val (Iris.toAgree.inj (n := 0) (Iris.OFE.Dist.of_eq hag'))
          subst hb_eq
          refine ⟨bs[(a - rb.x0).toNat]'hidx, rfl, ?_, ?_, ?_, Nat.zero_le _⟩
          · dsimp only [arm64LinuxCpuView]; rw [hsRaw_mem]; exact hperm'
          · dsimp only [arm64LinuxCpuView]; rw [hsRaw_mem]; exact hlf'
          · dsimp only [arm64LinuxCpuView]; rw [hsRaw_mem]; exact hrd'
        · have hfrag_a : (fragRxStage .dirty rb.x0 bs).rxStage a = none := by
            simp only [fragRxStage, fragRxStageCore, hle64, hidx, ↓reduceIte, ↓reduceDIte]
          rw [hfrag_a] at hrr
          have hbf_r : bf.rxStage a = some rr := by
            have hlu : (none : Option RxStageUR) • bf.rxStage a = bf.rxStage a := Iris.UORA.unit_left_id
            rwa [hlu] at hrr
          have hpre_r : ((fragRegs rb • ofLinux (LinuxMemFrag.fragPtsTo rb.x0 (.own 1) bs • LinuxMemFrag.fragAnonRange rb.x0 bs.length)) • bf).rxStage a =
              some rr := by
            change ((none : Option RxStageUR) • (none : Option RxStageUR)) • bf.rxStage a = some rr
            rw [show ((none : Option RxStageUR) • (none : Option RxStageUR)) = none from rfl, hbf_r]; rfl
          obtain ⟨b, hag, hperm, hlf, hrd, hrank⟩ := hic_rx a rr hpre_r
          dsimp only [arm64LinuxCpuView] at hperm hlf hrd hrank
          have hfrozen_a : (s.mem.perm a).frozen = true := by rw [hperm]; rfl
          have hcell_eq : r.mem.cells a = s.mem.cells a := hf a hfrozen_a
          refine ⟨b, hag, ?_, ?_, ?_, ?_⟩
          · dsimp only [arm64LinuxCpuView]; rw [hsRaw_mem]; unfold Mem.perm; rw [hcell_eq]; exact hperm
          · dsimp only [arm64LinuxCpuView]; rw [hsRaw_mem]; unfold Mem.isLazyFree; rw [hcell_eq]; exact hlf
          · dsimp only [arm64LinuxCpuView]; rw [hsRaw_mem]; unfold Mem.read8; rw [hcell_eq]; exact hrd
          · change rr.2.val ≤ (sRaw.icache a).rank
            rw [hsRaw_icache_out a hidx]
            exact hrank

/-! ## 2. Composable `RawMunmapRegion` & `SYS_munmap` (`215`) -/

/-- Composable region witness over `[addr, addr + size)` with writable physical-byte count `refund`
    (`countRw addr size = refund`), covering `ptsToUninit`, `ptsToLazyFree`, `protNoneRange`,
    `ptsTo .full`, and contiguous concatenations. -/
inductive RawMunmapRegion : MachineFrag → BitVec 64 → Nat → Nat → Prop where
  | zero (addr : BitVec 64) :
      RawMunmapRegion {} addr 0 0
  | uninit (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      RawMunmapRegion (fragPtsToUninit addr len) addr len len
  | lazyFree (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      RawMunmapRegion (fragLazyFree addr len) addr len len
  | protNone (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      RawMunmapRegion (fragProtNone addr len) addr len 0
  | ptsTo (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
      RawMunmapRegion (fragPtsTo addr (.own 1) bs) addr bs.length bs.length
  | sep {f1 f2 : MachineFrag} {addr : BitVec 64} {n1 n2 r1 r2 : Nat}
      (h1 : RawMunmapRegion f1 addr n1 r1)
      (h2 : RawMunmapRegion f2 (addr + BitVec.ofNat 64 n1) n2 r2)
      (hsum : n1 + n2 ≤ 2 ^ 64) :
      RawMunmapRegion (f1 ⊙ f2) addr (n1 + n2) (r1 + r2)

/-- Lift an AArch64 `RawMunmapRegion` witness into its architecture-neutral `RawMunmapRegionCore`
    preimage under `ofLinux`. -/
theorem RawMunmapRegion.toCore {f : MachineFrag} {addr : BitVec 64} {size refund : Nat}
    (h : RawMunmapRegion f addr size refund) :
    ∃ fCore : LinuxMemFrag, ofLinux fCore = f ∧ RawMunmapRegionCore fCore addr size refund := by
  induction h with
  | zero addr => exact ⟨{}, rfl, .zero addr⟩
  | uninit addr len hlen => exact ⟨LinuxMemFrag.fragPtsToUninit addr len, rfl, .uninit addr len hlen⟩
  | lazyFree addr len hlen => exact ⟨LinuxMemFrag.fragLazyFree addr len, rfl, .lazyFree addr len hlen⟩
  | protNone addr len hlen => exact ⟨LinuxMemFrag.fragProtNone addr len, rfl, .protNone addr len hlen⟩
  | ptsTo addr bs hlen => exact ⟨LinuxMemFrag.fragPtsTo addr (.own 1) bs, rfl, .ptsTo addr bs hlen⟩
  | sep _ _ hsum ih1 ih2 =>
    rcases ih1 with ⟨c1, rfl, hc1⟩
    rcases ih2 with ⟨c2, rfl, hc2⟩
    exact ⟨c1 ⊙ c2, rfl, .sep hc1 hc2 hsum⟩

theorem rawMunmapRegion_bounds {f : MachineFrag} {addr : BitVec 64} {size refund : Nat}
    (h : RawMunmapRegion f addr size refund) :
    size ≤ 2 ^ 64 ∧ refund ≤ size := by
  rcases h.toCore with ⟨_, _, hc⟩
  exact rawMunmapRegionCore_bounds hc

private theorem syscall_standard_munmap_dispatch :
    ∀ s s' : State, s.readReg64 .x8 = SYS_MUNMAP →
      Syscall.standard s s' →
      AsmCore.SyscallHandlerRel.ofFn AsmCore.execMunmap Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
        (fun r => s' = Arm64.applySyscallResult s r) :=
  syscall_standard_det_dispatch rfl fun _ => rfl

/-- `SYS_munmap` (`215`) over any owned `RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund`:
    unmaps `[rb.x0, rb.x0 + size)`, refunds `fragPhysMem refund`, and sets `X0 := 0`. -/
theorem step_sys_munmap_raw {pc : BitVec 64} {rb : MachineRegs} {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (size / PAGE_SIZE)))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPhysMem refund)) := by
  intro size
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragMappedPageRange, ownFrag_op]; exact .rfl)
    hnr syscall_standard_munmap_dispatch
    (fun _ => linuxStep_munmap_oom hpg hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_fragPhysMem, ownFrag_op]
      exact .rfl)
    (hcodePost := fun _ fPost ⟨_, hf⟩ a ag hc => by
      subst hf; simp_all [LinuxMemFrag.fragPhysMem])

/-- `SYS_munmap` (`215`) over an owned `RawMunmapRegion f rb.x0 size refund` paired with its
    exclusive page-unmap authority and redeemable `fragVmaTokenAt g rb.x0 size`: unmaps
    `[rb.x0, rb.x0 + size)`, refunds both `fragPhysMem refund` and `fragVaSlotsAt g 2`,
    and sets `X0 := 0`. -/
theorem step_sys_munmap_vma_raw_at (g : VaGranularity) {pc : BitVec 64} {rb : MachineRegs}
    {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (size / PAGE_SIZE)) ∗
            ownFrag (fragVmaTokenAt g rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPhysMem refund) ∗
            ownFrag (fragVaSlotsAt g 2)) := by
  intro size
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragMappedPageRange, ofLinux_fragVmaTokenAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_munmap_dispatch
    (fun _ => linuxStep_munmap_vma_at_oom g hpg hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]
      exact .rfl)
    (hcodePost := fun _ fPost ⟨_, hf⟩ a ag hc => by
      subst hf
      simp only [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPhysMem, LinuxMemFrag.fragVaSlotsAt] at hc
      cases hc)

theorem step_sys_munmap_vma_exact_raw_at (g : VaGranularity) {pc : BitVec 64} {rb : MachineRegs}
    {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (size / PAGE_SIZE)) ∗
            ownFrag (fragVmaTokenAt g rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPhysMem refund) ∗
            ownFrag (fragVaSlotsAt g (vmaTokenSlotCost g size))) := by
  intro size
  rcases hreg.toCore with ⟨fCore, rfl, hcore⟩
  refine rawStepAt4Oom_of_linuxSyscallStepOom_eq halign
    (by simp only [ofLinux_op, ofLinux_fragMappedPageRange, ofLinux_fragVmaTokenAt, ownFrag_op]; exact .rfl)
    hnr syscall_standard_munmap_dispatch
    (fun _ => linuxStep_munmap_vma_exact_at_oom g hpg hlen_pos hlim hcore)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_op, ofLinux_fragPhysMem, ofLinux_fragVaSlotsAt, ownFrag_op]
      exact .rfl)
    (hcodePost := fun _ fPost ⟨_, hf⟩ a ag hc => by
      subst hf
      simp only [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPhysMem, LinuxMemFrag.fragVaSlotsAt] at hc
      cases hc)

theorem step_sys_munmap_vma_raw {pc : BitVec 64} {rb : MachineRegs} {f : MachineFrag} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : RawMunmapRegion f rb.x0 (pageAlignUp rb.x1.toNat) refund) :
    let size := pageAlignUp rb.x1.toNat
    RawStepAt4Oom 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag f ∗
            ownFrag (fragMappedPageRange (rb.x0.toNat / PAGE_SIZE) (size / PAGE_SIZE)) ∗
            ownFrag (fragVmaToken rb.x0 size))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragPhysMem refund) ∗
            ownFrag (fragVaSlots 2)) :=
  step_sys_munmap_vma_raw_at .gib64 halign hnr hpg hlen_pos hlim hreg

end AtomSep
