/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Mm.Mprotect
public import AsmCore.Syscalls.Mm.Mmap
public import ProofLib.Core.ModelVmSyscallsCore

/-!
# Architecture-Neutral Virtual-Memory Syscall Core: `mprotect` & `munmap` (`ProofLib.Core.ModelVmProtectCore`)

- **Layer / Role**: Internal engine VM syscall library (`ProofLib:Core`, zero ISA-specific
  imports).
- **Purpose**: ISA-agnostic `LinuxSyscallStep` soundness theorems over `LinuxMemFrag` /
  `LinuxMemRel` for:
  1. `AsmCore.execMprotect` (`len = 0`, `fragPtsToUninit` → `fragProtNone`, `fragProtNone` →
     `fragPtsToUninit`, idempotent `fragPtsToUninit`, idempotent `PROT_READ | PROT_EXEC` on
     `fragCodeAt`, and one-way W^X freeze `fragPtsTo (.own 1)` → `fragCodeAt`).
  2. `AsmCore.execMunmap` over any composable `RawMunmapRegionCore` (without VMA token, redeeming
     `fragVmaTokenAt` for `2` VA slots, or redeeming `fragVmaTokenAt` for exact
     `vmaTokenSlotCost g size` VA slots).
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

/-! ## Private Helpers -/

private theorem allPerm_rx_of_fragCodeAt {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length ≤ 2 ^ 64)
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragCodeAt addr bs)) :
    m.allPerm (· == some Perm.rx) addr bs.length = true := by
  refine LinuxMem.allPerm_of_pointwise fun i hi => ?_
  let a := addr + BitVec.ofNat 64 i
  have hsub : (a - addr).toNat = i := LinuxMem.sub_add_ofNat64_toNat (by omega)
  have hidx : (a - addr).toNat < bs.length := by rw [hsub]; exact hi
  have hfrag : (LinuxMemFrag.fragCodeAt addr bs).codeMem a =
      some (Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx))) := by
    simp only [LinuxMemFrag.fragCodeAt, hlen, hidx, ↓reduceIte, ↓reduceDIte]
  obtain ⟨_, _, hperm, _, _⟩ := hrel.2.1 a _ hfrag
  simpa [a] using hperm

private theorem setPhysMemAvail_sub_zero (os : LinuxOsState) :
    os.setPhysMemAvail (os.physMemAvail - 0) = os := by
  cases os
  rfl

private theorem linuxMemRel_insert_vaSlots_at {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {frame : LinuxMemFrag} (g : VaGranularity) (n : Nat)
    (hrel : LinuxMemRel cfg m os frame)
    (hvas : VaSlotsRelCore cfg m ((LinuxMemFrag.fragVaSlotsAt g n).os.vaSlots • frame.os.vaSlots)) :
    LinuxMemRel cfg m os (LinuxMemFrag.fragVaSlotsAt g n ⊙ frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, _, hsa, hsas, hsm, hsp, hoom⟩
  have hdata_eq : (LinuxMemFrag.fragVaSlotsAt g n ⊙ frame).dataMem = frame.dataMem := by
    funext a; rfl
  have hcode_eq : (LinuxMemFrag.fragVaSlotsAt g n ⊙ frame).codeMem = frame.codeMem := by
    funext a; rfl
  have hanon_eq : (LinuxMemFrag.fragVaSlotsAt g n ⊙ frame).os.anonMem = frame.os.anonMem := by
    funext a; rfl
  have hfds_eq : (LinuxMemFrag.fragVaSlotsAt g n ⊙ frame).os.fds = frame.os.fds := by
    funext fd; rfl
  refine ⟨by rw [hdata_eq]; exact hd,
    by rw [hcode_eq]; exact hc,
    by rw [hanon_eq]; exact ha,
    hbrk,
    by show 0 + frame.os.physBudget.val ≤ os.physMemAvail; have h : frame.os.physBudget.val ≤ os.physMemAvail := hphys; omega,
    by refine ⟨fun hres => hfds.1 ?_, fun fd x hx => hfds.2 fd x ?_⟩
       · unfold LinuxUR.hasFsRes at hres ⊢
         simpa [LinuxMemFrag.fragVaSlotsAt, Iris.ORA.op, LinuxMemFrag.opVal, LinuxUR.opVal, Nat.zero_add] using hres
       · rwa [hfds_eq] at hx,
    by show 0 + frame.os.fdCredit.val ≤ freeDynamicFds os.fs; omega,
    hsi, hso, hse, hfs,
    hvas,
    hsa, hsas, hsm, hsp, hoom⟩

/-! ## 1. `mprotect` (`AsmCore.execMprotect`) -/

/-- `mprotect` with `len = 0` when the untagged address is page-aligned and
    `prot ∈ {PROT_NONE, PROT_READ | PROT_WRITE, PROT_READ | PROT_EXEC}`: returns `0` without
    modifying memory or OS state. -/
theorem linuxStep_mprotect_zero_untagged {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE ∨ args.a2 = MMAP_PROT_RW ∨ args.a2 = MMAP_PROT_RX)
    (hpg : (env.abi.untagAddr args.a0).toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) := by
  refine LinuxSyscallStep.ofPureRet fun m os _ _ => ?_
  unfold AsmCore.execMprotect
  dsimp only
  have hp_ok :
      (args.a2 != MMAP_PROT_NONE && args.a2 != MMAP_PROT_READ &&
        args.a2 != MMAP_PROT_RW && args.a2 != MMAP_PROT_RX) = false := by
    rcases hprot with h | h | h <;> (rw [h]; decide)
  have hpg_ok : ((env.abi.untagAddr args.a0).toNat % PAGE_SIZE != 0) = false := by
    simp [hpg]
  simp only [hp_ok, hpg_ok, hlen0, BitVec.toNat_ofNat, Nat.zero_mod, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte]

/-- `mprotect` with `len = 0`: returns `0` without modifying memory when `args.a0` is page-aligned
    within `[0, env.cfg.vaLimit]` and `prot ∈ {PROT_NONE, PROT_READ | PROT_WRITE}`. -/
theorem linuxStep_mprotect_zero {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE ∨ args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64)
    (hlim : args.a0.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) :=
  linuxStep_mprotect_zero_untagged
    (hprot.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (by rw [env.untag_of_le args.a0 hlim]; exact hpg)
    hlen0

/-- `mprotect` setting `PROT_NONE` on `fragPtsToUninit args.a0 size ⊙ fragAnonRange args.a0 size`:
    charges `0` and refunds `0` physical memory, leaves OS state unchanged, produces
    `fragProtNone args.a0 size ⊙ fragAnonRange args.a0 size`, and returns `0`. -/
theorem linuxStep_mprotect_uninit_to_protNone {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧
        fPost = LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : size ≤ 2 ^ 64 := by dsimp only [size] at *; omega
  have hrel0 : LinuxMemRel env.cfg m os
      (fragDataExclCore false args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) := by
    simpa [fragDataExclCore] using hrel
  obtain ⟨hall_nf, hall_mp, _, _⟩ :=
    linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := true) hsize64 hrel0
  have hnostk : os.touchesUnfaultedStack m args.a0 size = false :=
    touchesUnfaultedStack_false_of_fragAnonRange hsize64 (by
      rwa [show LinuxMemFrag.fragAnonRange args.a0 size ⊙ LinuxMemFrag.fragPtsToUninit args.a0 size =
        LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size by ac_rfl])
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hlen_bound : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
    have := le_pageAlignUp args.a1.toNat
    unfold PAGE_SIZE
    omega
  have hsum_lt64 : args.a0.toNat + size < 2 ^ 64 := by omega
  have hres : AsmCore.execMprotect env.abi args m os =
      SyscallResult.retVal (m.setPermNonFrozen args.a0 size Perm.protNone)
        (os.setVmAccounting os.totalVm (os.dataVm - m.countDataRw os.isStackByte args.a0 size)) 0#64 := by
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped
    dsimp only
    rw [huntag, hprot, env.vaLimit_eq]
    have hp_ok :
        (MMAP_PROT_NONE != MMAP_PROT_NONE && MMAP_PROT_NONE != MMAP_PROT_READ &&
          MMAP_PROT_NONE != MMAP_PROT_RW && MMAP_PROT_NONE != MMAP_PROT_RX) = false := by
      decide
    have hp_rx : (MMAP_PROT_NONE == MMAP_PROT_RX) = false := by decide
    have hp_read : (MMAP_PROT_NONE == MMAP_PROT_READ) = false := by decide
    have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
    have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    dsimp only [size] at hall_nf hall_mp hsum_lt64 hnostk
    simp only [hp_ok, hp_rx, hp_read, hpg_ok, hlen_ne, hlen_bound, hsum_lt64, hlim, hall_nf, hall_mp, hnostk,
      beq_self_eq_true, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hres]
  refine ⟨LinuxMem.setPermNonFrozen_keepsFrozen m args.a0 size Perm.protNone,
    rfl, rfl, rfl,
    LinuxMem.setPermNonFrozen_userVaMapped hva args.a0 size Perm.protNone,
    hsig,
    LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  have hfr' : LinuxMemRel env.cfg m os
      (fragDataExclCore false args.a0 size ⊙ (LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame)) := by
    simpa [fragDataExclCore, Iris.ORA.assoc] using hfr
  have hupd := (linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := true) hsize64 hfr').2.2.2
  rwa [show (LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame =
    fragDataExclCore true args.a0 size ⊙ (LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame) by
      simp only [fragDataExclCore, ↓reduceIte]; ac_rfl]

/-- `mprotect` setting `PROT_READ | PROT_WRITE` on `fragProtNone args.a0 size`: charges
    `fragPhysMem size` (`countRw = 0`, `.OutOfMemory` unreachable), produces
    `fragPtsToUninit args.a0 size`, and returns `0`. -/
theorem linuxStep_mprotect_protNone_to_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragPhysMem size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPtsToUninit args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : size ≤ 2 ^ 64 := by dsimp only [size] at *; omega
  have hphys_le : size ≤ os.physMemAvail :=
    linuxMemRel_physBudget_le (linuxMemRel_mono_right hrel)
  have hrel0 : LinuxMemRel env.cfg m os
      (fragDataExclCore true args.a0 size ⊙ LinuxMemFrag.fragPhysMem size) := by
    simpa [fragDataExclCore] using hrel
  obtain ⟨hall_nf, hall_mp, hcnt, _⟩ :=
    linuxMemRel_setPermNonFrozen_excl (inTag := true) (outTag := false) hsize64 hrel0
  simp only [↓reduceIte] at hcnt
  have hnostk : os.touchesUnfaultedStack m args.a0 size = false := by
    refine touchesUnfaultedStack_false_of_allPerm_ne_rw fun i hi => ?_
    have hpn := (linuxMemRel_mono_left hrel).1 (args.a0 + BitVec.ofNat 64 i) _ (by
      have hsub : ((args.a0 + BitVec.ofNat 64 i) - args.a0).toNat = i :=
        LinuxMem.sub_add_ofNat64_toNat (by omega)
      simp only [LinuxMemFrag.fragProtNone, hsize64, hsub, hi, ↓reduceIte]; rfl)
    rw [hpn.1]; decide
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hlen_bound : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
    have := le_pageAlignUp args.a1.toNat
    unfold PAGE_SIZE
    omega
  have hsum_lt64 : args.a0.toNat + size < 2 ^ 64 := by omega
  have hres : AsmCore.execMprotect env.abi args m os =
      SyscallResult.retVal (m.setPermNonFrozen args.a0 size Perm.rw)
        ((os.setPhysMemAvail (os.physMemAvail - size)).setVmAccounting os.totalVm
          (os.dataVm + (m.countDataMapped os.isStackByte args.a0 size -
            m.countDataRw os.isStackByte args.a0 size))) 0#64 := by
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped LinuxOsState.rlimitDataExceeded
    dsimp only
    rw [huntag, hprot, env.vaLimit_eq]
    have hp_ok :
        (MMAP_PROT_RW != MMAP_PROT_NONE && MMAP_PROT_RW != MMAP_PROT_READ &&
          MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_RX) = false := by
      decide
    have hp_rx : (MMAP_PROT_RW == MMAP_PROT_RX) = false := by decide
    have hp_read : (MMAP_PROT_RW == MMAP_PROT_READ) = false := by decide
    have hp_none : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
    have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
    have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    dsimp only [size] at hall_nf hall_mp hcnt hphys_le hsum_lt64 hnostk
    simp only [hp_ok, hp_rx, hp_read, hp_none, hpg_ok, hlen_ne, hlen_bound, hsum_lt64, hlim, hall_nf,
      hall_mp, hcnt, hnostk, Nat.sub_zero, hsig.2.2, hphys_le, decide_true, Bool.not_true,
      Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hres]
  refine ⟨LinuxMem.setPermNonFrozen_keepsFrozen m args.a0 size Perm.rw,
    rfl, rfl, rfl,
    LinuxMem.setPermNonFrozen_userVaMapped hva args.a0 size Perm.rw,
    hsig,
    LinuxMemFrag.fragPtsToUninit args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 : LinuxMemRel env.cfg m os
      (fragDataExclCore true args.a0 size ⊙ (LinuxMemFrag.fragPhysMem size ⊙ frame)) := by
    rwa [show fragDataExclCore true args.a0 size ⊙ (LinuxMemFrag.fragPhysMem size ⊙ frame) =
      (LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragPhysMem size) ⊙ frame by
        simp only [fragDataExclCore, ↓reduceIte]; ac_rfl]
  have h2 := (linuxMemRel_setPermNonFrozen_excl (inTag := true) (outTag := false) hsize64 h1).2.2.2
  exact (linuxMemRel_sub_physBudget (n := size) (by
    rwa [show LinuxMemFrag.fragPhysMem size ⊙ (LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ frame) =
      fragDataExclCore false args.a0 size ⊙ (LinuxMemFrag.fragPhysMem size ⊙ frame) by
        simp only [fragDataExclCore, Bool.false_eq_true, ↓reduceIte]; ac_rfl])).2

/-- `mprotect` upgrading zero-filled `PROT_NONE` reservation `fragProtNoneZero args.a0 size`
    plus `fragPhysMem size` to `PROT_READ | PROT_WRITE`: charges `size` bytes of physical
    memory (`countRw = 0`), preserves zero bytes yielding
    `fragPtsTo args.a0 (.own 1) (List.replicate size 0#8)`, and returns `0`. -/
theorem linuxStep_mprotect_protNoneZero_to_zero {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragProtNoneZero args.a0 size ⊙ LinuxMemFrag.fragPhysMem size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8)) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : size ≤ 2 ^ 64 := by dsimp only [size] at *; omega
  have hphys_le : size ≤ os.physMemAvail :=
    linuxMemRel_physBudget_le (linuxMemRel_mono_right hrel)
  obtain ⟨hall_nf, hall_mp, hcnt, _⟩ :=
    linuxMemRel_setPermNonFrozen_protNoneZero_to_zero hsize64 hrel
  have hnostk : os.touchesUnfaultedStack m args.a0 size = false := by
    refine touchesUnfaultedStack_false_of_allPerm_ne_rw fun i hi => ?_
    have hpn := (linuxMemRel_mono_left hrel).1 (args.a0 + BitVec.ofNat 64 i) _ (by
      have hsub : ((args.a0 + BitVec.ofNat 64 i) - args.a0).toNat = i :=
        LinuxMem.sub_add_ofNat64_toNat (by omega)
      simp only [LinuxMemFrag.fragProtNoneZero, hsize64, hsub, hi, ↓reduceIte]; rfl)
    rw [hpn.1]; decide
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hlen_bound : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
    have := le_pageAlignUp args.a1.toNat
    unfold PAGE_SIZE
    omega
  have hsum_lt64 : args.a0.toNat + size < 2 ^ 64 := by omega
  have hres : AsmCore.execMprotect env.abi args m os =
      SyscallResult.retVal (m.setPermNonFrozen args.a0 size Perm.rw)
        ((os.setPhysMemAvail (os.physMemAvail - size)).setVmAccounting os.totalVm
          (os.dataVm + (m.countDataMapped os.isStackByte args.a0 size -
            m.countDataRw os.isStackByte args.a0 size))) 0#64 := by
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped LinuxOsState.rlimitDataExceeded
    dsimp only
    rw [huntag, hprot, env.vaLimit_eq]
    have hp_ok :
        (MMAP_PROT_RW != MMAP_PROT_NONE && MMAP_PROT_RW != MMAP_PROT_READ &&
          MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_RX) = false := by
      decide
    have hp_rx : (MMAP_PROT_RW == MMAP_PROT_RX) = false := by decide
    have hp_read : (MMAP_PROT_RW == MMAP_PROT_READ) = false := by decide
    have hp_none : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
    have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
    have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    dsimp only [size] at hall_nf hall_mp hcnt hphys_le hsum_lt64 hnostk
    simp only [hp_ok, hp_rx, hp_read, hp_none, hpg_ok, hlen_ne, hlen_bound, hsum_lt64, hlim, hall_nf,
      hall_mp, hcnt, hnostk, Nat.sub_zero, hsig.2.2, hphys_le, decide_true, Bool.not_true, Bool.and_false,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hres]
  refine ⟨LinuxMem.setPermNonFrozen_keepsFrozen m args.a0 size Perm.rw,
    rfl, rfl, rfl,
    LinuxMem.setPermNonFrozen_userVaMapped hva args.a0 size Perm.rw,
    hsig,
    LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8),
    fun frame hfr => ?_, rfl, rfl⟩
  have h1 : LinuxMemRel env.cfg m os
      (LinuxMemFrag.fragProtNoneZero args.a0 size ⊙ (LinuxMemFrag.fragPhysMem size ⊙ frame)) := by
    rwa [show LinuxMemFrag.fragProtNoneZero args.a0 size ⊙ (LinuxMemFrag.fragPhysMem size ⊙ frame) =
      (LinuxMemFrag.fragProtNoneZero args.a0 size ⊙ LinuxMemFrag.fragPhysMem size) ⊙ frame by ac_rfl]
  have h2 := (linuxMemRel_setPermNonFrozen_protNoneZero_to_zero hsize64 h1).2.2.2
  exact (linuxMemRel_sub_physBudget (n := size) (by
    rwa [show LinuxMemFrag.fragPhysMem size ⊙
          (LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙ frame) =
      LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8) ⊙
        (LinuxMemFrag.fragPhysMem size ⊙ frame) by ac_rfl])).2

/-- Idempotent `mprotect` setting `PROT_READ | PROT_WRITE` on already-writable
    `fragPtsToUninit args.a0 size ⊙ fragAnonRange args.a0 size`: charges `0` physical memory
    (`countRw = size`), preserves `fragPtsToUninit args.a0 size ⊙ fragAnonRange args.a0 size`,
    and returns `0`. -/
theorem linuxStep_mprotect_uninit_to_uninit {env : LinuxSyscallEnv} {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) := by
  intro size
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : size ≤ 2 ^ 64 := by dsimp only [size] at *; omega
  have hrel0 : LinuxMemRel env.cfg m os
      (fragDataExclCore false args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) := by
    simpa [fragDataExclCore] using hrel
  obtain ⟨hall_nf, hall_mp, hcnt, _⟩ :=
    linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := false) hsize64 hrel0
  simp only [Bool.false_eq_true, ↓reduceIte] at hcnt
  have hnostk : os.touchesUnfaultedStack m args.a0 size = false :=
    touchesUnfaultedStack_false_of_fragAnonRange hsize64 (by
      rwa [show LinuxMemFrag.fragAnonRange args.a0 size ⊙ LinuxMemFrag.fragPtsToUninit args.a0 size =
        LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size by ac_rfl])
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hlen_bound : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
    have := le_pageAlignUp args.a1.toNat
    unfold PAGE_SIZE
    omega
  have hsum_lt64 : args.a0.toNat + size < 2 ^ 64 := by omega
  have hres : AsmCore.execMprotect env.abi args m os =
      SyscallResult.retVal (m.setPermNonFrozen args.a0 size Perm.rw)
        (os.setVmAccounting os.totalVm
          (os.dataVm + (m.countDataMapped os.isStackByte args.a0 size -
            m.countDataRw os.isStackByte args.a0 size))) 0#64 := by
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped LinuxOsState.rlimitDataExceeded
    dsimp only
    rw [huntag, hprot, env.vaLimit_eq]
    have hp_ok :
        (MMAP_PROT_RW != MMAP_PROT_NONE && MMAP_PROT_RW != MMAP_PROT_READ &&
          MMAP_PROT_RW != MMAP_PROT_RW && MMAP_PROT_RW != MMAP_PROT_RX) = false := by
      decide
    have hp_rx : (MMAP_PROT_RW == MMAP_PROT_RX) = false := by decide
    have hp_read : (MMAP_PROT_RW == MMAP_PROT_READ) = false := by decide
    have hp_none : (MMAP_PROT_RW == MMAP_PROT_NONE) = false := by decide
    have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
    have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    dsimp only [size] at hall_nf hall_mp hcnt hsum_lt64 hnostk
    simp only [hp_ok, hp_rx, hp_read, hp_none, hpg_ok, hlen_ne, hlen_bound, hsum_lt64, hlim, hall_nf,
      hall_mp, hcnt, hnostk, Nat.sub_self, Nat.zero_le, setPhysMemAvail_sub_zero, hsig.2.2,
      decide_true, Bool.not_true, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [hres]
  refine ⟨LinuxMem.setPermNonFrozen_keepsFrozen m args.a0 size Perm.rw,
    rfl, rfl, rfl,
    LinuxMem.setPermNonFrozen_userVaMapped hva args.a0 size Perm.rw,
    hsig,
    LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size,
    fun frame hfr => ?_, rfl, rfl⟩
  have hfr' : LinuxMemRel env.cfg m os
      (fragDataExclCore false args.a0 size ⊙ (LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame)) := by
    simpa [fragDataExclCore, Iris.ORA.assoc] using hfr
  have hupd := (linuxMemRel_setPermNonFrozen_excl (inTag := false) (outTag := false) hsize64 hfr').2.2.2
  rwa [show (LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) ⊙ frame =
    fragDataExclCore false args.a0 size ⊙ (LinuxMemFrag.fragAnonRange args.a0 size ⊙ frame) by
      simp only [fragDataExclCore, Bool.false_eq_true, ↓reduceIte]; ac_rfl]

/-- Idempotent `mprotect` with `PROT_READ | PROT_EXEC` (`0x5`) on `fragCodeAt args.a0 bs`
    (`bs.length = pageAlignUp args.a1.toNat`): returns `0` without modifying memory or charging
    physical memory (handles both `args.a1 = 0` and `0 < args.a1.toNat`). -/
theorem linuxStep_mprotect_rx {env : LinuxSyscallEnv} {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RX)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_len : bs.length = pageAlignUp args.a1.toNat) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragCodeAt args.a0 bs) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragCodeAt args.a0 bs) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hres : AsmCore.execMprotect env.abi args m os = SyscallResult.retVal m os 0#64 := by
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped
    dsimp only
    rw [huntag, hprot, env.vaLimit_eq]
    have hp_ok :
        (MMAP_PROT_RX != MMAP_PROT_NONE && MMAP_PROT_RX != MMAP_PROT_READ &&
          MMAP_PROT_RX != MMAP_PROT_RW && MMAP_PROT_RX != MMAP_PROT_RX) = false := by
      decide
    have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
    rw [hp_ok, hpg_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlen0 : args.a1.toNat = 0
    · simp [hlen0]
    · have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr hlen0
      have hlim48 := env.cfg.vaLimit_le
      have hlen_bound : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
        have := le_pageAlignUp args.a1.toNat
        unfold PAGE_SIZE
        omega
      have hsum_lt64 : args.a0.toNat + pageAlignUp args.a1.toNat < 2 ^ 64 := by omega
      have hbs64 : bs.length ≤ 2 ^ 64 := by omega
      have hall_rx : m.allPerm (· == some Perm.rx) args.a0 (pageAlignUp args.a1.toNat) = true := by
        rw [← hbs_len]
        exact allPerm_rx_of_fragCodeAt hbs64 hrel
      have hall_mp : m.allPerm (·.mapped) args.a0 (pageAlignUp args.a1.toNat) = true := by
        refine LinuxMem.allPerm_of_pointwise fun i hi => ?_
        have hrx := LinuxMem.pointwise_of_allPerm hall_rx hi
        have hrx' : m.perm (args.a0 + BitVec.ofNat 64 i) = some Perm.rx := eq_of_beq hrx
        rw [hrx']; rfl
      have hnostk : os.touchesUnfaultedStack m args.a0 (pageAlignUp args.a1.toNat) = false := by
        refine touchesUnfaultedStack_false_of_allPerm_ne_rw fun i hi => ?_
        have hrx := LinuxMem.pointwise_of_allPerm hall_rx hi
        have hrx' : m.perm (args.a0 + BitVec.ofNat 64 i) = some Perm.rx := eq_of_beq hrx
        rw [hrx']; decide
      simp only [hlen_ne, hlen_bound, hsum_lt64, hlim, hnostk, hall_mp, beq_self_eq_true, hall_rx,
        decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [hres]
  exact ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
    LinuxMemFrag.fragCodeAt args.a0 bs, fun _ h => h, rfl, rfl⟩

/-- One-way W^X `mprotect` with `PROT_READ | PROT_EXEC` (`0x5`) transitioning
    `fragPtsTo args.a0 (.own 1) bs ⊙ fragAnonRange args.a0 bs.length`
    (`bs.length = pageAlignUp args.a1.toNat`) into persistent executable
    `fragCodeAt args.a0 bs ⊙ fragAnonRange args.a0 bs.length`: charges `0` physical memory,
    preserves byte contents, freezes the range as `Perm.rx`, and returns `0` (handles both
    `args.a1 = 0` and `0 < args.a1.toNat`). -/
theorem linuxStep_mprotect_rw_to_rx {env : LinuxSyscallEnv} {args : SyscallArgs}
    {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RX)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_len : bs.length = pageAlignUp args.a1.toNat) :
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙ LinuxMemFrag.fragAnonRange args.a0 bs.length) onExit onOom
      (fun ret fPost => ret = 0#64 ∧
        fPost = LinuxMemFrag.fragCodeAt args.a0 bs ⊙ LinuxMemFrag.fragAnonRange args.a0 bs.length) := by
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hp_ok :
      (MMAP_PROT_RX != MMAP_PROT_NONE && MMAP_PROT_RX != MMAP_PROT_READ &&
        MMAP_PROT_RX != MMAP_PROT_RW && MMAP_PROT_RX != MMAP_PROT_RX) = false := by
    decide
  have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
  by_cases hlen0 : args.a1.toNat = 0
  · have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hbs_len, hlen0]; rfl)
    subst hbs_nil
    have hres : AsmCore.execMprotect env.abi args m os = SyscallResult.retVal m os 0#64 := by
      unfold AsmCore.execMprotect
      dsimp only
      rw [huntag, hprot, env.vaLimit_eq, hp_ok, hpg_ok]
      simp [hlen0]
    rw [hres]
    refine ⟨keepsFrozen_refl m, rfl, rfl, rfl, hva, hsig,
      LinuxMemFrag.fragCodeAt args.a0 [] ⊙ LinuxMemFrag.fragAnonRange args.a0 0,
      fun frame hfr => ?_, rfl, rfl⟩
    dsimp only [SyscallResult.retVal]
    have hEq : LinuxMemFrag.fragCodeAt args.a0 [] = LinuxMemFrag.fragPtsTo args.a0 (.own 1) [] := by
      ext a <;> simp [LinuxMemFrag.fragCodeAt, LinuxMemFrag.fragPtsTo]
    rw [hEq]
    exact hfr
  · let size := pageAlignUp args.a1.toNat
    have hlim48 := env.cfg.vaLimit_le
    have hlen_bound : args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE := by
      have := le_pageAlignUp args.a1.toNat
      unfold PAGE_SIZE
      omega
    have hsum_lt64 : args.a0.toNat + size < 2 ^ 64 := by omega
    have hsize64 : size ≤ 2 ^ 64 := by omega
    have hbs64 : bs.length ≤ 2 ^ 64 := by omega
    have hlen_pos : 0 < size := by
      have := le_pageAlignUp args.a1.toNat
      omega
    have hnostk : os.touchesUnfaultedStack m args.a0 size = false := by
      dsimp only [size]; rw [← hbs_len]
      exact touchesUnfaultedStack_false_of_fragAnonRange hbs64 (by
        rwa [show LinuxMemFrag.fragAnonRange args.a0 bs.length ⊙ LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs =
          LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙ LinuxMemFrag.fragAnonRange args.a0 bs.length by ac_rfl])
    have hrel_pts := linuxMemRel_mono_left hrel
    have hbytes : ∀ (i : Nat) (hi : i < bs.length),
        m.perm (args.a0 + BitVec.ofNat 64 i) = some Perm.rw ∧
        m.isLazyFree (args.a0 + BitVec.ofNat 64 i) = false ∧
        m.read8 (args.a0 + BitVec.ofNat 64 i) = bs[i]'hi := by
      intro i hi
      let a := args.a0 + BitVec.ofNat 64 i
      have hsub : (a - args.a0).toNat = i := LinuxMem.sub_add_ofNat64_toNat (by omega)
      have hidx : (a - args.a0).toNat < bs.length := by rw [hsub]; exact hi
      have hfrag : (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (bs[(a - args.a0).toNat]'hidx)))) := by
        simp only [LinuxMemFrag.fragPtsTo, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
      have hdc := hrel_pts.1 a _ hfrag
      obtain ⟨_, b, hag, hnlf, hrb, hperm⟩ := hdc
      have hbeq : b = bs[i]'hi := by
        have hdist : Iris.OFE.Dist 0
            (Iris.toAgree (DiscreteVal.mk (bs[(a - args.a0).toNat]'hidx)))
            (Iris.toAgree (DiscreteVal.mk b)) := by
          rw [hag]
        have hinj : DiscreteVal.mk (bs[(a - args.a0).toNat]'hidx) = DiscreteVal.mk b :=
          Iris.toAgree.inj hdist
        have h1 : bs[(a - args.a0).toNat]'hidx = b := congrArg DiscreteVal.val hinj
        have h2 : bs[(a - args.a0).toNat]'hidx = bs[i]'hi := by congr 1
        exact h1.symm.trans h2
      exact ⟨hperm, hnlf, hbeq ▸ hrb⟩
    have hall_rw : m.allPerm (· == some Perm.rw) args.a0 size = true := by
      refine LinuxMem.allPerm_of_pointwise fun i hi => ?_
      rw [(hbytes i (by omega)).1]; rfl
    have hall_mp : m.allPerm (·.mapped) args.a0 size = true := by
      refine LinuxMem.allPerm_of_pointwise fun i hi => ?_
      rw [(hbytes i (by omega)).1]; rfl
    have hall_mr : m.allMetaReadable args.a0 size = true := by
      refine LinuxMem.allMetaReadable_of_pointwise fun i hi => (hbytes i (by omega)).2.1
    have hnot_rx : m.allPerm (· == some Perm.rx) args.a0 size = false := by
      cases hs : size with
      | zero => omega
      | succ k =>
        have h0 : m.perm args.a0 = some Perm.rw := by
          simpa using (hbytes 0 (by omega)).1
        have hne' : (some Perm.rw == some Perm.rx) = false := by decide
        simp only [Mem.allPerm, h0, hne', Bool.false_and]
    have hnot_map : m.canMap args.a0 size = false := by
      cases hs : size with
      | zero => omega
      | succ k =>
        have h0 : m.perm args.a0 = some Perm.rw := by
          simpa using (hbytes 0 (by omega)).1
        simp [Mem.canMap, Mem.allPerm, h0]
    have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr hlen0
    let m' := m.setPermNonFrozen args.a0 size Perm.rx
    let os' := os.setVmAccounting os.totalVm (os.dataVm - m.countDataRw os.isStackByte args.a0 size)
    have hres : AsmCore.execMprotect env.abi args m os = SyscallResult.retVal m' os' 0#64 := by
      unfold AsmCore.execMprotect AsmCore.execMprotectMapped
      dsimp only
      rw [huntag, hprot, env.vaLimit_eq, hp_ok, hpg_ok]
      dsimp only [size, m', os'] at hsum_lt64 hall_rw hall_mp hall_mr hnot_rx hnot_map hnostk ⊢
      simp only [hlen_ne, hlen_bound, hsum_lt64, hlim, hnostk, beq_self_eq_true,
        hnot_rx, hall_mp, hall_rw, hall_mr,
        decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hres]
    refine ⟨LinuxMem.setPermNonFrozen_keepsFrozen m args.a0 size Perm.rx,
      rfl, rfl, rfl,
      LinuxMem.setPermNonFrozen_userVaMapped hva args.a0 size Perm.rx,
      hsig,
      LinuxMemFrag.fragCodeAt args.a0 bs ⊙ LinuxMemFrag.fragAnonRange args.a0 bs.length,
      fun frame hfr => ?_, rfl, rfl⟩
    dsimp only [SyscallResult.retVal]
    let frame' := LinuxMemFrag.fragAnonRange args.a0 bs.length ⊙ frame
    have hfr' : LinuxMemRel env.cfg m os (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙ frame') := by
      simpa [frame', Iris.ORA.assoc] using hfr
    suffices hsuff : LinuxMemRel env.cfg m' os' (LinuxMemFrag.fragCodeAt args.a0 bs ⊙ frame') by
      simpa [frame', Iris.ORA.assoc] using hsuff
    rcases hfr' with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hvaS, hsa, hsas, hsm, hsp, hoom⟩
    have hfr_in : ∀ a, (a - args.a0).toNat < bs.length →
        frame'.dataMem a = none ∧ frame'.codeMem a = none := by
      intro a hidx
      have hin : (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (bs[(a - args.a0).toNat]'hidx)))) := by
        simp only [LinuxMemFrag.fragPtsTo, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
      obtain ⟨hfr_d, _, _, hperm_rw⟩ := LinuxMem.dataCellRel_op_own_one_frame_none
        (m := m) (a := a) (b := bs[(a - args.a0).toNat]'hidx) (fc := frame'.dataMem a) fun c0 hc0 =>
          hd a c0 (by
            change (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs).dataMem a • frame'.dataMem a = some c0
            rw [hin]; exact hc0)
      have hfr_c : frame'.codeMem a = none := by
        cases hfc : frame'.codeMem a with
        | none => rfl
        | some agF =>
          have htot : (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙ frame').codeMem a = some agF := by
            change (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs).codeMem a ⊙ frame'.codeMem a = some agF
            change (none : Option CodeCellUR) ⊙ frame'.codeMem a = some agF
            rw [hfc]; rfl
          obtain ⟨_, _, hrx, _, _⟩ := hc a agF htot
          rw [hperm_rw] at hrx
          cases hrx
      exact ⟨hfr_d, hfr_c⟩
    have hcells_out : ∀ a, ¬ (a - args.a0).toNat < size → m'.cells a = m.cells a := by
      intro a hout
      have hlt : decide ((a - args.a0).toNat < size) = false := decide_eq_false hout
      dsimp only [m', Mem.setPermNonFrozen]
      rw [hlt]
      simp
    refine ⟨?_, ?_, ?_, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs,
      vaSlotsRelCore_mono_mem hvaS
        (fun _ hp0 => LinuxMem.setPermNonFrozen_perm_none_mono m args.a0 size Perm.rx hp0),
      hsa, hsas, hsm, hsp, hoom.1,
      fun p => mappedPageOptRel_mono_mapped (fun a hm => by
        dsimp only [m']; rw [LinuxMem.setPermNonFrozen_mapped]; exact hm) (hoom.2 p)⟩
    · -- dataMem
      intro a c hda
      have hda' : frame'.dataMem a = some c := by
        change (LinuxMemFrag.fragCodeAt args.a0 bs).dataMem a • frame'.dataMem a = some c at hda
        change (none : Option DataCellUR) • frame'.dataMem a = some c at hda
        exact hda
      have hout_bs : ¬ (a - args.a0).toNat < bs.length := by
        intro hin
        rw [(hfr_in a hin).1] at hda'
        cases hda'
      have hout : ¬ (a - args.a0).toNat < size := by omega
      have hpt0 : (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs).dataMem a = none := by
        simp only [LinuxMemFrag.fragPtsTo, hbs64, hout_bs, ↓reduceIte, ↓reduceDIte]
      have hdm : DataCellRel m a c := hd a c (by
        change (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs).dataMem a • frame'.dataMem a = some c
        rw [hpt0]; exact hda')
      have hco := hcells_out a hout
      have hp_eq : m'.perm a = m.perm a := by simp only [Mem.perm, hco]
      have hr_eq : m'.read8 a = m.read8 a := by simp only [Mem.read8, hco]
      have hlf_eq : m'.isLazyFree a = m.isLazyFree a := by simp only [Mem.isLazyFree, hco]
      rcases c with (⟨⟨_ | _ | _ | _⟩⟩ | _) | ⟨dq, ag⟩ | _
      · simpa [DataCellRel, hp_eq, hlf_eq] using hdm
      · simpa [DataCellRel, hp_eq, hlf_eq] using hdm
      · simpa [DataCellRel, hp_eq, hr_eq, hlf_eq] using hdm
      · simpa [DataCellRel, hp_eq] using hdm
      · exact hdm
      · rcases hdm with ⟨hdq, b, hag, hnlf, hrb, hpm⟩
        exact ⟨hdq, b, hag, by rw [hlf_eq]; exact hnlf, by rw [hr_eq]; exact hrb, by
          cases dq <;> simpa [hp_eq] using hpm⟩
      · exact hdm
    · -- codeMem
      intro a ag hca
      by_cases hin : (a - args.a0).toNat < bs.length
      · have hfc_none := (hfr_in a hin).2
        have hag_eq : ag = Iris.toAgree (DiscreteVal.mk (bs[(a - args.a0).toNat]'hin)) := by
          change (LinuxMemFrag.fragCodeAt args.a0 bs).codeMem a ⊙ frame'.codeMem a = some ag at hca
          rw [hfc_none] at hca
          simp only [LinuxMemFrag.fragCodeAt, hbs64, hin, ↓reduceIte, ↓reduceDIte] at hca
          have hca1 : some (Iris.toAgree (DiscreteVal.mk (bs[(a - args.a0).toNat]'hin))) = some ag := hca
          exact (Option.some.inj hca1).symm
        have ha_eq : a = args.a0 + BitVec.ofNat 64 (a - args.a0).toNat := by
          rw [BitVec.ofNat_toNat]
          bv_omega
        obtain ⟨hperm_rw, hnlf, hrb⟩ := hbytes (a - args.a0).toNat hin
        rw [← ha_eq] at hperm_rw hnlf hrb
        refine ⟨bs[(a - args.a0).toNat]'hin, hag_eq, ?_, ?_, ?_⟩
        · rw [LinuxMem.setPermNonFrozen_perm]
          have hin_sz : (a - args.a0).toNat < size := by omega
          simp only [hin_sz, hperm_rw, decide_true]
          rfl
        · rw [LinuxMem.setPermNonFrozen_isLazyFree]; exact hnlf
        · rw [LinuxMem.setPermNonFrozen_read8]; exact hrb
      · have hout : ¬ (a - args.a0).toNat < size := by omega
        have hco := hcells_out a hout
        have hc0 : (LinuxMemFrag.fragCodeAt args.a0 bs).codeMem a = none := by
          simp only [LinuxMemFrag.fragCodeAt, hbs64, hin, ↓reduceIte, ↓reduceDIte]
        have hfc_some : frame'.codeMem a = some ag := by
          change (LinuxMemFrag.fragCodeAt args.a0 bs).codeMem a ⊙ frame'.codeMem a = some ag at hca
          rw [hc0] at hca
          exact hca
        have htot : (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙ frame').codeMem a = some ag := by
          change (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs).codeMem a ⊙ frame'.codeMem a = some ag
          change (none : Option CodeCellUR) ⊙ frame'.codeMem a = some ag
          exact hfc_some
        obtain ⟨b, hag, hrx, hmr, hrb⟩ := hc a ag htot
        refine ⟨b, hag, ?_, ?_, ?_⟩
        · simp only [Mem.perm, hco]; exact hrx
        · simp only [Mem.isLazyFree, hco]; exact hmr
        · simp only [Mem.read8, hco]; exact hrb
    · -- anonMem
      intro a ag haa
      obtain ⟨hag, han, hns⟩ := ha a ag haa
      refine ⟨hag, fun hm' => ?_, hns⟩
      rw [LinuxMem.setPermNonFrozen_isAnon]
      apply han
      cases hp : m.perm a with
      | none =>
        have hnone := LinuxMem.setPermNonFrozen_perm_none_mono m args.a0 size Perm.rx hp
        rw [hnone] at hm'
        cases hm'
      | some _ => rfl

/-! ## 2. `munmap` (`AsmCore.execMunmap`) -/

/-- Lift an exclusive `fragDataExclCore inTag addr size` fragment (`fragPtsToUninit` when
    `inTag = false`, `fragProtNone` when `inTag = true`) into `RawMunmapRegionCore`. -/
theorem rawMunmapRegionCore_dataExcl (inTag : Bool) (addr : BitVec 64) (size : Nat)
    (hsize64 : size ≤ 2 ^ 64) :
    RawMunmapRegionCore (fragDataExclCore inTag addr size) addr size (if inTag then 0 else size) := by
  cases inTag with
  | false => exact RawMunmapRegionCore.uninit addr size hsize64
  | true => exact RawMunmapRegionCore.protNone addr size hsize64

private theorem execMunmap_eq_retVal {env : LinuxSyscallEnv} {args : SyscallArgs}
    {m : Memory} {os : LinuxOsState} {refund : Nat}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hall_nf : m.allPerm (fun p => !p.frozen) args.a0 (pageAlignUp args.a1.toNat) = true)
    (hcnt : m.countRw args.a0 (pageAlignUp args.a1.toNat) = refund) :
    let size := pageAlignUp args.a1.toNat
    AsmCore.execMunmap env.abi args m os =
      SyscallResult.retVal (m.unmapNonFrozen args.a0 size)
        (((os.setPhysMemAvail (os.physMemAvail + refund)).setVmAccounting
          (os.totalVm - m.countPerm (·.mapped) args.a0 size)
          (os.dataVm - m.countDataRw os.isStackByte args.a0 size)).clearStackRange args.a0 size) 0#64 := by
  unfold AsmCore.execMunmap
  dsimp only
  have huntag : env.abi.untagAddr args.a0 = args.a0 :=
    env.untag_of_le args.a0 (Nat.le_of_add_right_le hlim)
  have hpg_ok : (args.a0.toNat % PAGE_SIZE != 0) = false := by simp [hpg]
  have hlen_ne : (args.a1.toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  rw [huntag, env.vaLimit_eq]
  simp only [hpg_ok, hlen_ne, hlim, hall_nf, hcnt, decide_true, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- `munmap` over any owned `RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund`
    paired with exclusive page-unmap authority `fragMappedPageRange`:
    unmaps `[args.a0, args.a0 + size)`, drops `f` and `fragMappedPageRange`, refunds
    `fragPhysMem refund`, and returns `0`. -/
theorem linuxStep_munmap {env : LinuxSyscallEnv} {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE))
      onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPhysMem refund) := by
  let size := pageAlignUp args.a1.toNat
  have hlim48 := env.cfg.vaLimit_le
  have hnowrap : args.a0.toNat + size ≤ 2 ^ 64 := by omega
  have hsz_pg : size % PAGE_SIZE = 0 := pageAlignUp_mod args.a1.toNat
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  have hrel0 : LinuxMemRel env.cfg m os
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙ {}) := by
    simpa [LinuxMemFrag.op_empty] using hrel
  obtain ⟨_, _, hall_nf, _, hcnt, _, _, _, _, _⟩ :=
    linuxMemRel_unmapNonFrozen_region hpg hsz_pg hnowrap hreg hrel0
  rw [execMunmap_eq_retVal hpg hlen_pos hlim hall_nf hcnt]
  refine ⟨LinuxMem.unmapNonFrozen_keepsFrozen m args.a0 size,
    rfl, rfl, rfl,
    LinuxMem.unmapNonFrozen_userVaMapped hva args.a0 size,
    hsig,
    LinuxMemFrag.fragPhysMem refund,
    fun frame hfr => ?_, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hm1⟩ :=
    linuxMemRel_unmapNonFrozen_region hpg hsz_pg hnowrap hreg (by
      rwa [show f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙ frame =
        (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE)) ⊙ frame by ac_rfl])
  exact linuxMemRel_add_physBudget (n := refund) (linuxMemRel_clearStackRange (base := args.a0) (len := size) hm1)

private theorem linuxStep_munmap_vma_core {env : LinuxSyscallEnv} (g : VaGranularity) (slots : Nat)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund)
    (hredeem : ∀ {m m' : Memory} {va : VaAccount},
      VaSlotsRelCore env.cfg m
        ((LinuxMemFrag.fragVmaTokenAt g args.a0 (pageAlignUp args.a1.toNat)).os.vaSlots • va) →
      (∀ a : BitVec 64, (a - args.a0).toNat < pageAlignUp args.a1.toNat → m'.perm a = none) →
      (∀ a : BitVec 64, m.perm a = none → m'.perm a = none) →
      VaSlotsRelCore env.cfg m' ((LinuxMemFrag.fragVaSlotsAt g slots).os.vaSlots • va)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g slots) := by
  intro size
  have hlim48 := env.cfg.vaLimit_le
  have hnowrap : args.a0.toNat + size ≤ 2 ^ 64 := by omega
  have hsz_pg : size % PAGE_SIZE = 0 := pageAlignUp_mod args.a1.toNat
  refine LinuxSyscallStep.ofDetRunning fun m os hva hsig hrel => ?_
  obtain ⟨_, _, hall_nf, _, hcnt, _, _, _, _, _⟩ :=
    linuxMemRel_unmapNonFrozen_region hpg hsz_pg hnowrap hreg hrel
  rw [execMunmap_eq_retVal hpg hlen_pos hlim hall_nf hcnt]
  refine ⟨LinuxMem.unmapNonFrozen_keepsFrozen m args.a0 size,
    rfl, rfl, rfl,
    LinuxMem.unmapNonFrozen_userVaMapped hva args.a0 size,
    hsig,
    LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g slots,
    fun frame hfr => ?_, rfl, rfl⟩
  have hfr' : LinuxMemRel env.cfg m os
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        (LinuxMemFrag.fragVmaTokenAt g args.a0 size ⊙ frame)) := by
    rwa [show f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        (LinuxMemFrag.fragVmaTokenAt g args.a0 size ⊙ frame) =
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        LinuxMemFrag.fragVmaTokenAt g args.a0 size) ⊙ frame by ac_rfl]
  obtain ⟨_, _, _, _, _, _, hunmap_in, hunmap_mono, hvas0, hm1⟩ :=
    linuxMemRel_unmapNonFrozen_region hpg hsz_pg hnowrap hreg hfr'
  have hm1_base : LinuxMemRel env.cfg (m.unmapNonFrozen args.a0 size) os frame :=
    linuxMemRel_mono_right hm1
  have hvas_out : VaSlotsRelCore env.cfg (m.unmapNonFrozen args.a0 size)
      ((LinuxMemFrag.fragVaSlotsAt g slots).os.vaSlots • frame.os.vaSlots) :=
    hredeem hvas0 hunmap_in hunmap_mono
  have hm1_va := linuxMemRel_insert_vaSlots_at g slots hm1_base hvas_out
  have hm2 := linuxMemRel_add_physBudget (n := refund) (linuxMemRel_clearStackRange (base := args.a0) (len := size) hm1_va)
  rwa [show (LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g slots) ⊙ frame =
    LinuxMemFrag.fragPhysMem refund ⊙ (LinuxMemFrag.fragVaSlotsAt g slots ⊙ frame) by ac_rfl]

/-- `munmap` over an owned `RawMunmapRegionCore f args.a0 size refund` paired with its exclusive
    page-unmap authority and redeemable `fragVmaTokenAt g args.a0 size`: unmaps
    `[args.a0, args.a0 + size)`, refunds both `fragPhysMem refund` and `fragVaSlotsAt g 2`,
    and returns `0`. -/
theorem linuxStep_munmap_vma_at {env : LinuxSyscallEnv} (g : VaGranularity)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g 2) :=
  linuxStep_munmap_vma_core g 2 hpg hlen_pos hlim hreg fun hvas0 hunmap_in hunmap_mono =>
    vaSlotsRelCore_redeem_vmaToken_at g hvas0 (pageAlignUp_pos hlen_pos) hunmap_in hunmap_mono

/-- `munmap` over an owned `RawMunmapRegionCore f args.a0 size refund` paired with its exclusive
    page-unmap authority and redeemable `fragVmaTokenAt g args.a0 size`: unmaps
    `[args.a0, args.a0 + size)`, refunds both `fragPhysMem refund` and exact
    `fragVaSlotsAt g (vmaTokenSlotCost g size)`, and returns `0`. -/
theorem linuxStep_munmap_vma_exact_at {env : LinuxSyscallEnv} (g : VaGranularity)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          LinuxMemFrag.fragVaSlotsAt g (vmaTokenSlotCost g size)) :=
  linuxStep_munmap_vma_core g (vmaTokenSlotCost g (pageAlignUp args.a1.toNat))
    hpg hlen_pos hlim hreg fun hvas0 hunmap_in hunmap_mono =>
      vaSlotsRelCore_redeem_vmaToken_exact_at g hvas0 (pageAlignUp_pos hlen_pos) hunmap_in hunmap_mono

/-- `.gib64` specialization of `linuxStep_munmap_vma_at`. -/
theorem linuxStep_munmap_vma {env : LinuxSyscallEnv}
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        LinuxMemFrag.fragVmaToken args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlots 2) :=
  linuxStep_munmap_vma_at .gib64 hpg hlen_pos hlim hreg

/-- Unified `munmap` over any `RawMunmapRegionCore`, optionally redeeming `fragVmaTokenAt g` into
    `fragVaSlotsAt g 2` when `withVma = true`. -/
theorem linuxStep_munmap_region_gen {env : LinuxSyscallEnv} (g : VaGranularity) (withVma : Bool)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 size else {})) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          (if withVma then LinuxMemFrag.fragVaSlotsAt g 2 else {})) := by
  cases withVma with
  | false =>
    simpa [LinuxMemFrag.op_empty] using
      linuxStep_munmap (env := env) (onExit := onExit) (onOom := onOom) hpg hlen_pos hlim hreg
  | true =>
    exact linuxStep_munmap_vma_at g hpg hlen_pos hlim hreg

/-- `munmap` over an exclusive data range (`fragPtsToUninit` when `inTag = false`, refunding
    `size`, or `fragProtNone` when `inTag = true`, refunding `0`), optionally redeeming
    `fragVmaTokenAt g` into `fragVaSlotsAt g 2`. -/
theorem linuxStep_munmap_excl_gen {env : LinuxSyscallEnv} (g : VaGranularity) (inTag withVma : Bool)
    {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    let refund := if inTag then 0 else size
    LinuxSyscallStep env (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (fragDataExclCore inTag args.a0 size ⊙
        LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 size else {})) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          (if withVma then LinuxMemFrag.fragVaSlotsAt g 2 else {})) := by
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : pageAlignUp args.a1.toNat ≤ 2 ^ 64 := by omega
  exact linuxStep_munmap_region_gen g withVma hpg hlen_pos hlim
    (rawMunmapRegionCore_dataExcl inTag args.a0 (pageAlignUp args.a1.toNat) hsize64)

/-! ## 3. OOM-Mode-Parameterized `LinuxSyscallStepOom` Rules (`mprotect` & `munmap`) -/

private theorem vaAccount_empty_op_prot (x : VaAccount) : ({} : VaAccount) ⊙ x = x :=
  Iris.UORA.unit_left_id

private theorem physOomMono_execMprotectMapped (prot : BitVec 64) (m : Memory) (os : LinuxOsState)
    (addr : BitVec 64) (span : Nat) (retCode : BitVec 64) {big : Nat} (hle : os.physMemAvail ≤ big) :
    let r1 := AsmCore.execMprotectMapped prot m os addr span retCode
    let r2 := AsmCore.execMprotectMapped prot m (os.setPhysMemAvail big) addr span retCode
    (KeepsFrozen m r1.mem ∧ r1.status = .OutOfMemory ∧ r1.mem = m) ∨
      SyscallResultEqModPhys r1 r2 := by
  dsimp only [AsmCore.execMprotectMapped]
  have hrda : ∀ n, (os.setPhysMemAvail big).rlimitDataExceeded n = os.rlimitDataExceeded n := fun _ => rfl
  have hist : (os.setPhysMemAvail big).isStackByte = os.isStackByte := rfl
  have hpa : (os.setPhysMemAvail big).physMemAvail = big := rfl
  by_cases h6 : (prot == MMAP_PROT_RX) = true
  · simp only [h6, ↓reduceIte]
    split
    · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · split
      · split <;> exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [h6, Bool.false_eq_true, ↓reduceIte]
    by_cases h6r : (prot == MMAP_PROT_READ) = true
    · simp only [h6r, ↓reduceIte]
      split
      · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · split
        · split <;> exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [h6r, Bool.false_eq_true, ↓reduceIte]
      by_cases h7 : (!m.allPerm (fun p => !p.frozen) addr span) = true
      · simp only [h7, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [h7, Bool.false_eq_true, ↓reduceIte]
        by_cases h9 : (prot == MMAP_PROT_NONE) = true
        · simp only [h9, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [h9, Bool.false_eq_true, ↓reduceIte]
          let dg := m.countDataMapped os.isStackByte addr span - m.countDataRw os.isStackByte addr span
          by_cases hrl : (decide (dg > 0) && os.rlimitDataExceeded dg) = true
          · simp only [hist, hrda, dg, hrl, ↓reduceIte]
            split <;> exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp only [hist, hrda, dg, hrl, Bool.false_eq_true, ↓reduceIte]
            by_cases hphys : span - m.countRw addr span ≤ os.physMemAvail
            · have hphys_big : span - m.countRw addr span ≤ big := Nat.le_trans hphys hle
              simp only [hpa, decide_eq_true hphys, decide_eq_true hphys_big,
                Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            · simp only [decide_eq_false hphys, Bool.not_false, ↓reduceIte]
              exact Or.inl ⟨keepsFrozen_refl m, rfl, rfl⟩

/-- `AsmCore.execMprotect` is monotonic under increasing `os.physMemAvail`. -/
theorem physOomMono_execMprotect (abi : SyscallAbi) (args : SyscallArgs) :
    PhysOomMono abi (SyscallHandlerRel.ofFn AsmCore.execMprotect) args := by
  refine PhysOomMono.ofDet fun m os big hle => ?_
  unfold AsmCore.execMprotect
  have hts : ∀ base len, (os.setPhysMemAvail big).touchesUnfaultedStack m base len =
      os.touchesUnfaultedStack m base len := fun _ _ => rfl
  by_cases h1 : (args.a2 != MMAP_PROT_NONE && args.a2 != MMAP_PROT_READ &&
      args.a2 != MMAP_PROT_RW && args.a2 != MMAP_PROT_RX) = true
  · simp only [h1, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((abi.untagAddr args.a0).toNat % PAGE_SIZE != 0) = true
    · simp only [h2, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (args.a1.toNat == 0) = true
      · simp only [h3, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (!decide (args.a1.toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
            !decide ((abi.untagAddr args.a0).toNat + pageAlignUp args.a1.toNat < 2 ^ 64)) = true
        · simp only [h4, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : (!decide ((abi.untagAddr args.a0).toNat + pageAlignUp args.a1.toNat ≤ abi.userVaLimit.toNat)) = true
          · simp only [h5, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h5s : os.touchesUnfaultedStack m (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) = true
            · simp only [hts, h5s, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            · simp only [hts, h5s, Bool.false_eq_true, ↓reduceIte]
              by_cases hmap : m.allPerm (·.mapped) (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) = true
              · simp only [hmap, ↓reduceIte]
                exact physOomMono_execMprotectMapped args.a2 m os (abi.untagAddr args.a0)
                  (pageAlignUp args.a1.toNat) 0#64 hle
              · simp only [hmap, Bool.false_eq_true, ↓reduceIte]
                by_cases hcm : m.canMap (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat) = true
                · simp only [hcm, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                · simp only [hcm, Bool.false_eq_true, ↓reduceIte]
                  split
                  · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                  · split
                    · exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                    · exact physOomMono_execMprotectMapped args.a2 m os (abi.untagAddr args.a0)
                        (mappedPagePrefix m (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat)) (-ENOMEM) hle

/-- `AsmCore.execMunmap` is monotonic under increasing `os.physMemAvail`. -/
theorem physOomMono_execMunmap (abi : SyscallAbi) (args : SyscallArgs) :
    PhysOomMono abi (SyscallHandlerRel.ofFn AsmCore.execMunmap) args := by
  refine PhysOomMono.ofDet fun m os big _ => ?_
  unfold AsmCore.execMunmap
  dsimp only
  by_cases h1 : ((abi.untagAddr args.a0).toNat % PAGE_SIZE != 0 || args.a1.toNat == 0 ||
      !decide ((abi.untagAddr args.a0).toNat + pageAlignUp args.a1.toNat ≤ abi.userVaLimit.toNat)) = true
  · simp only [h1, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!m.allPerm (fun p => !p.frozen) (abi.untagAddr args.a0) (pageAlignUp args.a1.toNat)) = true
    · simp only [h2, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem execMprotectMapped_perm_none_mono (prot : BitVec 64)
    (m : Memory) (os : LinuxOsState) (addr : BitVec 64) (span : Nat) (retCode : BitVec 64)
    {a : BitVec 64} (ha : m.perm a = none) :
    (AsmCore.execMprotectMapped prot m os addr span retCode).mem.perm a = none := by
  unfold AsmCore.execMprotectMapped; dsimp only
  repeat (first
    | exact ha
    | exact LinuxMem.setPermNonFrozen_perm_none_mono m _ _ _ ha
    | split)

private theorem execMprotect_perm_none_mono (abi : SyscallAbi) (args : SyscallArgs)
    (m : Memory) (os : LinuxOsState) {a : BitVec 64} (ha : m.perm a = none) :
    (AsmCore.execMprotect abi args m os).mem.perm a = none := by
  unfold AsmCore.execMprotect; dsimp only
  repeat (first
    | exact ha
    | exact execMprotectMapped_perm_none_mono _ m os _ _ _ ha
    | split)

private theorem execMunmap_perm_none_mono (abi : SyscallAbi) (args : SyscallArgs)
    (m : Memory) (os : LinuxOsState) {a : BitVec 64} (ha : m.perm a = none) :
    (AsmCore.execMunmap abi args m os).mem.perm a = none := by
  unfold AsmCore.execMunmap
  dsimp only
  split
  · exact ha
  · split
    · exact ha
    · exact LinuxMem.unmapNonFrozen_perm_none_mono m _ _ ha

/-- OOM-mode `mprotect` with `len = 0` (untagged address). -/
theorem linuxStep_mprotect_zero_untagged_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE ∨ args.a2 = MMAP_PROT_RW ∨ args.a2 = MMAP_PROT_RX)
    (hpg : (env.abi.untagAddr args.a0).toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) :=
  (linuxStep_mprotect_zero_untagged hprot hpg hlen0).to_oom_of_det_perm_mono rfl rfl rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]) (fun _ _ ⟨_, hf⟩ => by rw [hf])
    fun m os _ _ _ _ ha => execMprotect_perm_none_mono env.abi args m os ha

/-- OOM-mode `mprotect` with `len = 0`. -/
theorem linuxStep_mprotect_zero_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE ∨ args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen0 : args.a1 = 0#64)
    (hlim : args.a0.toNat ≤ env.cfg.vaLimit) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      {} onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = {}) :=
  linuxStep_mprotect_zero_untagged_oom
    (hprot.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (by rw [env.untag_of_le args.a0 hlim]; exact hpg)
    hlen0

/-- OOM-mode `mprotect` setting `PROT_NONE` on `fragPtsToUninit ⊙ fragAnonRange`. -/
theorem linuxStep_mprotect_uninit_to_protNone_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_NONE)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧
        fPost = LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) :=
  (linuxStep_mprotect_uninit_to_protNone hprot hpg hlen_pos hlim).to_oom_of_det_perm_mono
    rfl (by change ({} : VaAccount) ⊙ ({} : VaAccount) = {}; exact vaAccount_empty_op_prot _) rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; change ({} : VaAccount) ⊙ ({} : VaAccount) = {}; exact vaAccount_empty_op_prot _)
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ ha => execMprotect_perm_none_mono env.abi args m os ha

/-- OOM-mode `mprotect` setting `PROT_READ | PROT_WRITE` on `fragProtNone` (may OOM when
    `allowOom = true` and `os.physMemAvail < size`). -/
theorem linuxStep_mprotect_protNone_to_uninit_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragProtNone args.a0 size ⊙ LinuxMemFrag.fragPhysMem size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPtsToUninit args.a0 size) :=
  (linuxStep_mprotect_protNone_to_uninit hprot hpg hlen_pos hlim).to_oom_of_phys_perm_mono
    (physOomMono_execMprotect env.abi args)
    (by change ({} : VaAccount) ⊙ ({} : VaAccount) = {}; exact vaAccount_empty_op_prot _) rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ hP => ⟨hP, fun _ ha => execMprotect_perm_none_mono env.abi args m os ha⟩

/-- OOM-mode `mprotect` upgrading zero-filled `fragProtNoneZero` to zero-filled RW bytes
    `fragPtsTo args.a0 (.own 1) (List.replicate size 0#8)`. -/
theorem linuxStep_mprotect_protNoneZero_to_zero_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragProtNoneZero args.a0 size ⊙ LinuxMemFrag.fragPhysMem size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsTo args.a0 (.own 1) (List.replicate size 0#8)) :=
  (linuxStep_mprotect_protNoneZero_to_zero hprot hpg hlen_pos hlim).to_oom_of_phys_perm_mono
    (physOomMono_execMprotect env.abi args)
    (by change ({} : VaAccount) ⊙ ({} : VaAccount) = {}; exact vaAccount_empty_op_prot _) rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ hP => ⟨hP, fun _ ha => execMprotect_perm_none_mono env.abi args m os ha⟩

/-- OOM-mode idempotent `mprotect` setting `PROT_READ | PROT_WRITE` on
    `fragPtsToUninit ⊙ fragAnonRange`. -/
theorem linuxStep_mprotect_uninit_to_uninit_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RW)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) onExit onOom
      (fun ret fPost => ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPtsToUninit args.a0 size ⊙ LinuxMemFrag.fragAnonRange args.a0 size) :=
  (linuxStep_mprotect_uninit_to_uninit hprot hpg hlen_pos hlim).to_oom_of_det_perm_mono
    rfl (by change ({} : VaAccount) ⊙ ({} : VaAccount) = {}; exact vaAccount_empty_op_prot _) rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; change ({} : VaAccount) ⊙ ({} : VaAccount) = {}; exact vaAccount_empty_op_prot _)
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ ha => execMprotect_perm_none_mono env.abi args m os ha

/-- OOM-mode idempotent `mprotect` with `PROT_READ | PROT_EXEC` on `fragCodeAt`. -/
theorem linuxStep_mprotect_rx_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RX)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_len : bs.length = pageAlignUp args.a1.toNat) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragCodeAt args.a0 bs) onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragCodeAt args.a0 bs) :=
  (linuxStep_mprotect_rx hprot hpg hlim hbs_len).to_oom_of_det_perm_mono rfl rfl rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ ha => execMprotect_perm_none_mono env.abi args m os ha

/-- OOM-mode one-way W^X `mprotect` with `PROT_READ | PROT_EXEC` transitioning
    `fragPtsTo args.a0 (.own 1) bs ⊙ fragAnonRange args.a0 bs.length` into persistent
    `fragCodeAt args.a0 bs ⊙ fragAnonRange args.a0 bs.length`. -/
theorem linuxStep_mprotect_rw_to_rx_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {bs : List (BitVec 8)}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hprot : args.a2 = MMAP_PROT_RX)
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hbs_len : bs.length = pageAlignUp args.a1.toNat) :
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMprotect) args
      (LinuxMemFrag.fragPtsTo args.a0 (.own 1) bs ⊙ LinuxMemFrag.fragAnonRange args.a0 bs.length) onExit onOom
      (fun ret fPost => ret = 0#64 ∧
        fPost = LinuxMemFrag.fragCodeAt args.a0 bs ⊙ LinuxMemFrag.fragAnonRange args.a0 bs.length) :=
  (linuxStep_mprotect_rw_to_rx hprot hpg hlim hbs_len).to_oom_of_det_perm_mono
    rfl (by change ({} : VaAccount) ⊙ ({} : VaAccount) = {}; exact vaAccount_empty_op_prot _) rfl
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; change ({} : VaAccount) ⊙ ({} : VaAccount) = {}; exact vaAccount_empty_op_prot _)
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ ha => execMprotect_perm_none_mono env.abi args m os ha

/-- OOM-mode `munmap` over any owned `RawMunmapRegionCore` paired with `fragMappedPageRange`. -/
theorem linuxStep_munmap_oom {env : LinuxSyscallEnv} {allowOom : Bool} {args : SyscallArgs}
    {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE))
      onExit onOom
      (fun ret fPost => ret = 0#64 ∧ fPost = LinuxMemFrag.fragPhysMem refund) := by
  have hfos := rawMunmapRegionCore_os hreg
  exact (linuxStep_munmap hpg hlen_pos hlim hreg).to_oom_of_det_perm_mono
    (by change f.os.physBudget ⊙ ⟨0⟩ = ⟨0⟩; rw [hfos]; rfl)
    (by change f.os.vaSlots ⊙ {} = {}; rw [hfos]; exact vaAccount_empty_op_prot _)
    (by change f.os.oomMode ⊙ none = none; rw [hfos]; rfl)
    (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl) (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
    fun m os _ _ _ _ ha => execMunmap_perm_none_mono env.abi args m os ha

private theorem vmaTokenPool_not_empty {addr : BitVec 64} {size : Nat} (hpos : 0 < size) :
    ¬ VaPool.Empty { tokens := fun a sz => if (size != 0) && (a == addr && sz == size) then 1 else 0 } := by
  intro h
  have ht := h.2 addr size
  have hne : (size != 0) = true := bne_iff_ne.mpr (by omega)
  simp only [hne, beq_self_eq_true, Bool.and_self, ↓reduceIte] at ht
  omega

private theorem linuxStep_munmap_vma_core_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    (g : VaGranularity) (slots : Nat)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund)
    (hredeem : ∀ {m m' : Memory} {va : VaAccount},
      VaSlotsRelCore env.cfg m
        ((LinuxMemFrag.fragVmaTokenAt g args.a0 (pageAlignUp args.a1.toNat)).os.vaSlots • va) →
      (∀ a : BitVec 64, (a - args.a0).toNat < pageAlignUp args.a1.toNat → m'.perm a = none) →
      (∀ a : BitVec 64, m.perm a = none → m'.perm a = none) →
      VaSlotsRelCore env.cfg m' ((LinuxMemFrag.fragVaSlotsAt g slots).os.vaSlots • va)) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g slots) := by
  intro size
  have hfos := rawMunmapRegionCore_os hreg
  have hsize_pos : 0 < size := pageAlignUp_pos hlen_pos
  have hlim48 := env.cfg.vaLimit_le
  have hnowrap : args.a0.toNat + size ≤ 2 ^ 64 := by omega
  have hsz_pg : size % PAGE_SIZE = 0 := pageAlignUp_mod args.a1.toNat
  let fMp := LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE)
  cases allowOom with
  | false => exact (linuxStep_munmap_vma_core g slots hpg hlen_pos hlim hreg hredeem).toOomFalse
  | true =>
    by_cases hg : g = .gib64
    · subst hg
      refine LinuxSyscallStepOom.ofDetRunning fun m os hva hsig hrel => ?_
      have hrel0 : LinuxMemRel env.cfg m os (f ⊙ fMp ⊙ {}) := by
        have hs := linuxMemRelOom_stripOom hrel
        have hfs : f.stripOom = f := by
          apply LinuxMemFrag.ext <;> first | rfl | (rw [LinuxMemFrag.stripOom, hfos])
        have hfmps : fMp.stripOom = fMp := rfl
        have hts : (LinuxMemFrag.fragVmaTokenAt .gib64 args.a0 size).stripOom = {} := rfl
        rw [LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op, hfs, hfmps, hts] at hs
        exact hs
      obtain ⟨_, _, hall_nf, _, hcnt, _, _, _, _, _⟩ :=
        linuxMemRel_unmapNonFrozen_region hpg hsz_pg hnowrap hreg hrel0
      rw [execMunmap_eq_retVal hpg hlen_pos hlim hall_nf hcnt]
      refine ⟨LinuxMem.unmapNonFrozen_keepsFrozen m args.a0 size,
        rfl, rfl, rfl,
        LinuxMem.unmapNonFrozen_userVaMapped hva args.a0 size,
        hsig,
        LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 slots,
        fun frame hfr => ?_, rfl, rfl⟩
      let pTok : VaPool :=
        { tokens := fun a sz => if (size != 0) && (a == args.a0 && sz == size) then 1 else 0 }
      have hpre_va : (f ⊙ fMp ⊙ LinuxMemFrag.fragVmaTokenAt .gib64 args.a0 size).os.vaSlots =
          VaAccount.ofPool .gib64 pTok := by
        change f.os.vaSlots ⊙ (({} : VaAccount) ⊙ VaAccount.ofPool .gib64 pTok) = _
        rw [hfos, vaAccount_empty_op_prot]; exact vaAccount_empty_op_prot _
      have hpost_va : (LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 slots).os.vaSlots =
          VaAccount.ofPool .gib64 { val := slots } := by
        change ({} : VaAccount) ⊙ VaAccount.ofPool .gib64 { val := slots } = _
        exact vaAccount_empty_op_prot _
      refine linuxMemRelOom_true_of_gib64_strip_upd (p1 := pTok) (p2 := { val := slots })
        hpre_va (vmaTokenPool_not_empty hsize_pos) hpost_va (Or.inl rfl) (fun hin => ?_) hfr
      have hfs : f.stripOom = f := by
        apply LinuxMemFrag.ext <;> first | rfl | (rw [LinuxMemFrag.stripOom, hfos])
      have hfmps : fMp.stripOom = fMp := rfl
      have hpre_strip : (f ⊙ fMp ⊙ LinuxMemFrag.fragVmaTokenAt .gib64 args.a0 size).stripOom = f ⊙ fMp := by
        rw [LinuxMemFrag.stripOom_op, LinuxMemFrag.stripOom_op, hfs, hfmps]
        have ht : (LinuxMemFrag.fragVmaTokenAt .gib64 args.a0 size).stripOom = {} := rfl
        rw [ht, LinuxMemFrag.op_empty]
      have hpost_strip : (LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt .gib64 slots).stripOom = {} := by
        rw [LinuxMemFrag.stripOom_op]; exact LinuxMemFrag.empty_op {}
      rw [hpre_strip] at hin
      rw [hpost_strip, LinuxMemFrag.empty_op]
      obtain ⟨_, _, _, _, _, _, _, _, _, hm1⟩ :=
        linuxMemRel_unmapNonFrozen_region hpg hsz_pg hnowrap hreg (by
          rwa [show f ⊙ fMp ⊙ frame.stripOom = (f ⊙ fMp) ⊙ frame.stripOom by ac_rfl])
      rcases linuxMemRel_clearStackRange (base := args.a0) (len := size) hm1 with
        ⟨hd, hc, ha, hbrk', _, hfds, hfdc, hsi, hso, hse, hfs', hva',
         hsa, hsas, hsm, hsp, hoom', hmp'⟩
      exact ⟨hd, hc, ha, hbrk', Nat.zero_le _, hfds, hfdc, hsi, hso, hse, hfs', hva',
        hsa, hsas, hsm, hsp, hoom', hmp'⟩
    · refine (linuxStep_munmap_vma_core g slots hpg hlen_pos hlim hreg hredeem).to_oom_of_phys_non_gib64
        (physOomMono_execMunmap env.abi args) ?_
        (by change f.os.oomMode ⊙ (none ⊙ none) = none; rw [hfos]; rfl)
        (fun _ _ ⟨_, hf⟩ => by rw [hf]; rfl)
      refine Or.inr ⟨g, hg, ?_⟩
      let pTok : VaPool :=
        { tokens := fun a sz => if (size != 0) && (a == args.a0 && sz == size) then 1 else 0 }
      change ¬ VaPool.Empty ((f.os.vaSlots ⊙ (({} : VaAccount) ⊙ VaAccount.ofPool g pTok)).pool g)
      rw [hfos, show ({} : LinuxUR).vaSlots = {} from rfl, vaAccount_empty_op_prot,
        vaAccount_empty_op_prot, VaAccount.pool_ofPool_self]
      exact vmaTokenPool_not_empty hsize_pos

theorem linuxStep_munmap_vma_at_oom {env : LinuxSyscallEnv} {allowOom : Bool} (g : VaGranularity)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlotsAt g 2) :=
  linuxStep_munmap_vma_core_oom g 2 hpg hlen_pos hlim hreg fun hvas0 hunmap_in hunmap_mono =>
    vaSlotsRelCore_redeem_vmaToken_at g hvas0 (pageAlignUp_pos hlen_pos) hunmap_in hunmap_mono

theorem linuxStep_munmap_vma_exact_at_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    (g : VaGranularity) {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        LinuxMemFrag.fragVmaTokenAt g args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          LinuxMemFrag.fragVaSlotsAt g (vmaTokenSlotCost g size)) :=
  linuxStep_munmap_vma_core_oom g (vmaTokenSlotCost g (pageAlignUp args.a1.toNat))
    hpg hlen_pos hlim hreg fun hvas0 hunmap_in hunmap_mono =>
      vaSlotsRelCore_redeem_vmaToken_exact_at g hvas0 (pageAlignUp_pos hlen_pos) hunmap_in hunmap_mono

theorem linuxStep_munmap_vma_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        LinuxMemFrag.fragVmaToken args.a0 size) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙ LinuxMemFrag.fragVaSlots 2) :=
  linuxStep_munmap_vma_at_oom .gib64 hpg hlen_pos hlim hreg

theorem linuxStep_munmap_region_gen_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    (g : VaGranularity) (withVma : Bool)
    {args : SyscallArgs} {f : LinuxMemFrag} {refund : Nat}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit)
    (hreg : RawMunmapRegionCore f args.a0 (pageAlignUp args.a1.toNat) refund) :
    let size := pageAlignUp args.a1.toNat
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (f ⊙ LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 size else {})) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          (if withVma then LinuxMemFrag.fragVaSlotsAt g 2 else {})) := by
  cases withVma with
  | false =>
    simpa [LinuxMemFrag.op_empty] using
      linuxStep_munmap_oom (env := env) (allowOom := allowOom)
        (onExit := onExit) (onOom := onOom) hpg hlen_pos hlim hreg
  | true =>
    exact linuxStep_munmap_vma_at_oom g hpg hlen_pos hlim hreg

theorem linuxStep_munmap_excl_gen_oom {env : LinuxSyscallEnv} {allowOom : Bool}
    (g : VaGranularity) (inTag withVma : Bool) {args : SyscallArgs}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    (hpg : args.a0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < args.a1.toNat)
    (hlim : args.a0.toNat + pageAlignUp args.a1.toNat ≤ env.cfg.vaLimit) :
    let size := pageAlignUp args.a1.toNat
    let refund := if inTag then 0 else size
    LinuxSyscallStepOom env allowOom (SyscallHandlerRel.ofFn AsmCore.execMunmap) args
      (fragDataExclCore inTag args.a0 size ⊙
        LinuxMemFrag.fragMappedPageRange (args.a0.toNat / PAGE_SIZE) (size / PAGE_SIZE) ⊙
        (if withVma then LinuxMemFrag.fragVmaTokenAt g args.a0 size else {})) onExit onOom
      (fun ret fPost =>
        ret = 0#64 ∧
        fPost = LinuxMemFrag.fragPhysMem refund ⊙
          (if withVma then LinuxMemFrag.fragVaSlotsAt g 2 else {})) := by
  have hlim48 := env.cfg.vaLimit_le
  have hsize64 : pageAlignUp args.a1.toNat ≤ 2 ^ 64 := by omega
  exact linuxStep_munmap_region_gen_oom g withVma hpg hlen_pos hlim
    (rawMunmapRegionCore_dataExcl inTag args.a0 (pageAlignUp args.a1.toNat) hsize64)

end AtomSep
