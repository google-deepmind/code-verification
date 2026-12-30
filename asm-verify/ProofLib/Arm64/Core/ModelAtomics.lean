/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ModelSyscallsPpoll
import ProofLib.Arm64.Core.Model

/-!
# Raw Atomic & Exclusive Instruction Step Soundness (`ProofLib.Core.ModelAtomics`)

- **Layer / Role**: Internal model helper (`ProofLib:Model`, `private` to `ProofLib/Logic/Core.lean`).
- **Purpose**: Proves `RawStepAt4` transition contracts for:
  1. Deterministic atomic read-modify-write instructions (`CAS*`, `SWP*`, `LD<op>*`, `ST<op>*`)
     via `step_mem_rmw_ptsTo_raw`, and
  2. Load/store-exclusive `STXR*` / `STLXR*` via `step_stxr_uninit_raw` and `step_stxr_ptsTo_raw`,
     splitting on `s.exclWillFail` with persistent failure fuel `fragExclFuel k`.
-/

set_option autoImplicit false

@[expose] public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

private theorem cmra_swap12 {α : Type _} [Iris.CMRA α] (a b c : α) :
    a • (b • c) = b • (a • c) := by
  rw [Iris.ORA.assoc, Iris.ORA.comm (x := a) (y := b), ← Iris.ORA.assoc]

private theorem cmra_pull2_of3_frame {α : Type _} [Iris.CMRA α] (a b c d : α) :
    (a • (b • c)) • d = b • (a • (c • d)) := by
  rw [cmra_swap12 a b c, ← Iris.ORA.assoc, ← Iris.ORA.assoc]

private theorem cmra_push1_to2_frame {α : Type _} [Iris.CMRA α] (a b c d : α) :
    b • (a • (c • d)) = a • ((b • c) • d) := by
  rw [cmra_swap12 b a (c • d), Iris.ORA.assoc (x := b) (y := c) (z := d)]

private theorem cmra_pair13_frame {α : Type _} [Iris.CMRA α] (a b c d : α) :
    (a • (b • c)) • d = (a • c) • (b • d) := by
  rw [Iris.ORA.comm (x := b) (y := c), Iris.ORA.assoc (x := a) (y := c) (z := b),
      ← Iris.ORA.assoc (x := a • c) (y := b) (z := d)]

private theorem state_writeReg32_status (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).status = s.status := by cases r <;> rfl

private theorem state_writeReg32_pc (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).pc = s.pc := by cases r <;> rfl

private theorem state_writeReg32_mem (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).mem = s.mem := by cases r <;> rfl

private theorem state_writeReg32_tpidr (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).tpidrEl0 = s.tpidrEl0 := by cases r <;> rfl

private theorem state_writeReg32_brkStart (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).brkStart = s.brkStart := by cases r <;> rfl

private theorem state_writeReg32_brk (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).brk = s.brk := by cases r <;> rfl

private theorem state_writeReg32_phys (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).physMemAvail = s.physMemAvail := by cases r <;> rfl

private theorem state_writeReg32_fs (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).fs = s.fs := by cases r <;> rfl

private theorem state_writeReg32_trace (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).trace = s.trace := by cases r <;> rfl

private theorem state_writeReg32_sa (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).sigActions = s.sigActions := by cases r <;> rfl

private theorem state_writeReg32_sas (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).sigAltStack = s.sigAltStack := by cases r <;> rfl

private theorem state_writeReg32_sm (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).sigMask = s.sigMask := by cases r <;> rfl

private theorem state_writeReg32_sp (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).sigPending = s.sigPending := by cases r <;> rfl

private theorem state_writeReg32_excl (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).exclFails = s.exclFails := by cases r <;> rfl

private theorem state_writeReg32_icache (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).icache = s.icache := by cases r <;> rfl

private theorem not_stx_of_exclFails_preserved {inst : Instr} {s : State}
    (h : ∀ mon : Option ExclMonitor,
      (execInstPure inst { s with exclFails := [true], exclMon := mon }).status = .Running ∧
      (execInstPure inst { s with exclFails := [true], exclMon := mon }).exclFails = [true]) :
    (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
    (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) := by
  constructor
  · intro sz rel rs rn rt heq
    subst heq
    let ea := s.untagDataAddr (s.readReg64 rn)
    let s1 : State := { s with exclFails := [true], exclMon := some ⟨ea, sz.bytes⟩ }
    obtain ⟨hrun, hexcl⟩ := h (some ⟨ea, sz.bytes⟩)
    change (execInstPure (.stxr sz rel rs rn rt) s1).status = .Running at hrun
    change (execInstPure (.stxr sz rel rs rn rt) s1).exclFails = [true] at hexcl
    dsimp only [execInstPure] at hrun hexcl
    by_cases h1 : (!checkRegSPAligned s1 rn) = true
    · simp only [h1, ↓reduceIte] at hrun; cases hrun
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
      by_cases h2 : (!sz.isAligned (s1.untagDataAddr (s1.readReg64 rn))) = true
      · simp only [h2, ↓reduceIte] at hrun; cases hrun
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
        by_cases h3 : (!s1.mem.canWrite (s1.untagDataAddr (s1.readReg64 rn)) sz.bytes) = true
        · simp only [h3, ↓reduceIte] at hrun; cases hrun
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
          have hea1 : s1.untagDataAddr (s1.readReg64 rn) = ea := rfl
          have hwf : s1.exclWillFail = true := rfl
          simp only [s1, hea1, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hwf] at hexcl
          have he : (((s1.stepExclOracle.clearExclMon).writeReg .W32 rs 1#64).advancePC).exclFails = [] := by
            cases rs <;> rfl
          rw [he] at hexcl; cases hexcl
  · intro sz rel rs rn rt rt2 heq
    subst heq
    let ea := s.untagDataAddr (s.readReg64 rn)
    let s1 : State := { s with exclFails := [true], exclMon := some ⟨ea, 2 * sz.bytes⟩ }
    obtain ⟨hrun, hexcl⟩ := h (some ⟨ea, 2 * sz.bytes⟩)
    change (execInstPure (.stxp sz rel rs rn rt rt2) s1).status = .Running at hrun
    change (execInstPure (.stxp sz rel rs rn rt rt2) s1).exclFails = [true] at hexcl
    dsimp only [execInstPure] at hrun hexcl
    by_cases h1 : (!checkRegSPAligned s1 rn) = true
    · simp only [h1, ↓reduceIte] at hrun; cases hrun
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
      by_cases h2 : ((s1.untagDataAddr (s1.readReg64 rn) &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = true
      · simp only [h2, ↓reduceIte] at hrun; cases hrun
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
        by_cases h3 : (!s1.mem.canWrite (s1.untagDataAddr (s1.readReg64 rn)) (2 * sz.bytes)) = true
        · simp only [h3, ↓reduceIte] at hrun; cases hrun
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hrun hexcl
          have hea1 : s1.untagDataAddr (s1.readReg64 rn) = ea := rfl
          have hwf : s1.exclWillFail = true := rfl
          simp only [s1, hea1, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hwf] at hexcl
          have he : (((s1.stepExclOracle.clearExclMon).writeReg .W32 rs 1#64).advancePC).exclFails = [] := by
            cases rs <;> rfl
          rw [he] at hexcl; cases hexcl

private theorem hwMonRel_upd_any_to_none {s s' : State} {b b' bf : MachineFrag}
    {a0 : Option (BitVec 64 × Nat)}
    (hhw : HwMonRel arm64LinuxCpuView s (b.hwMon • bf.hwMon))
    (hb : b.hwMon.exclMonAddr = some (.excl ⟨a0⟩))
    (hb' : b'.hwMon.exclMonAddr = some (.excl ⟨none⟩))
    (hzva : s'.zvaGranule = s.zvaGranule)
    (hcl : s'.cacheLine = s.cacheLine)
    (hcpu : s'.cpu = s.cpu := by rfl)
    (hbz : b'.hwMon.zvaGranule = b.hwMon.zvaGranule := by rfl)
    (hbc : b'.hwMon.cacheLine = b.hwMon.cacheLine := by rfl)
    (hbb : b'.hwMon.cpuBits = b.hwMon.cpuBits := by rfl) :
    HwMonRel arm64LinuxCpuView s' (b'.hwMon • bf.hwMon) := by
  rcases hhw with ⟨haddr, hz, hc, hcb⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ExclMonAddrRel _ (b.hwMon.exclMonAddr • bf.hwMon.exclMonAddr) at haddr
    rw [hb] at haddr
    have hbf : bf.hwMon.exclMonAddr = none := by
      cases h : bf.hwMon.exclMonAddr with
      | none => rfl
      | some e => rw [h] at haddr; exact False.elim haddr
    change ExclMonAddrRel _ (b'.hwMon.exclMonAddr • bf.hwMon.exclMonAddr)
    rw [hb', hbf]; trivial
  · intro ag hag
    change b'.hwMon.zvaGranule • bf.hwMon.zvaGranule = some ag at hag
    rw [hbz] at hag
    dsimp only [arm64LinuxCpuView]; rw [hzva]; exact hz ag hag
  · intro ag hag
    change b'.hwMon.cacheLine • bf.hwMon.cacheLine = some ag at hag
    rw [hbc] at hag
    dsimp only [arm64LinuxCpuView]; rw [hcl]; exact hc ag hag
  · intro ag hag
    change b'.hwMon.cpuBits • bf.hwMon.cpuBits = some ag at hag
    rw [hbb] at hag
    dsimp only [arm64LinuxCpuView]; rw [hcpu]; exact hcb ag hag

private theorem regs_of_fragRegsExclAt {s : State} {rb : MachineRegs} {ea : BitVec 64} {sz : Nat}
    {bf : MachineFrag}
    (hrel : MachineRelProp s (fragRegsExclAt rb ea sz • bf)) :
    MachineRegs.ofState s = rb :=
  (machineRelProp_mono hrel ⟨bf, rfl⟩).1

private theorem regs_of_fragRegsRaw {s : State} {rb : MachineRegs} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragRegsRaw rb • bf)) :
    MachineRegs.ofState s = rb :=
  (machineRelProp_mono hrel ⟨bf, rfl⟩).1

private theorem machineRelProp_update_regs_excl_le {s s' : State} {rb rb' : MachineRegs}
    {eaMon : BitVec 64} {szMon : Nat} {bf : MachineFrag}
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hbrk : s'.brkStart = s.brkStart ∧ s'.brk = s.brk)
    (hphys : s'.physMemAvail = s.physMemAvail)
    (hfs : s'.fs = s.fs)
    (htrace : s'.trace = s.trace)
    (hsa : s'.sigActions = s.sigActions)
    (hsas : s'.sigAltStack = s.sigAltStack)
    (hexcl : s'.exclFails.length ≤ s.exclFails.length)
    (hrel : MachineRelProp s (fragRegsExclAt rb eaMon szMon • bf))
    (hsm : s'.sigMask = s.sigMask)
    (hsp : s'.sigPending = s.sigPending)
    (hic : s'.icache = s.icache)
    (hstk : s'.os.isStackByte = s.os.isStackByte := by rfl) :
    MachineRelProp s' (fragRegs rb' • bf) := by
  rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                    hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                    hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom, hr_ic, hr_mp⟩
  have hbrks' : s'.os.brkStart = s.os.brkStart := hbrk.1
  have hbrk' : s'.os.brk = s.os.brk := hbrk.2
  have hphys' : s'.os.physMemAvail = s.os.physMemAvail := hphys
  have hfs' : s'.os.fs = s.os.fs := hfs
  have hsa' : s'.os.sigActions = s.os.sigActions := hsa
  have hsas' : s'.os.sigAltStack = s.os.sigAltStack := hsas
  have hsm' : s'.os.sigMask = s.os.sigMask := hsm
  have hsp' : s'.os.sigPending = s.os.sigPending := hsp
  obtain ⟨hbf_regs, _⟩ := exclOptRel_op_some_frame_none hr_regs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr_oom, ?_, ?_⟩
  · show ExclOptRel (fun r => MachineRegs.ofState s' = r) (some (Iris.Excl.excl ⟨rb'⟩) • bf.regs)
    rw [hbf_regs]
    exact hrb'
  · dsimp only [arm64LinuxCpuView] at hr_tpidr ⊢; rw [htpidr]; exact hr_tpidr
  · dsimp only [arm64LinuxCpuView] at hr_data ⊢; rw [hmem]; exact hr_data
  · dsimp only [arm64LinuxCpuView] at hr_code ⊢; rw [hmem]; exact hr_code
  · dsimp only [arm64LinuxCpuView] at hr_anon ⊢; rw [hmem, hstk]; exact hr_anon
  · dsimp only [arm64LinuxCpuView] at hr_brk ⊢; rw [hbrks', hbrk']; exact hr_brk
  · dsimp only [arm64LinuxCpuView] at hr_phys ⊢; rw [hphys']; exact hr_phys
  · dsimp only [arm64LinuxCpuView] at hr_fds ⊢; rw [hfs']; exact hr_fds
  · dsimp only [arm64LinuxCpuView] at hr_fdc ⊢; rw [hfs']; exact hr_fdc
  · have hfs' : s'.os.fs = s.os.fs := hfs
    show ExclOptRel (StdinViewRel s'.os bf.stdout) bf.stdin
    change ExclOptRel (StdinViewRel s.os bf.stdout) bf.stdin at hr_stdin
    cases h : bf.stdin with
    | none => trivial
    | some e => rw [h] at hr_stdin; cases e with
      | invalid => exact False.elim hr_stdin
      | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdinViewRel, hfs'] using hr_stdin
  · have hfs' : s'.os.fs = s.os.fs := hfs
    have htr' : s'.os.trace = s.os.trace := htrace
    show ExclOptRel (StdoutViewRel s'.os bf.stderr) bf.stdout
    change ExclOptRel (StdoutViewRel s.os bf.stderr) bf.stdout at hr_stdout
    cases h : bf.stdout with
    | none => trivial
    | some e => rw [h] at hr_stdout; cases e with
      | invalid => exact False.elim hr_stdout
      | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdoutViewRel, hfs', htr'] using hr_stdout
  · have hfs' : s'.os.fs = s.os.fs := hfs
    have htr' : s'.os.trace = s.os.trace := htrace
    show ExclOptRel (StderrViewRel s'.os) bf.stderr
    change ExclOptRel (StderrViewRel s.os) bf.stderr at hr_stderr
    cases h : bf.stderr with
    | none => trivial
    | some e => rw [h] at hr_stderr; cases e with
      | invalid => exact False.elim hr_stderr
      | excl v => rcases v with ⟨v⟩; cases v with
        | inChannel => trivial
        | batch _ => simpa [ExclOptRel, StderrViewRel, hfs', htr'] using hr_stderr
  · show DfracAgreePredOptRel (FsViewRel s'.os) bf.fsEntries
    change DfracAgreePredOptRel (FsViewRel s.os) bf.fsEntries at hr_fs
    cases h : bf.fsEntries with
    | none => trivial
    | some p =>
      rw [h] at hr_fs
      obtain ⟨hdq, v, hag, hrel_v⟩ := hr_fs
      refine ⟨hdq, v, hag, ?_⟩
      cases v <;> simpa [FsViewRel, hfs'] using hrel_v
  · dsimp only [arm64LinuxCpuView] at hr_vas ⊢; rw [hmem]; exact hr_vas
  · dsimp only [arm64LinuxCpuView] at hr_sa ⊢; rw [hsa']; exact hr_sa
  · dsimp only [arm64LinuxCpuView] at hr_sas ⊢; rw [hsas']; exact hr_sas
  · intro k0 hk0
    exact Nat.le_trans hexcl (hr_excl k0 hk0)
  · dsimp only [arm64LinuxCpuView] at hr_sm ⊢; rw [hsm']; exact hr_sm
  · dsimp only [arm64LinuxCpuView] at hr_sp ⊢; rw [hsp']; exact hr_sp
  · dsimp only [arm64LinuxCpuView, IcacheRelCore] at hr_ic ⊢; rw [hmem, hic]; exact hr_ic
  · dsimp only [arm64LinuxCpuView] at hr_mp ⊢; rw [hmem]; exact hr_mp

private theorem machineRelProp_update_regs_excl_dec {s s' : State} {rb rb' : MachineRegs}
    {eaMon : BitVec 64} {szMon : Nat} {k : Nat} {bf : MachineFrag}
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hbrk : s'.brkStart = s.brkStart ∧ s'.brk = s.brk)
    (hphys : s'.physMemAvail = s.physMemAvail)
    (hfs : s'.fs = s.fs)
    (htrace : s'.trace = s.trace)
    (hsa : s'.sigActions = s.sigActions)
    (hsas : s'.sigAltStack = s.sigAltStack)
    (hpos : 0 < s.exclFails.length)
    (hexcl : s'.exclFails.length = s.exclFails.length - 1)
    (hrel : MachineRelProp s ((fragRegsExclAt rb eaMon szMon • fragExclFuel k) • bf))
    (hsm : s'.sigMask = s.sigMask)
    (hsp : s'.sigPending = s.sigPending)
    (hic : s'.icache = s.icache)
    (hstk : s'.os.isStackByte = s.os.isStackByte := by rfl) :
    MachineRelProp s' ((fragRegs rb' • fragExclFuel (k - 1)) • bf) := by
  rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                    hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                    hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom, hr_ic, hr_mp⟩
  have hbrks' : s'.os.brkStart = s.os.brkStart := hbrk.1
  have hbrk' : s'.os.brk = s.os.brk := hbrk.2
  have hphys' : s'.os.physMemAvail = s.os.physMemAvail := hphys
  have hfs' : s'.os.fs = s.os.fs := hfs
  have hsa' : s'.os.sigActions = s.os.sigActions := hsa
  have hsas' : s'.os.sigAltStack = s.os.sigAltStack := hsas
  have hsm' : s'.os.sigMask = s.os.sigMask := hsm
  have hsp' : s'.os.sigPending = s.os.sigPending := hsp
  have hregs_lhs :
      ((fragRegsExclAt rb eaMon szMon • fragExclFuel k) • bf).regs = some (Iris.Excl.excl ⟨rb⟩) • bf.regs := rfl
  rw [hregs_lhs] at hr_regs
  obtain ⟨hbf_regs, _⟩ := exclOptRel_op_some_frame_none hr_regs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr_oom, ?_, ?_⟩
  · show ExclOptRel (fun r => MachineRegs.ofState s' = r) (some (Iris.Excl.excl ⟨rb'⟩) • bf.regs)
    rw [hbf_regs]
    exact hrb'
  · dsimp only [arm64LinuxCpuView] at hr_tpidr ⊢; rw [htpidr]; exact hr_tpidr
  · dsimp only [arm64LinuxCpuView] at hr_data ⊢; rw [hmem]; exact hr_data
  · dsimp only [arm64LinuxCpuView] at hr_code ⊢; rw [hmem]; exact hr_code
  · dsimp only [arm64LinuxCpuView] at hr_anon ⊢; rw [hmem, hstk]; exact hr_anon
  · dsimp only [arm64LinuxCpuView] at hr_brk ⊢; rw [hbrks', hbrk']; exact hr_brk
  · dsimp only [arm64LinuxCpuView] at hr_phys ⊢; rw [hphys']; exact hr_phys
  · dsimp only [arm64LinuxCpuView] at hr_fds ⊢; rw [hfs']; exact hr_fds
  · dsimp only [arm64LinuxCpuView] at hr_fdc ⊢; rw [hfs']; exact hr_fdc
  · have hfs' : s'.os.fs = s.os.fs := hfs
    show ExclOptRel (StdinViewRel s'.os bf.stdout) bf.stdin
    change ExclOptRel (StdinViewRel s.os bf.stdout) bf.stdin at hr_stdin
    cases h : bf.stdin with
    | none => trivial
    | some e => rw [h] at hr_stdin; cases e with
      | invalid => exact False.elim hr_stdin
      | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdinViewRel, hfs'] using hr_stdin
  · have hfs' : s'.os.fs = s.os.fs := hfs
    have htr' : s'.os.trace = s.os.trace := htrace
    show ExclOptRel (StdoutViewRel s'.os bf.stderr) bf.stdout
    change ExclOptRel (StdoutViewRel s.os bf.stderr) bf.stdout at hr_stdout
    cases h : bf.stdout with
    | none => trivial
    | some e => rw [h] at hr_stdout; cases e with
      | invalid => exact False.elim hr_stdout
      | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdoutViewRel, hfs', htr'] using hr_stdout
  · have hfs' : s'.os.fs = s.os.fs := hfs
    have htr' : s'.os.trace = s.os.trace := htrace
    show ExclOptRel (StderrViewRel s'.os) bf.stderr
    change ExclOptRel (StderrViewRel s.os) bf.stderr at hr_stderr
    cases h : bf.stderr with
    | none => trivial
    | some e => rw [h] at hr_stderr; cases e with
      | invalid => exact False.elim hr_stderr
      | excl v => rcases v with ⟨v⟩; cases v with
        | inChannel => trivial
        | batch _ => simpa [ExclOptRel, StderrViewRel, hfs', htr'] using hr_stderr
  · show DfracAgreePredOptRel (FsViewRel s'.os) bf.fsEntries
    change DfracAgreePredOptRel (FsViewRel s.os) bf.fsEntries at hr_fs
    cases h : bf.fsEntries with
    | none => trivial
    | some p =>
      rw [h] at hr_fs
      obtain ⟨hdq, v, hag, hrel_v⟩ := hr_fs
      refine ⟨hdq, v, hag, ?_⟩
      cases v <;> simpa [FsViewRel, hfs'] using hrel_v
  · dsimp only [arm64LinuxCpuView] at hr_vas ⊢; rw [hmem]; exact hr_vas
  · dsimp only [arm64LinuxCpuView] at hr_sa ⊢; rw [hsa']; exact hr_sa
  · dsimp only [arm64LinuxCpuView] at hr_sas ⊢; rw [hsas']; exact hr_sas
  · intro k0 hk0
    dsimp only [arm64LinuxCpuView] at hr_excl ⊢
    change ExclBound.opOpt (some (k - 1)) bf.exclBound.bound = some k0 at hk0
    cases hbfx : bf.exclBound.bound with
    | none =>
      rw [hbfx] at hk0
      injection hk0 with hk0_eq; subst hk0_eq
      have hle_k : s.exclFails.length ≤ k := by
        apply hr_excl k
        show ExclBound.opOpt (some k) bf.exclBound.bound = some k
        rw [hbfx]; rfl
      omega
    | some k2 =>
      rw [hbfx] at hk0
      injection hk0 with hk0_eq; subst hk0_eq
      have hle_min : s.exclFails.length ≤ Nat.min k k2 := by
        apply hr_excl (Nat.min k k2)
        show ExclBound.opOpt (some k) bf.exclBound.bound = some (Nat.min k k2)
        rw [hbfx]; rfl
      have hle_k : s.exclFails.length ≤ k := Nat.le_trans hle_min (Nat.min_le_left k k2)
      have hle_k2 : s.exclFails.length ≤ k2 := Nat.le_trans hle_min (Nat.min_le_right k k2)
      exact Nat.le_min.mpr ⟨by omega, by omega⟩
  · dsimp only [arm64LinuxCpuView] at hr_sm ⊢; rw [hsm']; exact hr_sm
  · dsimp only [arm64LinuxCpuView] at hr_sp ⊢; rw [hsp']; exact hr_sp
  · dsimp only [arm64LinuxCpuView, IcacheRelCore] at hr_ic ⊢; rw [hmem, hic]; exact hr_ic
  · dsimp only [arm64LinuxCpuView] at hr_mp ⊢; rw [hmem]; exact hr_mp

/-- Generic raw step contract for any deterministic atomic read-modify-write instruction (`CAS*`,
    `SWP*`, `LD<op>*`, `ST<op>*`) at `pc -> pc + 4#64` over `fragPtsTo ea (.own 1) oldBs`, with
    access to `UserVaMapped s.mem` and explicit `s'.fpcr = s.fpcr` preservation. -/
theorem step_mem_rmw_ptsTo_va_raw {pc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      UserVaMapped s.mem →
      s.mem.canRead ea oldBs.length = true →
      s.mem.canWrite ea oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = pc + 4#64 ∧
      MachineRegs.ofState s' = rb' ∧
      ((s'.mem = s.mem ∧ newBs = oldBs) ∨ s'.mem = s.mem.writeBytes ea newBs) ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (hdet : isDetPureInstr inst = true := by rfl)
    (hnm : isMovprfxInstr inst = false := by rfl) :
    RawStepAt4 word pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs))
      iprop(ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) := by
  refine rawStepAt4_of_frag_va_sig_inv halign hdec
    (b := fragRegs rb • fragPtsTo ea (.own 1) oldBs)
    (by rw [ownFrag_op])
    (fun mon s hva _ hrun hpc hfetch hrel_b _ _ => by
      have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hrel_b
      have hrel_pts : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • fragRegs rb) := by
        rw [Iris.ORA.comm]; exact hrel_b
      obtain ⟨hlen64, hcr, _, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
      obtain ⟨_, hcw, _⟩ := ptsTo_full_cells_of_rel hlen64 hrel_pts
      have hns := not_stx_of_exclFails_preserved (inst := inst) (s := s) fun mon =>
        let h := heval { s with exclFails := [true], exclMon := mon } hrun hpc hrb hva hcr hcw hr8
        ⟨h.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      exact arm64ExclMonReady_of_not_stx hfetch hns.1 hns.2)
    (fun mon s hva _ hrun hpc _ hrel_b _ _ => ?_)
    h_not_svc hdet hnm
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hrel_b
  have hrel_pts : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • fragRegs rb) := by
    rw [Iris.ORA.comm]; exact hrel_b
  obtain ⟨hlen64, hcr, _, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
  obtain ⟨_, hcw, _⟩ := ptsTo_full_cells_of_rel hlen64 hrel_pts
  obtain ⟨hst', hpc', hrb', hmem_or, htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl', hfpcr'⟩ :=
    heval s hrun hpc hrb hva hcr hcw hr8
  refine ⟨hst', hpc', hfpcr', fragRegs rb' • fragPtsTo ea (.own 1) newBs, ?_, ?_,
    fun bf hhw => hwMonRel_upd_any_to_none (a0 := none) hhw rfl rfl
      (execInstPure_zvaGranule inst s) (execInstPure_cacheLine inst s) (execInstPure_cpu inst s),
    by rw [ownFrag_op]⟩
  · intro bf hrel
    rcases hmem_or with ⟨hmem_eq, hnew_eq⟩ | hmem_wr
    · subst hnew_eq
      rw [← Iris.ORA.assoc] at hrel ⊢
      exact machineRelProp_update_regs hrb' hmem_eq htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel
        hsm' hsp' (execInstPure_icache_rank_mono inst s) (by rw [execInstPure_os_eq])
    · have hrel_comm : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • (fragRegs rb • bf)) := by
        rw [cmra_swap12 (fragPtsTo ea (.own 1) oldBs) (fragRegs rb) bf, Iris.ORA.assoc]
        exact hrel
      obtain ⟨_, _, hrel_u⟩ := ptsTo_full_cells_of_rel hlen64 hrel_comm
      rw [hlen] at hrel_u
      have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_u
      have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
          (fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf)) := by
        rw [cmra_swap12 (fragRegs rb)]; exact hstep1
      have hstep2 := machineRelProp_update_regs (s := s.setMem (s.mem.writeBytes ea newBs))
        (s' := execInstPure inst s) (rb := rb) (rb' := rb')
        hrb' hmem_wr htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1'
        hsm' hsp' (execInstPure_icache_rank_mono inst s) (by rw [execInstPure_os_eq]; rfl)
      rw [← Iris.ORA.assoc]
      exact hstep2
  · intro bf hmon_bf
    obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none (x := none) hmon_bf
    show ExclMonOptRel _ (some (Iris.Excl.excl ⟨none⟩) • bf.exclMon)
    rw [hbf]
    trivial

/-- Generic raw step contract for any deterministic atomic read-modify-write instruction (`CAS*`,
    `SWP*`, `LD<op>*`, `ST<op>*`) at `pc -> pc + 4#64` over `fragPtsTo ea (.own 1) oldBs`. -/
theorem step_mem_rmw_ptsTo_raw {pc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea oldBs.length = true →
      s.mem.canWrite ea oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = pc + 4#64 ∧
      MachineRegs.ofState s' = rb' ∧
      ((s'.mem = s.mem ∧ newBs = oldBs) ∨ s'.mem = s.mem.writeBytes ea newBs) ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstr inst = true := by rfl)
    (hnm : isMovprfxInstr inst = false := by rfl) :
    RawStepAt4 word pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs))
      iprop(ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) :=
  step_mem_rmw_ptsTo_va_raw halign hdec hlen (fun s hrun hpc hrb _ hcr hcw hr8 => by
    obtain ⟨hst', hpc', hrb', hmem_or, htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
      heval s hrun hpc hrb hcr hcw hr8
    exact ⟨hst', hpc', hrb', hmem_or, htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl',
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc hdet hnm

/-- `fragRegsRaw` variant of `step_mem_rmw_ptsTo_raw` for any monitor-preserving deterministic
    atomic read-modify-write instruction (`CAS*`, `SWP*`, `LD<op>*`, `ST<op>*`), framing out
    `fragExclMon`. -/
theorem step_mem_rmw_ptsTo_raw_regsRaw {pc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea oldBs.length = true →
      s.mem.canWrite ea oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = pc + 4#64 ∧
      MachineRegs.ofState s' = rb' ∧
      ((s'.mem = s.mem ∧ newBs = oldBs) ∨ s'.mem = s.mem.writeBytes ea newBs) ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (hpres :
      (∀ sz acq rn rt, inst ≠ .ldxr sz acq rn rt) ∧
      (∀ sz acq rn rt rt2, inst ≠ .ldxp sz acq rn rt rt2) ∧
      (∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt) ∧
      (∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) ∧
      (∀ crm, inst ≠ .barrier crm 2#3) ∧
      inst ≠ .system false 0#16 := by
      exact ⟨(fun _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h),
        (fun _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ h => by cases h),
        (fun _ h => by cases h), (fun h => by cases h)⟩)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstr inst = true := by rfl)
    (hnm : isMovprfxInstr inst = false := by rfl)
    (hexclMon : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea oldBs.length = true → s.mem.canWrite ea oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      (execInstPure inst s).exclMon = s.exclMon := by intro _ _ _ _ _ _ _; rfl) :
    RawStepAt4 word pc
      iprop(ownFrag (fragRegsRaw rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs))
      iprop(ownFrag (fragRegsRaw rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs)) := by
  refine rawStepAt4_of_frag halign hdec
    (b := fragRegsRaw rb • fragPtsTo ea (.own 1) oldBs)
    (by rw [ownFrag_op])
    (fun _ _ _ _ hfetch _ _ _ => arm64ExclMonReady_of_not_stx hfetch hpres.2.2.1 hpres.2.2.2.1)
    (fun mon s hrun hpc hfetch hrel_b _ _ => ?_)
    hpres.2.2.2.2.2 h_not_msr_fpcr hdet hnm
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegsRaw hrel_b
  have hrel_pts : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • fragRegsRaw rb) := by
    rw [Iris.ORA.comm]; exact hrel_b
  obtain ⟨hlen64, hcr, _, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
  obtain ⟨_, hcw, _⟩ := ptsTo_full_cells_of_rel hlen64 hrel_pts
  obtain ⟨hst', hpc', hrb', hmem_or, htpidr', hbrks', hbrk', hphys', hfs', htrace', hsa', hsas', hsm', hsp', hexcl'⟩ :=
    heval s hrun hpc hrb hcr hcw hr8
  refine ⟨hst', hpc', fragRegsRaw rb' • fragPtsTo ea (.own 1) newBs, ?_, ?_,
    fun bf ⟨haddr, hz, hc, hcb⟩ =>
      ⟨by dsimp only [arm64LinuxCpuView]; rw [hexclMon s hrun hpc hrb hcr hcw hr8]; exact haddr,
       by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_zvaGranule inst s]; exact hz ag hag,
       by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cacheLine inst s]; exact hc ag hag,
       by intro ag hag; dsimp only [arm64LinuxCpuView]; rw [execInstPure_cpu inst s]; exact hcb ag hag⟩,
    by rw [ownFrag_op]⟩
  · intro bf hrel
    rcases hmem_or with ⟨hmem_eq, hnew_eq⟩ | hmem_wr
    · subst hnew_eq
      rw [← Iris.ORA.assoc] at hrel ⊢
      exact machineRelProp_update_regsRaw hrb' hmem_eq htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hrel
        hsm' hsp' (execInstPure_icache_rank_mono inst s) (by rw [execInstPure_os_eq])
    · have hrel_comm : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • (fragRegsRaw rb • bf)) := by
        rw [cmra_swap12 (fragPtsTo ea (.own 1) oldBs) (fragRegsRaw rb) bf, Iris.ORA.assoc]
        exact hrel
      obtain ⟨_, _, hrel_u⟩ := ptsTo_full_cells_of_rel hlen64 hrel_comm
      rw [hlen] at hrel_u
      have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_u
      have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
          (fragRegsRaw rb • (fragPtsTo ea (.own 1) newBs • bf)) := by
        rw [cmra_swap12 (fragRegsRaw rb)]; exact hstep1
      have hstep2 := machineRelProp_update_regsRaw (s := s.setMem (s.mem.writeBytes ea newBs))
        (s' := execInstPure inst s) (rb := rb) (rb' := rb')
        hrb' hmem_wr htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1'
        hsm' hsp' (execInstPure_icache_rank_mono inst s) (by rw [execInstPure_os_eq]; rfl)
      rw [← Iris.ORA.assoc]
      exact hstep2
  · intro bf hmon_bf
    rw [arm64ExclMonNext_of_preserve hfetch hpres.1 hpres.2.1 hpres.2.2.1 hpres.2.2.2.1
      hpres.2.2.2.2.1 hpres.2.2.2.2.2]
    exact hmon_bf

/-- Raw `STXR*` / `STLXR*` step on uninitialized writable memory `fragPtsToUninit ea sz.bytes`
    with an active exact exclusive reservation `fragRegsExclAt rb ea sz.bytes` and persistent
    failure fuel `fragExclFuel k`: clears the exclusive reservation (`fragRegsExclAt → fragRegs`)
    and either succeeds (`Ws = 0`, writing `newBs` and preserving `fragExclFuel k`) or fails
    (`Ws = 1`, `0 < k`, leaving memory unchanged and decrementing fuel to `fragExclFuel (k - 1)`). -/
theorem step_stxr_uninit_raw {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {newBs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs) :
    RawStepAt4 word pc
      iprop(ownFrag (fragRegsExclAt rb ea sz.bytes) ∗ ownFrag (fragPtsToUninit ea sz.bytes) ∗ ownFrag (fragExclFuel k))
      iprop((ownFrag (fragRegs (rb.writeReg .W32 rs 0#64)) ∗
             ownFrag (fragPtsTo ea (.own 1) newBs) ∗
             ownFrag (fragExclFuel k)) ∨
            (⌜0 < k⌝ ∗
             ownFrag (fragRegs (rb.writeReg .W32 rs 1#64)) ∗
             ownFrag (fragPtsToUninit ea sz.bytes) ∗
             ownFrag (fragExclFuel (k - 1)))) := by
  refine rawStepAt4_of_frag_va halign hdec
    (b := fragRegsExclAt rb ea sz.bytes • (fragPtsToUninit ea sz.bytes • fragExclFuel k))
    (by rw [ownFrag_op, ownFrag_op])
    (fun mon s _ _ _ _ _ hmon_b _ => by
      have hmon_true : mon = true := hmon_b
      rw [hmon_true]
      exact arm64ExclMonReady_true _ _)
    (fun mon s hva hrun hpc hfetch hrel_b _ hhw_b => ?_)
  have hexclMon_s : s.exclMon = some ⟨ea, sz.bytes⟩ := by
    have h1 : s.exclMon.map (fun m => (m.addr, m.size)) = some (ea, sz.bytes) := hhw_b.1
    cases hm : s.exclMon with
    | none => simp [hm] at h1
    | some m =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      cases m; rcases h1 with ⟨rfl, rfl⟩; rfl
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegsExclAt hrel_b
  have hrn : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hsp_s : checkRegSPAligned s rn = true := by
    cases rn <;> simp only [checkRegSPAligned] at hsp ⊢
    all_goals try rfl
    change (MachineRegs.ofState s).spAligned = true
    rw [hrb]; exact hsp
  have hrel_u0 : MachineRelProp s (fragPtsToUninit ea sz.bytes • (fragRegsExclAt rb ea sz.bytes • fragExclFuel k)) := by
    rw [← cmra_swap12]; exact hrel_b
  obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_u0
  have huntag : s.untagDataAddr ea = ea :=
    untagDataAddr_eq_of_canWrite s hva (by cases sz <;> decide) (by cases sz <;> decide) hcw
  cases hfail : s.exclWillFail
  · -- Success (`s.exclWillFail = false`, `Ws := 0`)
    have heval_eq :
        execInstPure (.stxr sz rel rs rn rt) s =
          (((s.stepExclOracle).storeMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).advancePC := by
      dsimp only [execInstPure]
      simp only [hsp_s, hrn, huntag, hal, hcw, hexclMon_s, hrt, hfail,
        bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwrite]
    let s' := execInstPure (.stxr sz rel rs rn rt) s
    have hrun' : s'.status = .Running := by
      dsimp only [s']; rw [heval_eq]
      show (((s.stepExclOracle).storeMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).status = .Running
      rw [state_writeReg32_status]; exact hrun
    have hpc' : s'.pc = pc + 4#64 := by
      dsimp only [s']; rw [heval_eq]
      show (((s.stepExclOracle).storeMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).pc + 4#64 = pc + 4#64
      rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
    have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 0#64 := by
      dsimp only [s']
      rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg]
      exact congrArg (fun r => r.writeReg .W32 rs 0#64) hrb
    refine ⟨hrun', hpc',
      fragRegs (rb.writeReg .W32 rs 0#64) • (fragPtsTo ea (.own 1) newBs • fragExclFuel k),
      ?_, ?_,
      fun bf hhw => hwMonRel_upd_any_to_none (a0 := some (ea, sz.bytes)) hhw rfl rfl
        (execInstPure_zvaGranule _ s) (execInstPure_cacheLine _ s) (execInstPure_cpu _ s),
      ?_⟩
    · intro bf hrel
      have hrel_comm : MachineRelProp s
          (fragPtsToUninit ea newBs.length • (fragRegsExclAt rb ea sz.bytes • (fragExclFuel k • bf))) := by
        rw [hlen_new, ← cmra_pull2_of3_frame]; exact hrel
      have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_comm
      have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
          (fragRegsExclAt rb ea sz.bytes • ((fragPtsTo ea (.own 1) newBs • fragExclFuel k) • bf)) := by
        rw [← cmra_push1_to2_frame]; exact hstep1
      have hmem' : s'.mem = (s.setMem (s.mem.writeBytes ea newBs)).mem := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_mem _ rs 0#64
      have htpidr' : s'.tpidrEl0 = s.tpidrEl0 := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_tpidr _ rs 0#64
      have hbrks' : s'.brkStart = s.brkStart := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brkStart _ rs 0#64
      have hbrk' : s'.brk = s.brk := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brk _ rs 0#64
      have hphys' : s'.physMemAvail = s.physMemAvail := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_phys _ rs 0#64
      have hfs' : s'.fs = s.fs := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_fs _ rs 0#64
      have htrace' : s'.trace = s.trace := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_trace _ rs 0#64
      have hsa' : s'.sigActions = s.sigActions := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sa _ rs 0#64
      have hsas' : s'.sigAltStack = s.sigAltStack := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sas _ rs 0#64
      have hexcl' : s'.exclFails.length ≤ s.exclFails.length := by
        have heq_f : s'.exclFails = s.exclFails.tail := by
          dsimp only [s']; rw [heval_eq]; exact state_writeReg32_excl _ rs 0#64
        rw [heq_f, List.length_tail]; omega
      have hstep2 := machineRelProp_update_regs_excl_le
        (s := s.setMem (s.mem.writeBytes ea newBs)) (s' := s')
        hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1'
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sm _ rs 0#64)
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sp _ rs 0#64)
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_icache _ rs 0#64)
        (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
      rw [← Iris.ORA.assoc]
      exact hstep2
    · intro bf hmon_bf
      rw [arm64ExclMonNext_stxr hfetch]
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none (x := some true) hmon_bf
      show ExclMonOptRel false (some (Iris.Excl.excl ⟨none⟩) • bf.exclMon)
      rw [hbf]
      trivial
    · rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.or_intro_l
  · -- Spurious failure (`s.exclWillFail = true`, `Ws := 1`)
    have hlen_pos : 0 < s.exclFails.length := by
      cases hf : s.exclFails with
      | nil => simp [CpuState.exclWillFail, hf] at hfail
      | cons _ _ => simp
    have hk_pos : 0 < k := by
      have hrel_ex : MachineRelProp s (fragExclFuel k) :=
        machineRelProp_mono hrel_b ⟨fragRegsExclAt rb ea sz.bytes • fragPtsToUninit ea sz.bytes, by
          rw [Iris.ORA.comm (x := fragExclFuel k), ← Iris.ORA.assoc]⟩
      have hle : s.exclFails.length ≤ k := hrel_ex.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k rfl
      omega
    have heval_eq :
        execInstPure (.stxr sz rel rs rn rt) s =
          (((s.stepExclOracle).clearExclMon).writeReg .W32 rs 1#64).advancePC := by
      dsimp only [execInstPure]
      simp only [hsp_s, hrn, huntag, hal, hcw, hexclMon_s, hfail,
        bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let s' := execInstPure (.stxr sz rel rs rn rt) s
    have hrun' : s'.status = .Running := by
      dsimp only [s']; rw [heval_eq]
      show (((s.stepExclOracle).clearExclMon).writeReg .W32 rs 1#64).status = .Running
      rw [state_writeReg32_status]; exact hrun
    have hpc' : s'.pc = pc + 4#64 := by
      dsimp only [s']; rw [heval_eq]
      show (((s.stepExclOracle).clearExclMon).writeReg .W32 rs 1#64).pc + 4#64 = pc + 4#64
      rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
    have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 1#64 := by
      dsimp only [s']
      rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg]
      exact congrArg (fun r => r.writeReg .W32 rs 1#64) hrb
    refine ⟨hrun', hpc',
      fragRegs (rb.writeReg .W32 rs 1#64) • (fragPtsToUninit ea sz.bytes • fragExclFuel (k - 1)),
      ?_, ?_,
      fun bf hhw => hwMonRel_upd_any_to_none (a0 := some (ea, sz.bytes)) hhw rfl rfl
        (execInstPure_zvaGranule _ s) (execInstPure_cacheLine _ s) (execInstPure_cpu _ s),
      ?_⟩
    · intro bf hrel
      have hrel_re : MachineRelProp s
          ((fragRegsExclAt rb ea sz.bytes • fragExclFuel k) • (fragPtsToUninit ea sz.bytes • bf)) := by
        rw [← cmra_pair13_frame]; exact hrel
      have hmem' : s'.mem = s.mem := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_mem _ rs 1#64
      have htpidr' : s'.tpidrEl0 = s.tpidrEl0 := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_tpidr _ rs 1#64
      have hbrks' : s'.brkStart = s.brkStart := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brkStart _ rs 1#64
      have hbrk' : s'.brk = s.brk := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brk _ rs 1#64
      have hphys' : s'.physMemAvail = s.physMemAvail := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_phys _ rs 1#64
      have hfs' : s'.fs = s.fs := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_fs _ rs 1#64
      have htrace' : s'.trace = s.trace := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_trace _ rs 1#64
      have hsa' : s'.sigActions = s.sigActions := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sa _ rs 1#64
      have hsas' : s'.sigAltStack = s.sigAltStack := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sas _ rs 1#64
      have hexcl' : s'.exclFails.length = s.exclFails.length - 1 := by
        have heq_f : s'.exclFails = s.exclFails.tail := by
          dsimp only [s']; rw [heval_eq]; exact state_writeReg32_excl _ rs 1#64
        rw [heq_f, List.length_tail]
      have hstep := machineRelProp_update_regs_excl_dec
        hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hlen_pos hexcl' hrel_re
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sm _ rs 1#64)
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sp _ rs 1#64)
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_icache _ rs 1#64)
        (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
      rw [cmra_pair13_frame]
      exact hstep
    · intro bf hmon_bf
      rw [arm64ExclMonNext_stxr hfetch]
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none (x := some true) hmon_bf
      show ExclMonOptRel false (some (Iris.Excl.excl ⟨none⟩) • bf.exclMon)
      rw [hbf]
      trivial
    · rw [ownFrag_op, ownFrag_op]
      exact (pure_sep_intro_l hk_pos .rfl).trans Iris.BI.or_intro_r

/-- Raw `STXR*` / `STLXR*` step on initialized writable memory `fragPtsTo ea (.own 1) oldBs`
    (`oldBs.length = sz.bytes`) with an active exact exclusive reservation
    `fragRegsExclAt rb ea sz.bytes` and persistent failure fuel `fragExclFuel k`: clears the
    exclusive reservation (`fragRegsExclAt → fragRegs`), and on failure (`Ws = 1`) preserves
    `oldBs` intact! -/
theorem step_stxr_ptsTo_raw {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {oldBs newBs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_old : oldBs.length = sz.bytes)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs) :
    RawStepAt4 word pc
      iprop(ownFrag (fragRegsExclAt rb ea sz.bytes) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs) ∗ ownFrag (fragExclFuel k))
      iprop((ownFrag (fragRegs (rb.writeReg .W32 rs 0#64)) ∗
             ownFrag (fragPtsTo ea (.own 1) newBs) ∗
             ownFrag (fragExclFuel k)) ∨
            (⌜0 < k⌝ ∗
             ownFrag (fragRegs (rb.writeReg .W32 rs 1#64)) ∗
             ownFrag (fragPtsTo ea (.own 1) oldBs) ∗
             ownFrag (fragExclFuel (k - 1)))) := by
  refine rawStepAt4_of_frag_va halign hdec
    (b := fragRegsExclAt rb ea sz.bytes • (fragPtsTo ea (.own 1) oldBs • fragExclFuel k))
    (by rw [ownFrag_op, ownFrag_op])
    (fun mon s _ _ _ _ _ hmon_b _ => by
      have hmon_true : mon = true := hmon_b
      rw [hmon_true]
      exact arm64ExclMonReady_true _ _)
    (fun mon s hva hrun hpc hfetch hrel_b _ hhw_b => ?_)
  have hexclMon_s : s.exclMon = some ⟨ea, sz.bytes⟩ := by
    have h1 : s.exclMon.map (fun m => (m.addr, m.size)) = some (ea, sz.bytes) := hhw_b.1
    cases hm : s.exclMon with
    | none => simp [hm] at h1
    | some m =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      cases m; rcases h1 with ⟨rfl, rfl⟩; rfl
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegsExclAt hrel_b
  have hrn : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
  have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
  have hsp_s : checkRegSPAligned s rn = true := by
    cases rn <;> simp only [checkRegSPAligned] at hsp ⊢
    all_goals try rfl
    change (MachineRegs.ofState s).spAligned = true
    rw [hrb]; exact hsp
  have hlen64 : oldBs.length ≤ 2 ^ 64 := by
    rw [hlen_old]; cases sz <;> simp [MemWidth.bytes]
  have hrel_p0 : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • (fragRegsExclAt rb ea sz.bytes • fragExclFuel k)) := by
    rw [← cmra_swap12]; exact hrel_b
  obtain ⟨_, hcw0, _⟩ := ptsTo_full_cells_of_rel hlen64 hrel_p0
  have hcw : s.mem.canWrite ea sz.bytes = true := by rwa [← hlen_old]
  have huntag : s.untagDataAddr ea = ea :=
    untagDataAddr_eq_of_canWrite s hva (by cases sz <;> decide) (by cases sz <;> decide) hcw
  cases hfail : s.exclWillFail
  · -- Success (`s.exclWillFail = false`, `Ws := 0`)
    have heval_eq :
        execInstPure (.stxr sz rel rs rn rt) s =
          (((s.stepExclOracle).storeMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).advancePC := by
      dsimp only [execInstPure]
      simp only [hsp_s, hrn, huntag, hal, hcw, hexclMon_s, hrt, hfail,
        bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwrite]
    let s' := execInstPure (.stxr sz rel rs rn rt) s
    have hrun' : s'.status = .Running := by
      dsimp only [s']; rw [heval_eq]
      show (((s.stepExclOracle).storeMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).status = .Running
      rw [state_writeReg32_status]; exact hrun
    have hpc' : s'.pc = pc + 4#64 := by
      dsimp only [s']; rw [heval_eq]
      show (((s.stepExclOracle).storeMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).pc + 4#64 = pc + 4#64
      rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
    have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 0#64 := by
      dsimp only [s']
      rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg]
      exact congrArg (fun r => r.writeReg .W32 rs 0#64) hrb
    refine ⟨hrun', hpc',
      fragRegs (rb.writeReg .W32 rs 0#64) • (fragPtsTo ea (.own 1) newBs • fragExclFuel k),
      ?_, ?_,
      fun bf hhw => hwMonRel_upd_any_to_none (a0 := some (ea, sz.bytes)) hhw rfl rfl
        (execInstPure_zvaGranule _ s) (execInstPure_cacheLine _ s) (execInstPure_cpu _ s),
      ?_⟩
    · intro bf hrel
      have hrel_comm : MachineRelProp s
          (fragPtsTo ea (.own 1) oldBs • (fragRegsExclAt rb ea sz.bytes • (fragExclFuel k • bf))) := by
        rw [← cmra_pull2_of3_frame]; exact hrel
      obtain ⟨_, _, hrel_u⟩ := ptsTo_full_cells_of_rel hlen64 hrel_comm
      rw [hlen_old, ← hlen_new] at hrel_u
      have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_u
      have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
          (fragRegsExclAt rb ea sz.bytes • ((fragPtsTo ea (.own 1) newBs • fragExclFuel k) • bf)) := by
        rw [← cmra_push1_to2_frame]; exact hstep1
      have hmem' : s'.mem = (s.setMem (s.mem.writeBytes ea newBs)).mem := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_mem _ rs 0#64
      have htpidr' : s'.tpidrEl0 = s.tpidrEl0 := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_tpidr _ rs 0#64
      have hbrks' : s'.brkStart = s.brkStart := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brkStart _ rs 0#64
      have hbrk' : s'.brk = s.brk := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brk _ rs 0#64
      have hphys' : s'.physMemAvail = s.physMemAvail := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_phys _ rs 0#64
      have hfs' : s'.fs = s.fs := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_fs _ rs 0#64
      have htrace' : s'.trace = s.trace := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_trace _ rs 0#64
      have hsa' : s'.sigActions = s.sigActions := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sa _ rs 0#64
      have hsas' : s'.sigAltStack = s.sigAltStack := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sas _ rs 0#64
      have hexcl' : s'.exclFails.length ≤ s.exclFails.length := by
        have heq_f : s'.exclFails = s.exclFails.tail := by
          dsimp only [s']; rw [heval_eq]; exact state_writeReg32_excl _ rs 0#64
        rw [heq_f, List.length_tail]; omega
      have hstep2 := machineRelProp_update_regs_excl_le
        (s := s.setMem (s.mem.writeBytes ea newBs)) (s' := s')
        hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1'
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sm _ rs 0#64)
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sp _ rs 0#64)
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_icache _ rs 0#64)
        (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
      rw [← Iris.ORA.assoc]
      exact hstep2
    · intro bf hmon_bf
      rw [arm64ExclMonNext_stxr hfetch]
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none (x := some true) hmon_bf
      show ExclMonOptRel false (some (Iris.Excl.excl ⟨none⟩) • bf.exclMon)
      rw [hbf]
      trivial
    · rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.or_intro_l
  · -- Spurious failure (`s.exclWillFail = true`, `Ws := 1`)
    have hlen_pos : 0 < s.exclFails.length := by
      cases hf : s.exclFails with
      | nil => simp [CpuState.exclWillFail, hf] at hfail
      | cons _ _ => simp
    have hk_pos : 0 < k := by
      have hrel_ex : MachineRelProp s (fragExclFuel k) :=
        machineRelProp_mono hrel_b ⟨fragRegsExclAt rb ea sz.bytes • fragPtsTo ea (.own 1) oldBs, by
          rw [Iris.ORA.comm (x := fragExclFuel k), ← Iris.ORA.assoc]⟩
      have hle : s.exclFails.length ≤ k := hrel_ex.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k rfl
      omega
    have heval_eq :
        execInstPure (.stxr sz rel rs rn rt) s =
          (((s.stepExclOracle).clearExclMon).writeReg .W32 rs 1#64).advancePC := by
      dsimp only [execInstPure]
      simp only [hsp_s, hrn, huntag, hal, hcw, hexclMon_s, hfail,
        bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    let s' := execInstPure (.stxr sz rel rs rn rt) s
    have hrun' : s'.status = .Running := by
      dsimp only [s']; rw [heval_eq]
      show (((s.stepExclOracle).clearExclMon).writeReg .W32 rs 1#64).status = .Running
      rw [state_writeReg32_status]; exact hrun
    have hpc' : s'.pc = pc + 4#64 := by
      dsimp only [s']; rw [heval_eq]
      show (((s.stepExclOracle).clearExclMon).writeReg .W32 rs 1#64).pc + 4#64 = pc + 4#64
      rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
    have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 1#64 := by
      dsimp only [s']
      rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg]
      exact congrArg (fun r => r.writeReg .W32 rs 1#64) hrb
    refine ⟨hrun', hpc',
      fragRegs (rb.writeReg .W32 rs 1#64) • (fragPtsTo ea (.own 1) oldBs • fragExclFuel (k - 1)),
      ?_, ?_,
      fun bf hhw => hwMonRel_upd_any_to_none (a0 := some (ea, sz.bytes)) hhw rfl rfl
        (execInstPure_zvaGranule _ s) (execInstPure_cacheLine _ s) (execInstPure_cpu _ s),
      ?_⟩
    · intro bf hrel
      have hrel_re : MachineRelProp s
          ((fragRegsExclAt rb ea sz.bytes • fragExclFuel k) • (fragPtsTo ea (.own 1) oldBs • bf)) := by
        rw [← cmra_pair13_frame]; exact hrel
      have hmem' : s'.mem = s.mem := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_mem _ rs 1#64
      have htpidr' : s'.tpidrEl0 = s.tpidrEl0 := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_tpidr _ rs 1#64
      have hbrks' : s'.brkStart = s.brkStart := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brkStart _ rs 1#64
      have hbrk' : s'.brk = s.brk := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_brk _ rs 1#64
      have hphys' : s'.physMemAvail = s.physMemAvail := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_phys _ rs 1#64
      have hfs' : s'.fs = s.fs := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_fs _ rs 1#64
      have htrace' : s'.trace = s.trace := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_trace _ rs 1#64
      have hsa' : s'.sigActions = s.sigActions := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sa _ rs 1#64
      have hsas' : s'.sigAltStack = s.sigAltStack := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sas _ rs 1#64
      have hexcl' : s'.exclFails.length = s.exclFails.length - 1 := by
        have heq_f : s'.exclFails = s.exclFails.tail := by
          dsimp only [s']; rw [heval_eq]; exact state_writeReg32_excl _ rs 1#64
        rw [heq_f, List.length_tail]
      have hstep := machineRelProp_update_regs_excl_dec
        hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hlen_pos hexcl' hrel_re
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sm _ rs 1#64)
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_sp _ rs 1#64)
        (by dsimp only [s']; rw [heval_eq]; exact state_writeReg32_icache _ rs 1#64)
        (by dsimp only [s']; rw [heval_eq]; cases rs <;> rfl)
      rw [cmra_pair13_frame]
      exact hstep
    · intro bf hmon_bf
      rw [arm64ExclMonNext_stxr hfetch]
      obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none (x := some true) hmon_bf
      show ExclMonOptRel false (some (Iris.Excl.excl ⟨none⟩) • bf.exclMon)
      rw [hbf]
      trivial
    · rw [ownFrag_op, ownFrag_op]
      exact (pure_sep_intro_l hk_pos .rfl).trans Iris.BI.or_intro_r

end AtomSep
