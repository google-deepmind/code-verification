/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.World
public import ProofLib.Arm64.Core.VaSlots
public import ProofLib.Arm64.Core.SyscallDefs
public import ProofLib.Core.SyscallArch
public import ProofLib.Arm64.Process.MtCompat
public import Iris.BI.DerivedLaws
import ProofLib.Arm64.Core.Model
import ProofLib.Core.ModelSignalSyscallsCore

/-!
# Raw Linux AArch64 Syscall Step Soundness (`ProofLib.Core.ModelSyscalls`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core` with zero `Iris` or `Model` leakage into public `ProofLib.Logic`).
- **Purpose**: Provides shared `rawStepAt4_of_*` constructors, the AArch64 `LinuxSyscallEnv` /
  `rawStepAt4_of_linuxSyscallStep` bridge lifting architecture-neutral `LinuxSyscallStep` rules
  into `RawStepAt4`, and `RawStepAt4` signal-control syscall wrappers (`SYS_rt_sigaction`,
  `SYS_sigaltstack`, `SYS_rt_sigprocmask`, blocked `SYS_tkill`/`SYS_tgkill`) delegating to
  `ProofLib.Core.ModelSignalSyscallsCore`.
-/

set_option autoImplicit false

@[expose] public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

local infixr:65 " ⊙ " => Iris.ORA.op

private theorem fetchMem_of_fetchState_some {s : State} {inst : Instr}
    (h : Program.pureMem.fetchState s = some inst) :
    Program.pureMem.fetchMem s.mem s.pc = some inst := by
  unfold CpuProgram.fetchState at h
  split at h
  · cases h
  · exact h

/-- Single-instruction `pc -> pc + 4#64` raw relational transition contract over `WorldUR`,
    decoupling per-syscall (deterministic or non-deterministic) and per-atomic `MachineRelProp`
    proofs from `ExecAtRaw` and `SepProp`. Tracks the single-thread exclusive-monitor bit `mon`
    via `StateInterpMon`, `arm64ExclMonReady`, and `arm64ExclMonNext`. -/
def RawStepAt4 (word : BitVec 32) (pc : BitVec 64)
    (P Q : Iris.UPred WorldUR) : Prop :=
  pc.toNat % 4 = 0 ∧
  ∃ inst : Instr, Arm64.decode word = some inst ∧
    (∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ⌜arm64ExclMonReady Program.pureMem s mon⌝) ∧
    (∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                  StateInterpMon (arm64ExclMonNext Program.pureMem s s' mon) s' ∗
                  (⌜nextPc = pc + 4#64⌝ ∗ Q)))

/-- OOM-aware single-instruction `pc -> pc + 4#64` raw relational transition contract over
    `WorldUR`, parameterized by `allowOom : Bool` and `mon : Bool`: when `allowOom = true`,
    transitioning to `s'.status = .OutOfMemory` is discharged immediately; otherwise `s'` must
    stay `.Running` at `pc + 4#64` with
    `StateInterpOomMon allowOom (arm64ExclMonNext Program.pureMem s s' mon) s' ∗ Q`. -/
def RawStepAt4Oom (word : BitVec 32) (pc : BitVec 64)
    (P Q : Iris.UPred WorldUR) : Prop :=
  pc.toNat % 4 = 0 ∧
  ∃ inst : Instr, Arm64.decode word = some inst ∧
    (∀ (allowOom mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      iprop(StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ⌜arm64ExclMonReady Program.pureMem s mon⌝) ∧
    (∀ (allowOom mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> (iprop(⌜allowOom = true ∧ s'.status = .OutOfMemory ∧ s'.mem = s.mem⌝) ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc⌝ ∗
                    StateInterpOomMon allowOom (arm64ExclMonNext Program.pureMem s s' mon) s' ∗
                    (⌜nextPc = pc + 4#64⌝ ∗ Q))))

/-- Public mirror of `Arm64.Instr.isDetPure` (keeps `ProofLib.Arm64.Core.Model` private). -/
def isDetPureInstr : Instr → Bool
  | .sve (.wrffr _) => false
  | .sysReg false 0x5a20#15 _ => false
  | _ => true

/-- Public mirror of `Arm64.Instr.isMovprfx` (keeps `ProofLib.Arm64.Core.Model` private). -/
def isMovprfxInstr : Instr → Bool
  | .sve (.movprfxUnpred _ _) => true
  | .sve (.movprfxPred _ _ _ _ _) => true
  | _ => false

private theorem isDetPure_of_isDetPureInstr {inst : Instr} (h : isDetPureInstr inst = true) :
    inst.isDetPure = true := by
  cases inst with
  | sve op => cases op <;> exact h
  | sysReg isRead sysreg rt =>
    cases isRead
    · by_cases hsr : sysreg = 0x5a20#15
      · subst hsr; exact h
      · simp [Arm64.Instr.isDetPure, hsr]
    · rfl
  | _ => rfl

private theorem isMovprfx_of_isMovprfxInstr {inst : Instr} (h : isMovprfxInstr inst = false) :
    inst.isMovprfx = false := by
  cases inst with
  | sve op => cases op <;> exact h
  | _ => rfl

/-- Prove `RawStepAt4` for a non-`SVC #0` instruction (`execInstPure`) from a pure
    `MachineFrag` / `MachineRelProp` frame-preserving update with access to
    `UserVaMapped s.mem`, `SigStateInv s`, `ExclMonOptRel mon b.exclMon`, `HwMonRel`, and explicit
    `s'.fpcr = s.fpcr` preservation. -/
theorem rawStepAt4_of_frag_va_sig_inv {word : BitVec 32} {inst : Instr} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hP : P ⊢ ownFrag b)
    (hready : ∀ (mon : Bool) (s : State), UserVaMapped s.mem → SigStateInv s →
      s.status = .Running → s.pc = pc →
      Program.pureMem.fetchMem s.mem s.pc = some inst →
      MachineRelProp s b → ExclMonOptRel mon b.exclMon →
      HwMonRel arm64LinuxCpuView s b.hwMon →
      arm64ExclMonReady Program.pureMem s mon)
    (hstep : ∀ (mon : Bool) (s : State), UserVaMapped s.mem → SigStateInv s →
      s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      MachineRelProp s b → ExclMonOptRel mon b.exclMon →
      HwMonRel arm64LinuxCpuView s b.hwMon →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧ s'.fpcr = s.fpcr ∧
      ∃ b' : MachineFrag,
        (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
        (∀ bf : MachineFrag, ExclMonOptRel mon (b.exclMon • bf.exclMon) →
          ExclMonOptRel (arm64ExclMonNext Program.pureMem s s' mon) (b'.exclMon • bf.exclMon)) ∧
        (∀ bf : MachineFrag, HwMonRel arm64LinuxCpuView s (b.hwMon • bf.hwMon) →
          HwMonRel arm64LinuxCpuView s' (b'.hwMon • bf.hwMon)) ∧
        (ownFrag b' ⊢ Q))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (hdet : isDetPureInstr inst = true := by rfl)
    (hnm : isMovprfxInstr inst = false := by rfl) :
    RawStepAt4 word pc P Q := by
  refine ⟨halign, inst, hdec, ?_, ?_⟩
  · intro mon s hrun hpc hfetch
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag b) :=
      Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans hP)
    refine hdrop.trans ?_
    refine (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s b).trans ?_
    exact (Iris.BI.pure_mono fun ⟨hva, hsig, _, hrel_b, hmon_b, hhw_b⟩ =>
      hready mon s hva hsig hrun hpc (fetchMem_of_fetchState_some hfetch) hrel_b hmon_b hhw_b).trans
        Iris.BIUpdate.intro
  · intro mon s hrun hpc hfetch s' hmstep
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag b) :=
      Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans hP)
    refine hdrop.trans ?_
    have hextract :
        iprop(StateInterpMon mon s ∗ ownFrag b) ⊢
        iprop(⌜UserVaMapped s.mem ∧ SigStateInv s ∧ (s.fpcr = 0#32 ∧ s.sve.pendingMovprfx = none) ∧
          MachineRelProp s b ∧ ExclMonOptRel mon b.exclMon ∧ HwMonRel arm64LinuxCpuView s b.hwMon⌝ ∗
          (StateInterpMon mon s ∗ ownFrag b)) :=
      assert_pure_l (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s b)
    refine hextract.trans ?_
    refine pure_sep_elim_l fun ⟨hva, hsig, ⟨_hfpcr, hmov⟩, hrel_b, hmon_b, hhw_b⟩ => ?_
    rw [step_pureMem_non_svc_eq hfetch h_not_svc hmov hmstep (isDetPure_of_isDetPureInstr hdet)]
    obtain ⟨hrun', hpc', hfpcr', b', hupd, hmon_upd, hhw_upd, hQ⟩ :=
      hstep mon s hva hsig hrun hpc hfetch hrel_b hmon_b hhw_b
    refine (stateInterpOomMon_ownFrag_bupd_update_mon (allowOom := false) (mon := mon)
      (mon' := arm64ExclMonNext Program.pureMem s (execInstPure inst s) mon)
      hupd hmon_upd (execInstPure_userVaMapped inst)
      (execInstPure_sigStateInv inst hrun')
      (fun h => hfpcr'.trans h)
      (fun h => execInstPure_pendingMovprfx_none inst h (isMovprfx_of_isMovprfxInstr hnm))
      hhw_upd).trans ?_
    apply Iris.BIUpdate.mono
    refine (Iris.BI.sep_mono .rfl hQ).trans ?_
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    exact pure_sep_intro_l ⟨hrun', hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Prove `RawStepAt4` for a non-`SVC #0` instruction (`execInstPure`) from a pure
    `MachineFrag` / `MachineRelProp` frame-preserving update with access to
    `UserVaMapped s.mem`, `SigStateInv s`, `ExclMonOptRel mon b.exclMon`, and `HwMonRel`. -/
theorem rawStepAt4_of_frag_va_sig {word : BitVec 32} {inst : Instr} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hP : P ⊢ ownFrag b)
    (hready : ∀ (mon : Bool) (s : State), UserVaMapped s.mem → SigStateInv s →
      s.status = .Running → s.pc = pc →
      Program.pureMem.fetchMem s.mem s.pc = some inst →
      MachineRelProp s b → ExclMonOptRel mon b.exclMon →
      HwMonRel arm64LinuxCpuView s b.hwMon →
      arm64ExclMonReady Program.pureMem s mon)
    (hstep : ∀ (mon : Bool) (s : State), UserVaMapped s.mem → SigStateInv s →
      s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      MachineRelProp s b → ExclMonOptRel mon b.exclMon →
      HwMonRel arm64LinuxCpuView s b.hwMon →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
      ∃ b' : MachineFrag,
        (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
        (∀ bf : MachineFrag, ExclMonOptRel mon (b.exclMon • bf.exclMon) →
          ExclMonOptRel (arm64ExclMonNext Program.pureMem s s' mon) (b'.exclMon • bf.exclMon)) ∧
        (∀ bf : MachineFrag, HwMonRel arm64LinuxCpuView s (b.hwMon • bf.hwMon) →
          HwMonRel arm64LinuxCpuView s' (b'.hwMon • bf.hwMon)) ∧
        (ownFrag b' ⊢ Q))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstr inst = true := by rfl)
    (hnm : isMovprfxInstr inst = false := by rfl) :
    RawStepAt4 word pc P Q :=
  rawStepAt4_of_frag_va_sig_inv halign hdec hP hready
    (fun mon s hva hsig hrun hpc hfetch hrel hmon hhw => by
      obtain ⟨hrun', hpc', b', hupd, hmon_upd, hhw_upd, hQ⟩ :=
        hstep mon s hva hsig hrun hpc hfetch hrel hmon hhw
      exact ⟨hrun', hpc', execInstPure_fpcr_eq inst h_not_msr_fpcr, b', hupd, hmon_upd, hhw_upd, hQ⟩)
    h_not_svc hdet hnm

/-- Prove `RawStepAt4` for a non-`SVC #0` instruction (`execInstPure`) from a pure
    `MachineFrag` / `MachineRelProp` frame-preserving update with access to `UserVaMapped s.mem`. -/
theorem rawStepAt4_of_frag_va {word : BitVec 32} {inst : Instr} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hP : P ⊢ ownFrag b)
    (hready : ∀ (mon : Bool) (s : State), UserVaMapped s.mem → s.status = .Running → s.pc = pc →
      Program.pureMem.fetchMem s.mem s.pc = some inst →
      MachineRelProp s b → ExclMonOptRel mon b.exclMon →
      HwMonRel arm64LinuxCpuView s b.hwMon →
      arm64ExclMonReady Program.pureMem s mon)
    (hstep : ∀ (mon : Bool) (s : State), UserVaMapped s.mem → s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      MachineRelProp s b → ExclMonOptRel mon b.exclMon →
      HwMonRel arm64LinuxCpuView s b.hwMon →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
      ∃ b' : MachineFrag,
        (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
        (∀ bf : MachineFrag, ExclMonOptRel mon (b.exclMon • bf.exclMon) →
          ExclMonOptRel (arm64ExclMonNext Program.pureMem s s' mon) (b'.exclMon • bf.exclMon)) ∧
        (∀ bf : MachineFrag, HwMonRel arm64LinuxCpuView s (b.hwMon • bf.hwMon) →
          HwMonRel arm64LinuxCpuView s' (b'.hwMon • bf.hwMon)) ∧
        (ownFrag b' ⊢ Q))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstr inst = true := by rfl)
    (hnm : isMovprfxInstr inst = false := by rfl) :
    RawStepAt4 word pc P Q :=
  rawStepAt4_of_frag_va_sig halign hdec hP
    (fun mon s hva _ hrun hpc hfetch hrel hmon hhw => hready mon s hva hrun hpc hfetch hrel hmon hhw)
    (fun mon s hva _ hrun hpc hfetch hrel hmon hhw => hstep mon s hva hrun hpc hfetch hrel hmon hhw)
    h_not_svc h_not_msr_fpcr hdet hnm

/-- Prove `RawStepAt4` for a non-`SVC #0` instruction (`execInstPure`) from a pure
    `MachineFrag` / `MachineRelProp` frame-preserving update (supporting deterministic,
    existential, and disjunctive postconditions `Q`). -/
theorem rawStepAt4_of_frag {word : BitVec 32} {inst : Instr} {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hP : P ⊢ ownFrag b)
    (hready : ∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchMem s.mem s.pc = some inst →
      MachineRelProp s b → ExclMonOptRel mon b.exclMon →
      HwMonRel arm64LinuxCpuView s b.hwMon →
      arm64ExclMonReady Program.pureMem s mon)
    (hstep : ∀ (mon : Bool) (s : State), s.status = .Running → s.pc = pc →
      Program.pureMem.fetchState s = some inst →
      MachineRelProp s b → ExclMonOptRel mon b.exclMon →
      HwMonRel arm64LinuxCpuView s b.hwMon →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
      ∃ b' : MachineFrag,
        (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
        (∀ bf : MachineFrag, ExclMonOptRel mon (b.exclMon • bf.exclMon) →
          ExclMonOptRel (arm64ExclMonNext Program.pureMem s s' mon) (b'.exclMon • bf.exclMon)) ∧
        (∀ bf : MachineFrag, HwMonRel arm64LinuxCpuView s (b.hwMon • bf.hwMon) →
          HwMonRel arm64LinuxCpuView s' (b'.hwMon • bf.hwMon)) ∧
        (ownFrag b' ⊢ Q))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h)
    (hdet : isDetPureInstr inst = true := by rfl)
    (hnm : isMovprfxInstr inst = false := by rfl) :
    RawStepAt4 word pc P Q :=
  rawStepAt4_of_frag_va halign hdec hP
    (fun mon s _ hrun hpc hfetch hrel hmon hhw => hready mon s hrun hpc hfetch hrel hmon hhw)
    (fun mon s _ hrun hpc hfetch hrel hmon hhw => hstep mon s hrun hpc hfetch hrel hmon hhw)
    h_not_svc h_not_msr_fpcr hdet hnm

/-- Post-`SVC #0` exclusive-monitor & hardware-monitor compatibility condition on `b'`.
    Reduces definitionally to `True` for `fragRegs rb' • ofLinux fPost` / `fragRegs rb'`. -/
def SvcPostMonOk (b' : MachineFrag) : Prop :=
  match b'.exclMon, b'.hwMon with
  | none, ⟨none, none, none, none⟩ => True
  | some (.excl ⟨none⟩), ⟨some (.excl ⟨none⟩), none, none, none⟩ => True
  | some (.excl ⟨some false⟩), ⟨some (.excl ⟨none⟩), none, none, none⟩ => True
  | _, _ =>
    ExclMonOptRel false b'.exclMon ∧
    ExclMonAddrRel none b'.hwMon.exclMonAddr ∧
    b'.hwMon.zvaGranule = none ∧
    b'.hwMon.cacheLine = none ∧
    b'.hwMon.cpuBits = none

private theorem svcPostMonOk_elim {b' : MachineFrag} (h : SvcPostMonOk b') :
    ExclMonOptRel false b'.exclMon ∧
    ExclMonAddrRel none b'.hwMon.exclMonAddr ∧
    b'.hwMon.zvaGranule = none ∧
    b'.hwMon.cacheLine = none ∧
    b'.hwMon.cpuBits = none := by
  unfold SvcPostMonOk at h
  split at h
  · rename_i h1 h2; rw [h1, h2]; exact ⟨trivial, trivial, rfl, rfl, rfl⟩
  · rename_i h1 h2; rw [h1, h2]; exact ⟨trivial, trivial, rfl, rfl, rfl⟩
  · rename_i h1 h2; rw [h1, h2]; exact ⟨rfl, trivial, rfl, rfl, rfl⟩
  · exact h

private theorem hwMonRel_svc_upd {s sRaw : State} {sve' : SveState}
    {b b' bf : MachineFrag}
    (hb_hw : ∃ a, b.hwMon.exclMonAddr = some (.excl ⟨a⟩))
    (haddr' : ExclMonAddrRel none b'.hwMon.exclMonAddr)
    (hzva' : b'.hwMon.zvaGranule = none)
    (hcl' : b'.hwMon.cacheLine = none)
    (hcpu' : b'.hwMon.cpuBits = none)
    (hhw : HwMonRel arm64LinuxCpuView s (b.hwMon • bf.hwMon)) :
    HwMonRel arm64LinuxCpuView { wrapSvcState s sRaw with sve := sve' } (b'.hwMon • bf.hwMon) := by
  rcases hb_hw with ⟨a0, ha0⟩
  rcases hhw with ⟨haddr, hz, hc, hcb⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ExclMonAddrRel _ (b.hwMon.exclMonAddr • bf.hwMon.exclMonAddr) at haddr
    rw [ha0] at haddr
    have hbf : bf.hwMon.exclMonAddr = none := by
      cases h : bf.hwMon.exclMonAddr with
      | none => rfl
      | some e => rw [h] at haddr; exact False.elim haddr
    change ExclMonAddrRel none (b'.hwMon.exclMonAddr • bf.hwMon.exclMonAddr)
    rw [hbf]
    change ExclMonAddrRel none (b'.hwMon.exclMonAddr • Iris.UORA.unit)
    rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
    exact haddr'
  · intro ag hag
    change b'.hwMon.zvaGranule • bf.hwMon.zvaGranule = some ag at hag
    rw [hzva'] at hag
    have hbf : bf.hwMon.zvaGranule = some ag := hag
    dsimp only [arm64LinuxCpuView, wrapSvcState]
    cases hbz : b.hwMon.zvaGranule with
    | none =>
      exact hz ag (by change b.hwMon.zvaGranule • bf.hwMon.zvaGranule = some ag; rw [hbz, hbf]; rfl)
    | some ag0 =>
      have htot := hz (ag0 • ag)
        (by change b.hwMon.zvaGranule • bf.hwMon.zvaGranule = some (ag0 • ag); rw [hbz, hbf]; rfl)
      have hcomm : ag • ag0 = Iris.toAgree ⟨s.zvaGranule⟩ := Iris.ORA.comm.trans htot
      exact agree_eq_of_op_eq_toAgree hcomm
  · intro ag hag
    change b'.hwMon.cacheLine • bf.hwMon.cacheLine = some ag at hag
    rw [hcl'] at hag
    have hbf : bf.hwMon.cacheLine = some ag := hag
    dsimp only [arm64LinuxCpuView, wrapSvcState]
    cases hbc : b.hwMon.cacheLine with
    | none =>
      exact hc ag (by change b.hwMon.cacheLine • bf.hwMon.cacheLine = some ag; rw [hbc, hbf]; rfl)
    | some ag0 =>
      have htot := hc (ag0 • ag)
        (by change b.hwMon.cacheLine • bf.hwMon.cacheLine = some (ag0 • ag); rw [hbc, hbf]; rfl)
      have hcomm : ag • ag0 = Iris.toAgree ⟨s.cacheLine⟩ := Iris.ORA.comm.trans htot
      exact agree_eq_of_op_eq_toAgree hcomm
  · intro ag hag
    change b'.hwMon.cpuBits • bf.hwMon.cpuBits = some ag at hag
    rw [hcpu'] at hag
    have hbf : bf.hwMon.cpuBits = some ag := hag
    dsimp only [arm64LinuxCpuView, wrapSvcState]
    cases hbb : b.hwMon.cpuBits with
    | none =>
      exact hcb ag (by change b.hwMon.cpuBits • bf.hwMon.cpuBits = some ag; rw [hbb, hbf]; rfl)
    | some ag0 =>
      have htot := hcb (ag0 • ag)
        (by change b.hwMon.cpuBits • bf.hwMon.cpuBits = some (ag0 • ag); rw [hbb, hbf]; rfl)
      have hcomm : ag • ag0 = Iris.toAgree ⟨cpuProfileToBits s.cpu⟩ := Iris.ORA.comm.trans htot
      exact agree_eq_of_op_eq_toAgree hcomm

/-- Prove `RawStepAt4` for a relational `SVC #0` syscall over `Syscall.standard` with access to
    both `UserVaMapped s.mem` and `SigStateInv s`, producing a post-fragment `b'` and proof
    `ownFrag b' ⊢ Q` for every possible `sRaw` satisfying `Syscall.standard s sRaw`.
    Totality (`syscall_standard_total`) is handled automatically by `step_exec_rel_mon_raw`. -/
theorem rawStepAt4_of_rel_svc_va_sig {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, UserVaMapped s.mem → SigStateInv s → s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
          SvcPostMonOk b' ∧
          (ownFrag b' ⊢ Q))
    (hb_mon : b.exclMon = some (.excl ⟨none⟩) := by rfl)
    (hb_hw : ∃ a, b.hwMon.exclMonAddr = some (.excl ⟨a⟩) := by exact ⟨none, rfl⟩) :
    RawStepAt4 0xd4000001#32 pc P Q := by
  refine ⟨halign, .system false 0#16, decode_svc0Word, ?_, ?_⟩
  · intro mon s _ _ hfetch
    exact (Iris.BI.pure_intro
      (arm64ExclMonReady_of_not_stx (fetchMem_of_fetchState_some hfetch)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))).trans
      Iris.BIUpdate.intro
  · intro mon s hrun hpc hfetch s' hmstep
    rw [arm64ExclMonNext_svc hfetch]
    have hdrop :
        iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 0xd4000001#32)) ∗ P) ⊢
        iprop(StateInterpMon mon s ∗ ownFrag b) :=
      Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans hP)
    refine hdrop.trans ?_
    have hextract :
        iprop(StateInterpMon mon s ∗ ownFrag b) ⊢
        iprop(⌜UserVaMapped s.mem ∧ SigStateInv s ∧ (s.fpcr = 0#32 ∧ s.sve.pendingMovprfx = none) ∧
          MachineRelProp s b ∧ ExclMonOptRel mon b.exclMon ∧ HwMonRel arm64LinuxCpuView s b.hwMon⌝ ∗
          (StateInterpMon mon s ∗ ownFrag b)) :=
      assert_pure_l (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s b)
    refine hextract.trans ?_
    refine pure_sep_elim_l fun ⟨hva, hsig, ⟨_hfpcr, hmov⟩, hrel_b, _hmon_b, _hhw_b⟩ => ?_
    have hsvc : evalSvcRel Syscall.standard s s' := (step_pureMem_svc_iff hrun hfetch hmov).mp hmstep
    rcases hsvc with ⟨sRaw, sve', hsRaw, hvl, hmp, rfl⟩
    have hsvc' : evalSvcRel Syscall.standard s { wrapSvcState s sRaw with sve := sve' } :=
      ⟨sRaw, sve', hsRaw, hvl, hmp, rfl⟩
    obtain ⟨hrun', hpc', b', hupd, hmon_hw', hQ⟩ := hstep s hva hsig hrun hpc hrel_b sRaw hsRaw
    obtain ⟨hmon', haddr', hzva', hcl', hcpu'⟩ := svcPostMonOk_elim hmon_hw'
    refine (stateInterpOomMon_ownFrag_bupd_update_mon (allowOom := false) (mon := mon) (mon' := false)
      (s' := { wrapSvcState s sRaw with sve := sve' })
      (fun bf hrel => hupd bf hrel)
      (fun bf hmon_bf => by
        rw [hb_mon] at hmon_bf
        obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none hmon_bf
        rw [hbf]
        change ExclMonOptRel false (b'.exclMon • Iris.UORA.unit)
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact hmon')
      (evalSvcRel_standard_userVaMapped hsvc')
      (evalSvcRel_standard_sigStateInv hsvc' hrun')
      (fun h => (evalSvcRel_standard_fpcr_eq hsvc').trans h)
      (fun _ => hmp)
      (fun bf hhw => hwMonRel_svc_upd hb_hw haddr' hzva' hcl' hcpu' hhw)).trans ?_
    apply Iris.BIUpdate.mono
    refine (Iris.BI.sep_mono .rfl hQ).trans ?_
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    exact pure_sep_intro_l ⟨hrun', hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Prove `RawStepAt4Oom` for a relational `SVC #0` syscall over `Syscall.standard` with access to
    both `UserVaMapped s.mem` and `SigStateInv s`, allowing either `.OutOfMemory` termination when
    `allowOom = true` or a normal `.Running` post-fragment transition `b'` entailing `Q`. -/
theorem rawStepAt4Oom_of_rel_svc_va_sig {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ (allowOom : Bool) (s : State),
      UserVaMapped s.mem → SigStateInv s → s.status = .Running → s.pc = pc →
      MachineRelPropOom allowOom s b →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        (allowOom = true ∧ s'.status = .OutOfMemory ∧ s'.mem = s.mem) ∨
        (s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
          ∃ b' : MachineFrag,
            (∀ bf, MachineRelPropOom allowOom s (b • bf) →
              MachineRelPropOom allowOom s' (b' • bf)) ∧
            SvcPostMonOk b' ∧
            (ownFrag b' ⊢ Q)))
    (hb_mon : b.exclMon = some (.excl ⟨none⟩) := by rfl)
    (hb_hw : ∃ a, b.hwMon.exclMonAddr = some (.excl ⟨a⟩) := by exact ⟨none, rfl⟩) :
    RawStepAt4Oom 0xd4000001#32 pc P Q := by
  refine ⟨halign, .system false 0#16, decode_svc0Word, ?_, ?_⟩
  · intro allowOom mon s _ _ hfetch
    exact (Iris.BI.pure_intro
      (arm64ExclMonReady_of_not_stx (fetchMem_of_fetchState_some hfetch)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))).trans
      Iris.BIUpdate.intro
  · intro allowOom mon s hrun hpc hfetch s' hmstep
    rw [arm64ExclMonNext_svc hfetch]
    have hdrop :
        iprop(StateInterpOomMon allowOom mon s ∗ ownFrag (fragCodeAt pc (leBytes32 0xd4000001#32)) ∗ P) ⊢
        iprop(StateInterpOomMon allowOom mon s ∗ ownFrag b) :=
      Iris.BI.sep_mono .rfl (Iris.BI.sep_elim_right.trans hP)
    refine hdrop.trans ?_
    have hextract :
        iprop(StateInterpOomMon allowOom mon s ∗ ownFrag b) ⊢
        iprop(⌜UserVaMapped s.mem ∧ SigStateInv s ∧ (s.fpcr = 0#32 ∧ s.sve.pendingMovprfx = none) ∧
          MachineRelPropOom allowOom s b ∧ ExclMonOptRel mon b.exclMon ∧
          HwMonRel arm64LinuxCpuView s b.hwMon⌝ ∗
          (StateInterpOomMon allowOom mon s ∗ ownFrag b)) :=
      assert_pure_l (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw allowOom mon s b)
    refine hextract.trans ?_
    refine pure_sep_elim_l fun ⟨hva, hsig, ⟨_hfpcr, hmov⟩, hrel_b, _hmon_b, _hhw_b⟩ => ?_
    have hsvc : evalSvcRel Syscall.standard s s' := (step_pureMem_svc_iff hrun hfetch hmov).mp hmstep
    rcases hsvc with ⟨sRaw, sve', hsRaw, hvl, hmp, rfl⟩
    have hsvc' : evalSvcRel Syscall.standard s { wrapSvcState s sRaw with sve := sve' } :=
      ⟨sRaw, sve', hsRaw, hvl, hmp, rfl⟩
    rcases hstep allowOom s hva hsig hrun hpc hrel_b sRaw hsRaw with
      ⟨hallow, hoom, hmem⟩ | ⟨hrun', hpc', b', hupd, hmon_hw', hQ⟩
    · exact (Iris.BI.pure_intro ⟨hallow, hoom, hmem⟩).trans (Iris.BI.or_intro_l.trans Iris.BIUpdate.intro)
    · obtain ⟨hmon', haddr', hzva', hcl', hcpu'⟩ := svcPostMonOk_elim hmon_hw'
      refine (stateInterpOomMon_ownFrag_bupd_update_mon (allowOom := allowOom) (mon := mon) (mon' := false)
        (s' := { wrapSvcState s sRaw with sve := sve' })
        (fun bf hrel => hupd bf hrel)
        (fun bf hmon_bf => by
          rw [hb_mon] at hmon_bf
          obtain ⟨hbf, _⟩ := exclMonOptRel_op_some_frame_none hmon_bf
          rw [hbf]
          change ExclMonOptRel false (b'.exclMon • Iris.UORA.unit)
          rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
          exact hmon')
        (evalSvcRel_standard_userVaMapped hsvc')
        (evalSvcRel_standard_sigStateInv hsvc' hrun')
        (fun h => (evalSvcRel_standard_fpcr_eq hsvc').trans h)
        (fun _ => hmp)
        (fun bf hhw => hwMonRel_svc_upd hb_hw haddr' hzva' hcl' hcpu' hhw)).trans ?_
      apply Iris.BIUpdate.mono
      refine (Iris.BI.sep_mono .rfl hQ).trans ?_
      refine (Iris.BI.exists_intro_trans (pc + 4#64) ?_).trans Iris.BI.or_intro_r
      exact pure_sep_intro_l ⟨hrun', hpc'⟩ (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Prove `RawStepAt4` for a relational `SVC #0` syscall over `Syscall.standard` with access to
    `UserVaMapped s.mem`. -/
theorem rawStepAt4_of_rel_svc_va {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, UserVaMapped s.mem → s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
          SvcPostMonOk b' ∧
          (ownFrag b' ⊢ Q))
    (hb_mon : b.exclMon = some (.excl ⟨none⟩) := by rfl)
    (hb_hw : ∃ a, b.hwMon.exclMonAddr = some (.excl ⟨a⟩) := by exact ⟨none, rfl⟩) :
    RawStepAt4 0xd4000001#32 pc P Q :=
  rawStepAt4_of_rel_svc_va_sig halign hP (fun s hva _ hrun hpc hrel sRaw hsRaw =>
    hstep s hva hrun hpc hrel sRaw hsRaw) hb_mon hb_hw

/-- Prove `RawStepAt4` for a relational `SVC #0` syscall over `Syscall.standard`. -/
theorem rawStepAt4_of_rel_svc {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        s'.status = .Running ∧ s'.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp s' (b' • bf)) ∧
          SvcPostMonOk b' ∧
          (ownFrag b' ⊢ Q))
    (hb_mon : b.exclMon = some (.excl ⟨none⟩) := by rfl)
    (hb_hw : ∃ a, b.hwMon.exclMonAddr = some (.excl ⟨a⟩) := by exact ⟨none, rfl⟩) :
    RawStepAt4 0xd4000001#32 pc P Q :=
  rawStepAt4_of_rel_svc_va halign hP (fun s _ hrun hpc hrel sRaw hsRaw =>
    hstep s hrun hpc hrel sRaw hsRaw) hb_mon hb_hw

/-- Prove `RawStepAt4` for a deterministic `SVC #0` syscall over `Syscall.standard` where every
    relational successor `sRaw` equals `sDet` and `wrapSvcState s sDet = { sDet with exclMon := none }`,
    with access to both `UserVaMapped s.mem` and `SigStateInv s`. -/
theorem rawStepAt4_of_det_svc_va_sig {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, UserVaMapped s.mem → SigStateInv s → s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∃ sDet : State,
        (∀ sRaw, Syscall.standard s sRaw → sRaw = sDet) ∧
        wrapSvcState s sDet = { sDet with exclMon := none } ∧
        sDet.status = .Running ∧ sDet.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp sDet (b' • bf)) ∧
          SvcPostMonOk b' ∧
          (ownFrag b' ⊢ Q))
    (hb_mon : b.exclMon = some (.excl ⟨none⟩) := by rfl)
    (hb_hw : ∃ a, b.hwMon.exclMonAddr = some (.excl ⟨a⟩) := by exact ⟨none, rfl⟩) :
    RawStepAt4 0xd4000001#32 pc P Q :=
  rawStepAt4_of_rel_svc_va_sig halign hP (fun s hva hsig hrun hpc hrel sRaw hsRaw => by
    obtain ⟨sDet, hdet, hwrap, hrun', hpc', b', hupd, hmon', hQ⟩ := hstep s hva hsig hrun hpc hrel
    have hsRaw_eq : sRaw = sDet := hdet sRaw hsRaw
    dsimp only []
    rw [hsRaw_eq, hwrap]
    exact ⟨hrun', hpc', b', hupd, hmon', hQ⟩) hb_mon hb_hw

/-- Prove `RawStepAt4` for a deterministic `SVC #0` syscall over `Syscall.standard` with access to
    `UserVaMapped s.mem`. -/
theorem rawStepAt4_of_det_svc_va {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, UserVaMapped s.mem → s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∃ sDet : State,
        (∀ sRaw, Syscall.standard s sRaw → sRaw = sDet) ∧
        wrapSvcState s sDet = { sDet with exclMon := none } ∧
        sDet.status = .Running ∧ sDet.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp sDet (b' • bf)) ∧
          SvcPostMonOk b' ∧
          (ownFrag b' ⊢ Q))
    (hb_mon : b.exclMon = some (.excl ⟨none⟩) := by rfl)
    (hb_hw : ∃ a, b.hwMon.exclMonAddr = some (.excl ⟨a⟩) := by exact ⟨none, rfl⟩) :
    RawStepAt4 0xd4000001#32 pc P Q :=
  rawStepAt4_of_det_svc_va_sig halign hP (fun s hva _ hrun hpc hrel => hstep s hva hrun hpc hrel) hb_mon hb_hw

/-- Prove `RawStepAt4` for a deterministic `SVC #0` syscall over `Syscall.standard`. -/
theorem rawStepAt4_of_det_svc {pc : BitVec 64}
    {P : Iris.UPred WorldUR} {b : MachineFrag} {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag b)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc →
      MachineRelProp s b →
      ∃ sDet : State,
        (∀ sRaw, Syscall.standard s sRaw → sRaw = sDet) ∧
        wrapSvcState s sDet = { sDet with exclMon := none } ∧
        sDet.status = .Running ∧ sDet.pc = pc + 4#64 ∧
        ∃ b' : MachineFrag,
          (∀ bf, MachineRelProp s (b • bf) → MachineRelProp sDet (b' • bf)) ∧
          SvcPostMonOk b' ∧
          (ownFrag b' ⊢ Q))
    (hb_mon : b.exclMon = some (.excl ⟨none⟩) := by rfl)
    (hb_hw : ∃ a, b.hwMon.exclMonAddr = some (.excl ⟨a⟩) := by exact ⟨none, rfl⟩) :
    RawStepAt4 0xd4000001#32 pc P Q :=
  rawStepAt4_of_det_svc_va halign hP (fun s _ hrun hpc hrel => hstep s hrun hpc hrel) hb_mon hb_hw

/-! ## 1. Shared Byte-Offset Readers & `SVC #0` Helpers -/

theorem syscall_standard_of_find {s sRaw : State} {nr : BitVec 64} {rel : Syscall.SyscallRel}
    (hx8 : s.readReg64 Reg.x8 = nr)
    (hfind : Syscall.standardTable.find? (·.1 == nr) = some (nr, rel)) :
    Syscall.standard s sRaw ↔ rel s sRaw := by
  unfold Syscall.standard Syscall.dispatch
  rw [hx8, hfind]

theorem syscall_standard_of_det_fn {s sRaw : State} {nr : BitVec 64} {hnd : State → State}
    (hx8 : s.readReg64 Reg.x8 = nr)
    (hfind : Syscall.standardTable.find? (·.1 == nr) = some (nr, SvcRel.ofFn hnd))
    (hsRaw : Syscall.standard s sRaw) :
    sRaw = hnd s :=
  (syscall_standard_of_find hx8 hfind).mp hsRaw

theorem wrapSvcState_nomem {s sOut : State}
    (hmem : sOut.mem = s.mem)
    (htpidr : sOut.tpidrEl0 = s.tpidrEl0)
    (hic : sOut.icache = s.icache := by rfl)
    (hcpu : sOut.cpu = s.cpu := by rfl) :
    wrapSvcState s sOut = { sOut with exclMon := none } :=
  wrapSvcState_eq_of_preserves_frozen (fun _ _ => by rw [hmem]) htpidr
    (fun _ _ hs => by rw [hic]; exact hs) hcpu

theorem wrapSvcState_writeBytes {s sOut : State} {ea : BitVec 64} {bs : List (BitVec 8)}
    (hcw : s.mem.canWrite ea bs.length = true)
    (hmem : sOut.mem = s.mem.writeBytes ea bs)
    (htpidr : sOut.tpidrEl0 = s.tpidrEl0)
    (hic : sOut.icache = s.icache := by rfl)
    (hcpu : sOut.cpu = s.cpu := by rfl) :
    wrapSvcState s sOut = { sOut with exclMon := none } :=
  wrapSvcState_eq_of_preserves_frozen
    (fun a hfr => by rw [hmem]; exact writeBytes_preserves_frozen hcw a hfr)
    htpidr (fun _ _ hs => by rw [hic]; exact hs) hcpu

theorem bv_add_ofNat_add_local (base : BitVec 64) (m n : Nat) :
    base + BitVec.ofNat 64 m + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem list_getD_eq_getElem_local {α : Type} (xs : List α) (d : α) (i : Nat)
    (hi : i < xs.length) : xs.getD i d = xs[i]'hi := by
  simp [List.getD, hi]

theorem mem_read8_at_local (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8))
    (hread8 : ∀ (i : Nat) (hi : i < bs.length), m.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi)
    {off : Nat} (hoff : off + 1 ≤ bs.length) :
    m.read8 (ea + BitVec.ofNat 64 off) = bs.getD off 0#8 := by
  rw [hread8 off (by omega), list_getD_eq_getElem_local bs 0#8 off (by omega)]

theorem mem_read16_at_local (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8))
    (hread8 : ∀ (i : Nat) (hi : i < bs.length), m.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi)
    {off : Nat} (hoff : off + 2 ≤ bs.length) :
    m.read16 (ea + BitVec.ofNat 64 off) = word16OfBytesLE bs off := by
  simp only [Mem.read16, word16OfBytesLE]
  have h0 : ea + BitVec.ofNat 64 off + 0#64 = ea + BitVec.ofNat 64 off := BitVec.add_zero _
  have h1 : ea + BitVec.ofNat 64 off + 1#64 = ea + BitVec.ofNat 64 (off + 1) :=
    bv_add_ofNat_add_local ea off 1
  rw [h0, h1, mem_read8_at_local m ea bs hread8 (by omega),
      mem_read8_at_local m ea bs hread8 (by omega)]

theorem mem_read32_at_local (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8))
    (hread8 : ∀ (i : Nat) (hi : i < bs.length), m.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi)
    {off : Nat} (hoff : off + 4 ≤ bs.length) :
    m.read32 (ea + BitVec.ofNat 64 off) = word32OfBytesLE bs off := by
  simp only [Mem.read32, word32OfBytesLE]
  have h0 : ea + BitVec.ofNat 64 off + 0#64 = ea + BitVec.ofNat 64 off := BitVec.add_zero _
  have h1 : ea + BitVec.ofNat 64 off + 1#64 = ea + BitVec.ofNat 64 (off + 1) :=
    bv_add_ofNat_add_local ea off 1
  have h2 : ea + BitVec.ofNat 64 off + 2#64 = ea + BitVec.ofNat 64 (off + 2) :=
    bv_add_ofNat_add_local ea off 2
  have h3 : ea + BitVec.ofNat 64 off + 3#64 = ea + BitVec.ofNat 64 (off + 3) :=
    bv_add_ofNat_add_local ea off 3
  rw [h0, h1, h2, h3,
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega),
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega)]

private theorem append32_4x8_eq_local (hi32 : BitVec 32) (b3 b2 b1 b0 : BitVec 8) :
    (hi32 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64) =
      (hi32 ++ (b3 ++ b2 ++ b1 ++ b0 : BitVec 32)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · simp only [show i - 8 - 8 - 8 < 8 by omega, h32, ↓reduceIte]
  · simp only [show ¬(i < 8) by omega,
               show ¬(i - 8 < 8) by omega,
               show ¬(i - 8 - 8 < 8) by omega,
               show ¬(i - 8 - 8 - 8 < 8) by omega,
               h32, ↓reduceIte]
    exact congrArg hi32.getLsbD (by omega)

theorem mem_read64_at_local (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8))
    (hread8 : ∀ (i : Nat) (hi : i < bs.length), m.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi)
    {off : Nat} (hoff : off + 8 ≤ bs.length) :
    m.read64 (ea + BitVec.ofNat 64 off) = word64OfBytesLE bs off := by
  simp only [Mem.read64, append32_4x8_eq_local ( _ ++ _ ++ _ ++ _ ), word64OfBytesLE, word32OfBytesLE]
  have h0 : ea + BitVec.ofNat 64 off + 0#64 = ea + BitVec.ofNat 64 off := BitVec.add_zero _
  have h1 : ea + BitVec.ofNat 64 off + 1#64 = ea + BitVec.ofNat 64 (off + 1) := bv_add_ofNat_add_local ea off 1
  have h2 : ea + BitVec.ofNat 64 off + 2#64 = ea + BitVec.ofNat 64 (off + 2) := bv_add_ofNat_add_local ea off 2
  have h3 : ea + BitVec.ofNat 64 off + 3#64 = ea + BitVec.ofNat 64 (off + 3) := bv_add_ofNat_add_local ea off 3
  have h4 : ea + BitVec.ofNat 64 off + 4#64 = ea + BitVec.ofNat 64 (off + 4) := bv_add_ofNat_add_local ea off 4
  have h5 : ea + BitVec.ofNat 64 off + 5#64 = ea + BitVec.ofNat 64 (off + 4 + 1) := bv_add_ofNat_add_local ea off 5
  have h6 : ea + BitVec.ofNat 64 off + 6#64 = ea + BitVec.ofNat 64 (off + 4 + 2) := bv_add_ofNat_add_local ea off 6
  have h7 : ea + BitVec.ofNat 64 off + 7#64 = ea + BitVec.ofNat 64 (off + 4 + 3) := bv_add_ofNat_add_local ea off 7
  rw [h0, h1, h2, h3, h4, h5, h6, h7,
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega),
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega),
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega),
      mem_read8_at_local m ea bs hread8 (by omega), mem_read8_at_local m ea bs hread8 (by omega)]

theorem regs_of_fragRegs {s : State} {rb : MachineRegs} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragRegs rb • bf)) :
    MachineRegs.ofState s = rb := by
  have hr : MachineRelProp s (fragRegs rb) := machineRelProp_mono hrel ⟨bf, rfl⟩
  exact hr.1

theorem readReg64_x0 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x0 = rb.x0 := by rw [← h]; rfl
theorem readReg64_x1 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x1 = rb.x1 := by rw [← h]; rfl
theorem readReg64_x2 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x2 = rb.x2 := by rw [← h]; rfl
theorem readReg64_x3 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x3 = rb.x3 := by rw [← h]; rfl
theorem readReg64_x4 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x4 = rb.x4 := by rw [← h]; rfl
theorem readReg64_x5 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x5 = rb.x5 := by rw [← h]; rfl
theorem readReg64_x8 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg64 Reg.x8 = rb.x8 := by rw [← h]; rfl
theorem readReg32_x0 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg32 Reg.x0 = rb.x0.truncate 32 := by
  change (s.readReg64 Reg.x0).truncate 32 = _; rw [readReg64_x0 h]
theorem readReg32_x1 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg32 Reg.x1 = rb.x1.truncate 32 := by
  change (s.readReg64 Reg.x1).truncate 32 = _; rw [readReg64_x1 h]
theorem sp_of_fragRegs {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.sp = rb.sp := by rw [← h]; rfl

private local instance : Std.Associative (α := MachineFrag) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := MachineFrag) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩
private local instance : Std.Associative (α := LinuxMemFrag) Iris.ORA.op := ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := LinuxMemFrag) Iris.ORA.op := ⟨fun _ _ => Iris.ORA.comm⟩

theorem rel_perm {s : State} {f1 f2 : MachineFrag} (h : f1 = f2)
    (hrel : MachineRelProp s f1) : MachineRelProp s f2 := h ▸ hrel

theorem upd_regs {s s' : State} {rb rb' : MachineRegs} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragRegs rb ⊙ bf))
    (hrb' : MachineRegs.ofState s' = rb')
    (hmem : s'.mem = s.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hbrk : s'.brkStart = s.brkStart ∧ s'.brk = s.brk)
    (hphys : s'.physMemAvail = s.physMemAvail)
    (hfs : s'.fs = s.fs)
    (htrace : s'.trace = s.trace)
    (hsa : s'.sigActions = s.sigActions)
    (hsas : s'.sigAltStack = s.sigAltStack)
    (hexcl : s'.exclFails = s.exclFails)
    (hsm : s'.sigMask = s.sigMask := by rfl)
    (hsp : s'.sigPending = s.sigPending := by rfl)
    (hic : ∀ a, (s.icache a).rank ≤ (s'.icache a).rank := by intro _; exact Nat.le_refl _)
    (hstk : s'.os.isStackByte = s.os.isStackByte := by rfl) :
    MachineRelProp s' (fragRegs rb' ⊙ bf) :=
  machineRelProp_update_regs hrb' hmem htpidr hbrk hphys hfs htrace hsa hsas hexcl hrel hsm hsp hic hstk

/-! ## 2. Architecture-Neutral Linux Syscall Bridge (`arm64SyscallEnv` & `rawStepAt4_of_linuxSyscallStep`) -/

/-- Linux AArch64 `LinuxSyscallEnv` connecting `arm64VaSlotConfig` and `Arm64.arm64Abi`. -/
def arm64SyscallEnv : LinuxSyscallEnv where
  cfg := arm64VaSlotConfig
  abi := Arm64.arm64Abi
  vaLimit_eq := by decide
  untag_of_le := fun x hx => untaggedAddr_of_le_userVaLimit hx
  statLen := 128
  length_encodeStat := fun ino inode nlink => by
    cases h : inode.content.kind <;>
      simp [Arm64.encodeLinuxStat, AsmCore.encodeGenericStat, h, leBytes64, leBytes32]
  length_encodeDevStat_pos := fun mode rdev => by
    simp [AsmCore.encodeGenericDevStat, leBytes64, leBytes32]

/-- Extract `AsmCore.SyscallArgs` from an AArch64 `MachineRegs` bank (`X0..X5`, `SP`). -/
def arm64ArgsOfRegs (rb : MachineRegs) : AsmCore.SyscallArgs where
  a0 := rb.x0
  a1 := rb.x1
  a2 := rb.x2
  a3 := rb.x3
  a4 := rb.x4
  a5 := rb.x5
  sp := rb.sp

theorem arm64Args_eq_of_regs {s : State} {rb : MachineRegs}
    (h : MachineRegs.ofState s = rb) :
    Arm64.arm64Args s = arm64ArgsOfRegs rb := by
  subst h
  rfl

/-- `wrapSvcState s sRaw = { sRaw with exclMon := none }` whenever `KeepsFrozen s.mem sRaw.mem`,
    `tpidrEl0`, `cpu`, and already-synced frozen `icache` entries are preserved. -/
theorem wrapSvcState_eq_of_keepsFrozen {s sRaw : State}
    (hf : KeepsFrozen s.mem sRaw.mem)
    (htpidr : sRaw.tpidrEl0 = s.tpidrEl0)
    (hic : ∀ a, (s.mem.perm a).frozen = true → s.icache a = .synced →
      sRaw.icache a = .synced := by intro _ _ h; exact h)
    (hcpu : sRaw.cpu = s.cpu := by rfl) :
    wrapSvcState s sRaw = { sRaw with exclMon := none } :=
  wrapSvcState_eq_of_preserves_frozen hf htpidr hic hcpu

/-- Discharge the `Syscall.standard` dispatch premise for any deterministic `AsmCore.SyscallHandler`
    wrapped by `Arm64.applySyscallResult`. -/
theorem syscall_standard_det_dispatch {nr : BitVec 64} {h : AsmCore.SyscallHandler}
    {hnd : State → State}
    (hfind : Syscall.standardTable.find? (·.1 == nr) = some (nr, SvcRel.ofFn hnd))
    (heq : ∀ s : State, hnd s = Arm64.applySyscallResult s (h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os)) :
    ∀ s s' : State, s.readReg64 .x8 = nr →
      Syscall.standard s s' →
      AsmCore.SyscallHandlerRel.ofFn h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
        (fun r => s' = Arm64.applySyscallResult s r) := fun s s' hx8 hs' => by
  rw [syscall_standard_of_det_fn hx8 hfind hs', heq s]
  rfl

/-- Lift a `LinuxSyscallStep` proved for deterministic `AsmCore.execRead` into `AsmCore.execReadRel`
    whenever `fPre` rules out a `.devUrandom` descriptor on `args.a0`. -/
theorem linuxSyscallStep_execReadRel_of_execRead {env : LinuxSyscallEnv}
    {args : AsmCore.SyscallArgs} {fPre : LinuxMemFrag}
    {onExit : ProcessOutcome → Prop} {onOom : Memory → LinuxOsState → Prop}
    {post : BitVec 64 → LinuxMemFrag → Prop}
    (hnot : ∀ m os, LinuxMemRel env.cfg m os fPre →
      match os.fs.lookupFd (args.a0.truncate 32) with
      | .ok (_, desc) => (desc.kind == .devUrandom) = false
      | _ => True)
    (hs : LinuxSyscallStep env (AsmCore.SyscallHandlerRel.ofFn AsmCore.execRead)
            args fPre onExit onOom post) :
    LinuxSyscallStep env AsmCore.execReadRel args fPre onExit onOom post := by
  intro m os hva hsig hrel
  have hEq : AsmCore.execReadRel env.abi args m os =
      AsmCore.SyscallHandlerRel.ofFn AsmCore.execRead env.abi args m os := by
    funext P
    unfold AsmCore.execReadRel AsmCore.SyscallHandlerRel.ofFn
    have hn := hnot m os hrel
    cases hlu : os.fs.lookupFd (args.a0.truncate 32) with
    | errno _ | trap _ => rfl
    | ok p =>
      rcases p with ⟨_, desc⟩
      rw [hlu] at hn; simp only [hn, Bool.false_eq_true, ↓reduceIte]
  rw [hEq]
  exact hs m os hva hsig hrel

/-- Discharge the `Syscall.standard` dispatch premise for `SYS_READ` (`AsmCore.execReadRel`). -/
theorem syscall_standard_read_dispatch :
    ∀ s s' : State, s.readReg64 .x8 = SYS_READ →
      Syscall.standard s s' →
      AsmCore.execReadRel Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os
        (fun r => s' = Arm64.applySyscallResult s r) := fun s s' hx8 hs' => by
  unfold Syscall.standard Syscall.dispatch at hs'
  rw [hx8] at hs'
  exact hs'

/-- Frame an unused `LinuxMemFrag` on the left of a `LinuxSyscallStep`. -/
theorem linuxSyscallStep_frame_left
    {env : LinuxSyscallEnv} {h : AsmCore.SyscallHandlerRel} {args : AsmCore.SyscallArgs}
    {fFrame fPre : LinuxMemFrag} {onExit : ProcessOutcome → Prop}
    {onOom : Memory → LinuxOsState → Prop} {post : BitVec 64 → LinuxMemFrag → Prop}
    (hs : LinuxSyscallStep env h args fPre onExit onOom post) :
    LinuxSyscallStep env h args (fFrame • fPre) onExit onOom
      (fun ret f => ∃ fPost, f = fFrame • fPost ∧ post ret fPost) := by
  intro m os hva hsig hrel
  have hrelPre : LinuxMemRel env.cfg m os fPre :=
    linuxMemRel_mono_left (by rwa [Iris.ORA.comm] at hrel)
  obtain ⟨htot, hsafety⟩ := hs m os hva hsig hrelPre
  refine ⟨htot, fun P hP => ?_⟩
  obtain ⟨r, hPr, hf, hout⟩ := hsafety P hP
  refine ⟨r, hPr, hf, ?_⟩
  rcases hout with hExit | hOom | ⟨hrun, hwr, hadv, hva', hsig', fPost, hupd, hpost⟩
  · exact Or.inl hExit
  · exact Or.inr (Or.inl hOom)
  · refine Or.inr (Or.inr ⟨hrun, hwr, hadv, hva', hsig', fFrame • fPost, fun frame hfr => ?_,
      fPost, rfl, hpost⟩)
    have hfr' : LinuxMemRel env.cfg m os (fPre • (fFrame • frame)) := by
      have heq : (fFrame • fPre) • frame = fPre • (fFrame • frame) := by ac_rfl
      exact heq ▸ hfr
    have hpost' := hupd (fFrame • frame) hfr'
    have heq' : fPost • (fFrame • frame) = (fFrame • fPost) • frame := by ac_rfl
    exact heq' ▸ hpost'

/-- Lift an architecture-neutral normal-returning `LinuxSyscallStep` over `arm64SyscallEnv` into
    an AArch64 `RawStepAt4` over `Syscall.standard`. -/
theorem rawStepAt4_of_linuxSyscallStep
    {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {pc : BitVec 64} {rb : MachineRegs} {fPre : LinuxMemFrag}
    {postCore : BitVec 64 → LinuxMemFrag → Prop}
    {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = nr)
    (hdisp : ∀ s s' : State, s.readReg64 .x8 = nr →
      Syscall.standard s s' →
      h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os (fun r => s' = Arm64.applySyscallResult s r))
    (hstep : LinuxSyscallStep arm64SyscallEnv h (arm64ArgsOfRegs rb) fPre
      (fun _ => False) (fun _ _ => False) postCore)
    (hpost : ∀ ret fPost, postCore ret fPost →
      ownFrag (fragRegs { rb with x0 := ret } • ofLinux fPost) ⊢ Q)
    (hcodePost : ∀ ret fPost, postCore ret fPost →
      ∀ a ag, fPost.codeMem a = some ag → fPre.codeMem a = some ag := by
      intro _ _ h _ _ hc
      repeat (first | (rcases h with ⟨_, h⟩) | (rcases h with (h | h)))
      all_goals
        subst_vars
        try exact hc
        try simp_all [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit,
          LinuxMemFrag.fragProtNone, LinuxMemFrag.fragLazyFree, LinuxMemFrag.fragAnonRange,
          LinuxMemFrag.fragMappedPageTok, LinuxMemFrag.fragMappedPageRange,
          LinuxMemFrag.fragBrk, LinuxMemFrag.fragPhysMem, LinuxMemFrag.fragVaSlotsAt,
          LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragSigActions, LinuxMemFrag.fragSigAltStack,
          LinuxMemFrag.fragSigMask, LinuxMemFrag.fragSigPending, LinuxMemFrag.fragFdOwn,
          LinuxMemFrag.fragFdCredit, LinuxMemFrag.fragStdin, LinuxMemFrag.fragStdout,
          LinuxMemFrag.fragStderr, LinuxMemFrag.fragFsEntries, LinuxMemFrag.fragFsTree,
          LinuxMemFrag.fragChannelTrace, LinuxMemFrag.fragBrkUnmapped,
          LinuxMemFrag.fragOomAllowed, LinuxMemFrag.fragStrictMode]) :
    RawStepAt4 0xd4000001#32 pc (ownFrag (fragRegs rb • ofLinux fPre)) Q := by
  refine rawStepAt4_of_rel_svc_va_sig halign .rfl
    fun s hva hsig hrun hpc hrel_b sRaw hsRaw => ?_
  have hrb : MachineRegs.ofState s = rb := regs_of_fragRegs hrel_b
  have hlin : LinuxMemRel arm64VaSlotConfig s.mem s.os fPre := by
    have h1 := (machineRelProp_iff_linux s (fragRegs rb • ofLinux fPre)).mp hrel_b
    have h2 := h1.2.2.2.2
    simp only [toLinux_op, toLinux_fragRegs, toLinux_ofLinux, LinuxMemFrag.empty_op] at h2
    exact h2
  have hh := hdisp s sRaw (readReg64_x8 hrb ▸ hnr) hsRaw
  rw [arm64Args_eq_of_regs hrb] at hh
  obtain ⟨_, hsafety⟩ := hstep s.mem s.os hva ((sigStateInv_iff_core s).mp hsig) hlin
  obtain ⟨r, hsRaw_eq, hf, hout⟩ := hsafety _ hh
  rcases hout with ⟨_, _, hFalse⟩ | ⟨_, hFalse⟩ |
      ⟨hrun_r, hwr_r, hadv_r, _hva', _hsig', fPost, hupd, hpost_r⟩
  · exact False.elim hFalse
  · exact False.elim hFalse
  · have hwrap : wrapSvcState s sRaw = { sRaw with exclMon := none } :=
      wrapSvcState_eq_of_keepsFrozen (by rw [hsRaw_eq]; exact hf) (by rw [hsRaw_eq])
        (by rw [hsRaw_eq]; intro _ _ h; exact h) (by rw [hsRaw_eq])
    dsimp only []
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
      machineRelProp_upd_linux hregs' (by rw [hsRaw_eq]) (by rw [hsRaw_eq])
        (by rw [hsRaw_eq]; exact hupd)
        (by rw [hsRaw_eq]; intro _; exact Nat.le_refl _)
        (fun a ag hc => Or.inl (hcodePost r.ret fPost hpost_r a ag hc)),
      trivial,
      hpost r.ret fPost hpost_r⟩

/-- Convenience variant of `rawStepAt4_of_linuxSyscallStep` accepting an arbitrary precondition `P`
    entailing `ownFrag (fragRegs rb • ofLinux fPre)`. -/
theorem rawStepAt4_of_linuxSyscallStep_eq
    {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {pc : BitVec 64} {rb : MachineRegs} {fPre : LinuxMemFrag}
    {postCore : BitVec 64 → LinuxMemFrag → Prop}
    {P Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag (fragRegs rb • ofLinux fPre))
    (hnr : rb.x8 = nr)
    (hdisp : ∀ s s' : State, s.readReg64 .x8 = nr →
      Syscall.standard s s' →
      h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os (fun r => s' = Arm64.applySyscallResult s r))
    (hstep : LinuxSyscallStep arm64SyscallEnv h (arm64ArgsOfRegs rb) fPre
      (fun _ => False) (fun _ _ => False) postCore)
    (hpost : ∀ ret fPost, postCore ret fPost →
      ownFrag (fragRegs { rb with x0 := ret } • ofLinux fPost) ⊢ Q)
    (hcodePost : ∀ ret fPost, postCore ret fPost →
      ∀ a ag, fPost.codeMem a = some ag → fPre.codeMem a = some ag := by
      intro _ _ h _ _ hc
      repeat (first | (rcases h with ⟨_, h⟩) | (rcases h with (h | h)))
      all_goals
        subst_vars
        try exact hc
        try simp_all [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit,
          LinuxMemFrag.fragProtNone, LinuxMemFrag.fragLazyFree, LinuxMemFrag.fragAnonRange,
          LinuxMemFrag.fragMappedPageTok, LinuxMemFrag.fragMappedPageRange,
          LinuxMemFrag.fragBrk, LinuxMemFrag.fragPhysMem, LinuxMemFrag.fragVaSlotsAt,
          LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragSigActions, LinuxMemFrag.fragSigAltStack,
          LinuxMemFrag.fragSigMask, LinuxMemFrag.fragSigPending, LinuxMemFrag.fragFdOwn,
          LinuxMemFrag.fragFdCredit, LinuxMemFrag.fragStdin, LinuxMemFrag.fragStdout,
          LinuxMemFrag.fragStderr, LinuxMemFrag.fragFsEntries, LinuxMemFrag.fragFsTree,
          LinuxMemFrag.fragChannelTrace, LinuxMemFrag.fragBrkUnmapped,
          LinuxMemFrag.fragOomAllowed, LinuxMemFrag.fragStrictMode]) :
    RawStepAt4 0xd4000001#32 pc P Q := by
  have hbase := rawStepAt4_of_linuxSyscallStep halign hnr hdisp hstep hpost hcodePost
  rcases hbase with ⟨hal, inst, hdec, hready, htr⟩
  refine ⟨hal, inst, hdec,
    fun mon s hrun hpc hfetch =>
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hP)).trans (hready mon s hrun hpc hfetch),
    fun mon s hrun hpc hfetch s' hmstep =>
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hP)).trans
        (htr mon s hrun hpc hfetch s' hmstep)⟩

theorem ofLinux_fragOomAllowed :
    ofLinux LinuxMemFrag.fragOomAllowed = fragOomAllowed := rfl

/-- Lift an architecture-neutral `LinuxMemRelOom arm64VaSlotConfig allowOom` frame-preserving
    update to `MachineRelPropOom allowOom`. -/
theorem machineRelPropOom_upd_linux {allowOom : Bool} {s s' : State} {rb rb' : MachineRegs}
    {fPre fPost : LinuxMemFrag}
    (hregs' : MachineRegs.ofState s' = rb')
    (htpidr : s'.tpidrEl0 = s.tpidrEl0)
    (hexcl : s'.exclFails = s.exclFails)
    (hupd : ∀ lbf : LinuxMemFrag,
      LinuxMemRelOom arm64VaSlotConfig allowOom s.mem s.os (fPre • lbf) →
      LinuxMemRelOom arm64VaSlotConfig allowOom s'.mem s'.os (fPost • lbf))
    (hicache : ∀ a, (s.icache a).rank ≤ (s'.icache a).rank := by
      intro _; exact Nat.le_refl _)
    (hcodePost : ∀ a ag, fPost.codeMem a = some ag →
      fPre.codeMem a = some ag ∨ 5 ≤ (s'.icache a).rank := by
      intro a ag h; exact Or.inl (by simp at h)) :
    ∀ bf : MachineFrag,
      MachineRelPropOom allowOom s ((fragRegs rb • ofLinux fPre) • bf) →
      MachineRelPropOom allowOom s' ((fragRegs rb' • ofLinux fPost) • bf) :=
  machineRelPropOomCore_upd_linux arm64LinuxCpuView hregs' htpidr hexcl hupd hicache hcodePost

/-- Lift an architecture-neutral OOM-aware `LinuxSyscallStepOom` over `arm64SyscallEnv` into
    an AArch64 `RawStepAt4Oom` over `Syscall.standard`. -/
theorem rawStepAt4Oom_of_linuxSyscallStepOom
    {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {pc : BitVec 64} {rb : MachineRegs} {fPre : LinuxMemFrag}
    {postCore : BitVec 64 → LinuxMemFrag → Prop}
    {Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = nr)
    (hdisp : ∀ s s' : State, s.readReg64 .x8 = nr →
      Syscall.standard s s' →
      h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os (fun r => s' = Arm64.applySyscallResult s r))
    (hstep : ∀ allowOom : Bool,
      LinuxSyscallStepOom arm64SyscallEnv allowOom h (arm64ArgsOfRegs rb) fPre
        (fun _ => False) (fun _ _ => False) postCore)
    (hpost : ∀ ret fPost, postCore ret fPost →
      ownFrag (fragRegs { rb with x0 := ret } • ofLinux fPost) ⊢ Q)
    (hcodePost : ∀ ret fPost, postCore ret fPost →
      ∀ a ag, fPost.codeMem a = some ag → fPre.codeMem a = some ag := by
      intro _ _ h _ _ hc
      repeat (first | (rcases h with ⟨_, h⟩) | (rcases h with (h | h)))
      all_goals
        subst_vars
        try exact hc
        try simp_all [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit,
          LinuxMemFrag.fragProtNone, LinuxMemFrag.fragLazyFree, LinuxMemFrag.fragAnonRange,
          LinuxMemFrag.fragMappedPageTok, LinuxMemFrag.fragMappedPageRange,
          LinuxMemFrag.fragBrk, LinuxMemFrag.fragPhysMem, LinuxMemFrag.fragVaSlotsAt,
          LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragSigActions, LinuxMemFrag.fragSigAltStack,
          LinuxMemFrag.fragSigMask, LinuxMemFrag.fragSigPending, LinuxMemFrag.fragFdOwn,
          LinuxMemFrag.fragFdCredit, LinuxMemFrag.fragStdin, LinuxMemFrag.fragStdout,
          LinuxMemFrag.fragStderr, LinuxMemFrag.fragFsEntries, LinuxMemFrag.fragFsTree,
          LinuxMemFrag.fragChannelTrace, LinuxMemFrag.fragBrkUnmapped,
          LinuxMemFrag.fragOomAllowed, LinuxMemFrag.fragStrictMode]) :
    RawStepAt4Oom 0xd4000001#32 pc (ownFrag (fragRegs rb • ofLinux fPre)) Q := by
  refine rawStepAt4Oom_of_rel_svc_va_sig halign .rfl
    fun allowOom s hva hsig hrun hpc hrel_b sRaw hsRaw => ?_
  have hrb : MachineRegs.ofState s = rb := by
    have h1 := (machineRelPropOomCore_iff_linux arm64LinuxCpuView allowOom s
      (fragRegs rb • ofLinux fPre)).mp hrel_b
    exact h1.1
  have hlin : LinuxMemRelOom arm64VaSlotConfig allowOom s.mem s.os fPre := by
    have h1 := (machineRelPropOomCore_iff_linux arm64LinuxCpuView allowOom s
      (fragRegs rb • ofLinux fPre)).mp hrel_b
    have h2 := h1.2.2.2.2
    simp only [toLinuxCore_op, toLinuxCore_ofLinuxCore] at h2
    have hfr : toLinuxCore (fragRegs rb) = {} := rfl
    rw [hfr, LinuxMemFrag.empty_op] at h2
    exact h2
  have hh := hdisp s sRaw (readReg64_x8 hrb ▸ hnr) hsRaw
  rw [arm64Args_eq_of_regs hrb] at hh
  obtain ⟨_, hsafety⟩ := hstep allowOom s.mem s.os hva ((sigStateInv_iff_core s).mp hsig) hlin
  obtain ⟨r, hsRaw_eq, hf, hout⟩ := hsafety _ hh
  rcases hout with ⟨_, _, hFalse⟩ | ⟨hoom_r, ⟨hallow, hrmem⟩ | hFalse⟩ |
      ⟨hrun_r, hwr_r, hadv_r, _hva', _hsig', fPost, hupd, hpost_r⟩
  · exact False.elim hFalse
  · refine Or.inl ⟨hallow, ?_, ?_⟩
    · dsimp only [wrapSvcState]
      rw [hsRaw_eq]
      dsimp only [Arm64.applySyscallResult]
      rw [hoom_r]
    · dsimp only [wrapSvcState]
      rw [hsRaw_eq]
      dsimp only [Arm64.applySyscallResult]
      rw [hrmem]
      cases hm : s.mem
      congr 1; funext a; split <;> rfl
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

/-- Convenience variant of `rawStepAt4Oom_of_linuxSyscallStepOom` accepting an arbitrary precondition
    `P` entailing `ownFrag (fragRegs rb • ofLinux fPre)`. -/
theorem rawStepAt4Oom_of_linuxSyscallStepOom_eq
    {nr : BitVec 64} {h : AsmCore.SyscallHandlerRel}
    {pc : BitVec 64} {rb : MachineRegs} {fPre : LinuxMemFrag}
    {postCore : BitVec 64 → LinuxMemFrag → Prop}
    {P Q : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hP : P ⊢ ownFrag (fragRegs rb • ofLinux fPre))
    (hnr : rb.x8 = nr)
    (hdisp : ∀ s s' : State, s.readReg64 .x8 = nr →
      Syscall.standard s s' →
      h Arm64.arm64Abi (Arm64.arm64Args s) s.mem s.os (fun r => s' = Arm64.applySyscallResult s r))
    (hstep : ∀ allowOom : Bool,
      LinuxSyscallStepOom arm64SyscallEnv allowOom h (arm64ArgsOfRegs rb) fPre
        (fun _ => False) (fun _ _ => False) postCore)
    (hpost : ∀ ret fPost, postCore ret fPost →
      ownFrag (fragRegs { rb with x0 := ret } • ofLinux fPost) ⊢ Q)
    (hcodePost : ∀ ret fPost, postCore ret fPost →
      ∀ a ag, fPost.codeMem a = some ag → fPre.codeMem a = some ag := by
      intro _ _ h _ _ hc
      repeat (first | (rcases h with ⟨_, h⟩) | (rcases h with (h | h)))
      all_goals
        subst_vars
        try exact hc
        try simp_all [LinuxMemFrag.op_codeMem, LinuxMemFrag.fragPtsTo, LinuxMemFrag.fragPtsToUninit,
          LinuxMemFrag.fragProtNone, LinuxMemFrag.fragLazyFree, LinuxMemFrag.fragAnonRange,
          LinuxMemFrag.fragMappedPageTok, LinuxMemFrag.fragMappedPageRange,
          LinuxMemFrag.fragBrk, LinuxMemFrag.fragPhysMem, LinuxMemFrag.fragVaSlotsAt,
          LinuxMemFrag.fragVmaTokenAt, LinuxMemFrag.fragSigActions, LinuxMemFrag.fragSigAltStack,
          LinuxMemFrag.fragSigMask, LinuxMemFrag.fragSigPending, LinuxMemFrag.fragFdOwn,
          LinuxMemFrag.fragFdCredit, LinuxMemFrag.fragStdin, LinuxMemFrag.fragStdout,
          LinuxMemFrag.fragStderr, LinuxMemFrag.fragFsEntries, LinuxMemFrag.fragFsTree,
          LinuxMemFrag.fragChannelTrace, LinuxMemFrag.fragBrkUnmapped,
          LinuxMemFrag.fragOomAllowed, LinuxMemFrag.fragStrictMode]) :
    RawStepAt4Oom 0xd4000001#32 pc P Q := by
  have hbase := rawStepAt4Oom_of_linuxSyscallStepOom halign hnr hdisp hstep hpost hcodePost
  rcases hbase with ⟨hal, inst, hdec, hready, htr⟩
  refine ⟨hal, inst, hdec,
    fun allowOom mon s hrun hpc hfetch =>
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hP)).trans
        (hready allowOom mon s hrun hpc hfetch),
    fun allowOom mon s hrun hpc hfetch s' hmstep =>
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hP)).trans
        (htr allowOom mon s hrun hpc hfetch s' hmstep)⟩

/-! ## 3. `SYS_rt_sigaction` (`134`) -/

/-- `SYS_rt_sigaction` (`134`) query with `act = 0` and `oldact = 0` (`sigsetsize = 8`). -/
theorem step_sys_rt_sigaction_query_null_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      (ownFrag (fragRegs rb))
      (ownFrag (fragRegs { rb with x0 := 0#64 })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq (fPre := {}) halign
    (by simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]; exact Iris.BI.sep_emp.mpr)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_query_null hsig_pos hsig_le hact hold hsz)
    (fun ret fPost ⟨hret, hf⟩ => by
      subst hret; subst hf
      simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]
      exact Iris.BI.sep_emp.mp)

/-- `SYS_rt_sigaction` (`134`) with non-null `act` (`rb.x1 ≠ 0`), null `oldact` (`rb.x2 = 0`), and
    `sigsetsize = 8`: installs `evalRtSigactionUpdate actBs` in `fragSigActions` and returns `0`.
    Does not require `fragSigPending` when `signum ≠ SIGABRT` or `handler ≠ SIG_IGN`. -/
theorem step_sys_rt_sigaction_set_null_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnoflush : rb.x0.truncate 32 ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide) | assumption) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigActions
              (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs))) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs)) := by
  have _ := hact_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_set_null hact_ne hvalid hold hsz hnoflush)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigaction` (`134`) with non-null `act` (`rb.x1 ≠ 0`), non-null `oldact` (`rb.x2 ≠ 0`),
    and `sigsetsize = 8`: installs `evalRtSigactionUpdate actBs` in `fragSigActions`, writes the
    previous 32-byte `struct k_sigaction` into `oldact`, and returns `0`. -/
theorem step_sys_rt_sigaction_set_old_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64)
    (hnoflush : rb.x0.truncate 32 ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide) | assumption) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs) ∗ ownFrag (fragPtsToUninit rb.x2 32))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigActions
              (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs))) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs) ∗
            ownFrag (fragPtsTo rb.x2 (.own 1) (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  have _ := hact_nowrap
  have _ := hold_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsTo,
          ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_set_old hact_ne hvalid hold_ne hsz hnoflush)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigaction` (`134`) query with `act = 0`, non-null `oldact` (`rb.x2 ≠ 0`), and
    `sigsetsize = 8`, writing some 32-byte `SigAction.toBytes oldSa` without requiring
    `fragSigActions`. -/
theorem step_sys_rt_sigaction_query_old_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x2 32))
      iprop(∃ oldSa : SigAction,
        ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
        ownFrag (fragPtsTo rb.x2 (.own 1) (SigAction.toBytes oldSa))) := by
  have _ := hold_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_query_old hsig_pos hsig_le hact hold_ne hsz)
    (by rintro ret fPost ⟨rfl, oldSa, rfl⟩
        refine Iris.BI.exists_intro_trans oldSa ?_
        simp only [ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigaction` (`134`) query with `act = 0`, non-null `oldact` (`rb.x2 ≠ 0`), and
    `sigsetsize = 8` while owning `fragSigActions acts`: writes the exact recorded
    `SigAction.toBytes (acts signum)` into `oldact`. -/
theorem step_sys_rt_sigaction_query_old_own_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragPtsToUninit rb.x2 32))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragPtsTo rb.x2 (.own 1) (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  have _ := hold_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsToUninit, ownFrag_op]
        exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_query_old_own hsig_pos hsig_le hact hold_ne hsz)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-! ## 4. `SYS_sigaltstack` (`132`) -/

/-- `SYS_sigaltstack` (`132`) query with `uss = 0` and `uoss = 0`. -/
theorem step_sys_sigaltstack_query_null_raw {pc : BitVec 64} {rb : MachineRegs}
    {sas : SigAltStack}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss : rb.x0 = 0#64)
    (huoss : rb.x1 = 0#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigAltStack sas))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigAltStack sas)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq
    (fPre := LinuxMemFrag.fragSigAltStack sas • {}) halign
    (by simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_unit, ownFrag_op, ownFrag_unit]
        exact Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mpr)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxSyscallStep_frame_left (linuxStep_sigaltstack_query_null huss huoss))
    (fun ret fPost ⟨fInner, hf, hret, hfInner⟩ => by
      subst hret; subst hfInner; subst hf
      simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_unit, ownFrag_op, ownFrag_unit]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp)

/-- `SYS_sigaltstack` (`132`) query with `uss = 0` and non-null `uoss` (`rb.x1 ≠ 0`), writing
    `sas.toBytes rb.sp` into `uoss`. -/
theorem step_sys_sigaltstack_query_uoss_raw {pc : BitVec 64} {rb : MachineRegs}
    {sas : SigAltStack}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss : rb.x0 = 0#64)
    (huoss_ne : rb.x1 ≠ 0#64)
    (huoss_nowrap : rb.x1.toNat + 24 ≤ 2 ^ 64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigAltStack sas) ∗
            ownFrag (fragPtsToUninit rb.x1 24))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigAltStack sas) ∗
            ownFrag (fragPtsTo rb.x1 (.own 1) (sas.toBytes rb.sp))) := by
  have _ := huoss_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsToUninit, ownFrag_op]
        exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_sigaltstack_query_uoss huss huoss_ne)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_sigaltstack` (`132`) with non-null `uss` (`rb.x0 ≠ 0`) and null `uoss` (`rb.x1 = 0`):
    updates `fragSigAltStack` to `evalSigAltStackUpdate ussBs` and returns `0`. -/
theorem step_sys_sigaltstack_set_null_raw {pc : BitVec 64} {rb : MachineRegs}
    {sas : SigAltStack} {dq : Iris.DFrac} {ussBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss_ne : rb.x0 ≠ 0#64)
    (huss_nowrap : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (hvalid : ValidSigAltStackSet sas rb.sp ussBs)
    (huoss : rb.x1 = 0#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigAltStack sas) ∗
            ownFrag (fragPtsTo rb.x0 dq ussBs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigAltStack (evalSigAltStackUpdate ussBs)) ∗
            ownFrag (fragPtsTo rb.x0 dq ussBs)) := by
  have _ := huss_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_sigaltstack_set_null huss_ne hvalid huoss)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_sigaltstack` (`132`) with non-null `uss` (`rb.x0 ≠ 0`) and non-null `uoss` (`rb.x1 ≠ 0`):
    writes the previous `sas.toBytes rb.sp` into `uoss`, updates `fragSigAltStack` to
    `evalSigAltStackUpdate ussBs`, and returns `0`. -/
theorem step_sys_sigaltstack_set_uoss_raw {pc : BitVec 64} {rb : MachineRegs}
    {sas : SigAltStack} {dq : Iris.DFrac} {ussBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss_ne : rb.x0 ≠ 0#64)
    (huss_nowrap : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (hvalid : ValidSigAltStackSet sas rb.sp ussBs)
    (huoss_ne : rb.x1 ≠ 0#64)
    (huoss_nowrap : rb.x1.toNat + 24 ≤ 2 ^ 64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigAltStack sas) ∗
            ownFrag (fragPtsTo rb.x0 dq ussBs) ∗ ownFrag (fragPtsToUninit rb.x1 24))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigAltStack (evalSigAltStackUpdate ussBs)) ∗
            ownFrag (fragPtsTo rb.x0 dq ussBs) ∗
            ownFrag (fragPtsTo rb.x1 (.own 1) (sas.toBytes rb.sp))) := by
  have _ := huss_nowrap
  have _ := huoss_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsTo,
          ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_sigaltstack_set_uoss huss_ne hvalid huoss_ne)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigAltStack, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-! ## 5. Signal Mask, Pending Signals, & Blocked `tkill`/`tgkill` -/

/-- `SYS_rt_sigaction` (`134`) with non-null `act`, null `oldact`, and `sigsetsize = 8` while
    owning `fragSigPending pend` (handles `SIG_IGN` pending-`SIGABRT` flushing). -/
theorem step_sys_rt_sigaction_set_null_pending_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {pend : BitVec 64} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigPending pend) ∗ ownFrag (fragPtsTo rb.x1 dq actBs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigActions
              (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs))) ∗
            ownFrag (fragSigPending (evalRtSigactionPending (rb.x0.truncate 32) pend actBs)) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs)) := by
  have _ := hact_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_set_null_pending hact_ne hvalid hold hsz)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigaction` (`134`) with non-null `act`, non-null `oldact`, and `sigsetsize = 8` while
    owning `fragSigPending pend`. -/
theorem step_sys_rt_sigaction_set_old_pending_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {pend : BitVec 64} {dq : Iris.DFrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigPending pend) ∗ ownFrag (fragPtsTo rb.x1 dq actBs) ∗
            ownFrag (fragPtsToUninit rb.x2 32))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigActions
              (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs))) ∗
            ownFrag (fragSigPending (evalRtSigactionPending (rb.x0.truncate 32) pend actBs)) ∗
            ownFrag (fragPtsTo rb.x1 dq actBs) ∗
            ownFrag (fragPtsTo rb.x2 (.own 1) (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  have _ := hact_nowrap
  have _ := hold_nowrap
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigaction_set_old_pending hact_ne hvalid hold_ne hsz)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigprocmask` (`135`) query (`set = 0`, `oldset ≠ 0`, `sigsetsize = 8`) writing some
    8-byte `leBytes64 mask` into `oldset` without requiring `sigMaskOwn` or `sigPendingOwn`. -/
theorem step_sys_rt_sigprocmask_query_old_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x2 8))
      iprop(∃ mask : BitVec 64,
        ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
        ownFrag (fragPtsTo rb.x2 (.own 1) (leBytes64 mask))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigprocmask_query_old hset hold_ne hsz)
    (fun ret fPost ⟨hret, mask, hf⟩ => by
      subst hret; subst hf
      refine Iris.BI.exists_intro_trans mask ?_
      simp only [ofLinux_fragPtsTo, ownFrag_op]
      exact .rfl)

/-- `SYS_rt_sigprocmask` (`135`) query (`set = 0`, `oldset ≠ 0`, `sigsetsize = 8`) while owning
    `fragSigMask mask`. -/
theorem step_sys_rt_sigprocmask_query_old_own_raw {pc : BitVec 64} {rb : MachineRegs}
    {mask : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigMask mask) ∗ ownFrag (fragPtsToUninit rb.x2 8))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigMask mask) ∗
            ownFrag (fragPtsTo rb.x2 (.own 1) (leBytes64 mask))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragPtsToUninit, ownFrag_op]
        exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigprocmask_query_old_own hset hold_ne hsz)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigprocmask` (`135`) update (`set ≠ 0`, `oldset = 0`, `sigsetsize = 8`) when no
    pending signal becomes deliverable (`(pend &&& ~~~newMask) = 0#64`). -/
theorem step_sys_rt_sigprocmask_set_mask_raw {pc : BitVec 64} {rb : MachineRegs}
    {mask pend : BitVec 64} {dq : Iris.DFrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnodeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = 0#64 := by
      first | simp | decide | assumption) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigMask mask) ∗
            ownFrag (fragSigPending pend) ∗ ownFrag (fragPtsTo rb.x1 dq setBs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigMask (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs)) ∗
            ownFrag (fragSigPending pend) ∗
            ownFrag (fragPtsTo rb.x1 dq setBs)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigprocmask_set_mask hhow hset_ne hset_len hold hsz hnodeliv)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigprocmask` (`135`) update (`set ≠ 0`, `oldset ≠ 0`, `sigsetsize = 8`) when no
    pending signal becomes deliverable (`(pend &&& ~~~newMask) = 0#64`), writing `leBytes64 mask`
    to `rb.x2` and updating `sigMaskOwn`. -/
theorem step_sys_rt_sigprocmask_set_mask_old_raw {pc : BitVec 64} {rb : MachineRegs}
    {mask pend : BitVec 64} {dq : Iris.DFrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64)
    (hnodeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = 0#64 := by
      first | simp | decide | assumption) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigMask mask) ∗
            ownFrag (fragSigPending pend) ∗ ownFrag (fragPtsTo rb.x1 dq setBs) ∗
            ownFrag (fragPtsToUninit rb.x2 8))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigMask (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs)) ∗
            ownFrag (fragSigPending pend) ∗
            ownFrag (fragPtsTo rb.x1 dq setBs) ∗
            ownFrag (fragPtsTo rb.x2 (.own 1) (leBytes64 mask))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigprocmask_set_mask_old hhow hset_ne hset_len hold_ne hsz hnodeliv)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragSigPending,
          ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_rt_sigprocmask` (`135`) `SIG_UNBLOCK` (`how = 1`) with `set ≠ 0`, `oldset = 0` on a set
    that does not clear `SIGABRT_BIT` (`(word64OfBytesLE setBs 0 &&& SIGABRT_BIT) = 0#64`):
    updates `sigMaskOwn` without requiring `sigPendingOwn` (via `SigStateInv`). -/
theorem step_sys_rt_sigprocmask_unblock_nonabrt_raw {pc : BitVec 64} {rb : MachineRegs}
    {mask : BitVec 64} {dq : Iris.DFrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : rb.x0.truncate 32 = 1#32)
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnoabrt : (word64OfBytesLE setBs 0 &&& SIGABRT_BIT) = 0#64 := by decide) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigMask mask) ∗ ownFrag (fragPtsTo rb.x1 dq setBs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragSigMask ((mask &&& ~~~word64OfBytesLE setBs 0) &&& ~~~SIG_UNBLOCKABLE_MASK)) ∗
            ownFrag (fragPtsTo rb.x1 dq setBs)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_rt_sigprocmask_unblock_nonabrt hhow hset_ne hset_len hold hsz hnoabrt)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragSigMask, ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_tkill` (`130`) targeting `tid = 1` with `sig = SIGABRT` (`6`) when `SIGABRT` has `SIG_DFL`
    disposition and is blocked (`(mask &&& SIGABRT_BIT) ≠ 0#64`): queues `SIGABRT_BIT` in
    `sigPendingOwn`, returns `0#64` in `x0`, and advances PC by 4. -/
theorem step_sys_tkill_sigabrt_blocked_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TKILL)
    (htid : rb.x0.truncate 32 = 1#32)
    (hsig : rb.x1.truncate 32 = LINUX_SIGABRT)
    (_hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hblk : (mask &&& SIGABRT_BIT) ≠ 0#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigMask mask) ∗ ownFrag (fragSigPending pend))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigMask mask) ∗ ownFrag (fragSigPending (pend ||| SIGABRT_BIT))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq
    (fPre := LinuxMemFrag.fragSigActions acts •
      (LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragSigPending pend)) halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigMask,
          ofLinux_fragSigPending, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxSyscallStep_frame_left (linuxStep_tkill_sigabrt_blocked htid hsig hblk))
    (fun ret fPost ⟨fInner, hf, hret, hfInner⟩ => by
      subst hret; subst hfInner; subst hf
      simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigMask,
        ofLinux_fragSigPending, ownFrag_op]
      exact .rfl)

/-- `SYS_tgkill` (`131`) targeting `tgid = 1`, `tid = 1` with `sig = SIGABRT` (`6`) when `SIGABRT`
    has `SIG_DFL` disposition and is blocked (`(mask &&& SIGABRT_BIT) ≠ 0#64`). -/
theorem step_sys_tgkill_sigabrt_blocked_raw {pc : BitVec 64} {rb : MachineRegs}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TGKILL)
    (htgid : rb.x0.truncate 32 = 1#32)
    (htid : rb.x1.truncate 32 = 1#32)
    (hsig : rb.x2.truncate 32 = LINUX_SIGABRT)
    (_hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hblk : (mask &&& SIGABRT_BIT) ≠ 0#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigMask mask) ∗ ownFrag (fragSigPending pend))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragSigActions acts) ∗
            ownFrag (fragSigMask mask) ∗ ownFrag (fragSigPending (pend ||| SIGABRT_BIT))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq
    (fPre := LinuxMemFrag.fragSigActions acts •
      (LinuxMemFrag.fragSigMask mask • LinuxMemFrag.fragSigPending pend)) halign
    (by simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigMask,
          ofLinux_fragSigPending, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxSyscallStep_frame_left (linuxStep_tgkill_sigabrt_blocked htgid htid hsig hblk))
    (fun ret fPost ⟨fInner, hf, hret, hfInner⟩ => by
      subst hret; subst hfInner; subst hf
      simp only [ofLinux_op, ofLinux_fragSigActions, ofLinux_fragSigMask,
        ofLinux_fragSigPending, ownFrag_op]
      exact .rfl)

end AtomSep
