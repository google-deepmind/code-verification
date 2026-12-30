/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.World
public import ProofLib.Core.ModelCore
public import ProofLib.Core.ModelEffectsCore
public import ProofLib.Arm64.Process.MtCompat
public import Iris.BI.DerivedLaws
import ProofLib.Arm64.Core.Model
import ProofLib.Arm64.Core.ModelEffects

/-!
# Batch `stdin`-Witnessing `SYS_exit` / `SYS_exit_group` Step Rules (`ProofLib.Core.ModelStdinExit`)

- **Layer / Role**: Internal engine model leaf (`ProofLib:Proof`, extending `ProofLib.Core.Model`
  and `ProofLib.Core.ModelEffects` via private imports only).
- **Purpose**: Provides batch-mode `SYS_exit` (`93`) and `SYS_exit_group` (`94`) operational step
  rules (`step_sys_exit_stdin`, `step_sys_exit_stdin_tree`, `step_sys_exit_eff_obs_stdin`, and
  `step_sys_exit_eff_obs_stdin_tree`) that additionally consume `fragStdin rem` and deliver
  `fs.unreadStdin = rem` alongside `stdout`, `stderr`, and filesystem ownership into `onExit`.
-/

set_option autoImplicit false

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

/-- Extract `s.fs.unreadStdin = rem` from batch `fragStdin rem` ownership. -/
private theorem unreadStdin_of_fragStdin {s : State} {rem : List (BitVec 8)}
    (hrel : MachineRelProp s (fragStdin rem)) :
    s.fs.unreadStdin = rem := by
  have hlin := ((machineRelProp_iff_linux s (fragStdin rem)).mp hrel).2.2.2.2
  have hstdin : StdinViewRel s.os none (.batch rem) := hlin.2.2.2.2.2.2.2.1
  obtain ⟨_, _, pos, _, hpos, hq, hdrop⟩ := hstdin
  simp only [FsState.unreadStdin, FsState.allStdin, CpuState.fs,
    FsState.stdinQueue, FsState.stdinPos, FsState.stdin] at hq hpos hdrop ⊢
  simp only [hq, List.flatten_nil, List.append_nil, hpos, hdrop]

private theorem instEffects_svc0_local (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  unfold instEffects
  cases s.dit <;> rfl

/-- Shared Strict / OOM / OOM-partial `ExecAtEffRaw` closure from a single-step exiting witness. -/
private theorem execAtEffRaw_of_frag_exit
    {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {fAll : MachineFrag} [FragOomNeutral fAll]
    {fObs : EffFrag} {Pobs : List Effect → Prop}
    (hobs : EffExitObsRawCore fObs Pobs)
    (hready : ∀ (mon : Bool) (s : State),
      s.status = .Running → s.pc = pc → MachineRelProp s fAll →
      arm64ExclMonReady Program.pureMem s mon)
    (hexit_step : ∀ (s : State) (eff0 : List Effect),
      s.status = .Running → s.pc = pc → s.sve.pendingMovprfx = none → MachineRelProp s fAll → Pobs eff0 →
      ∀ s', Step Program.pureMem s s' →
        ∃ code, s'.status = .Exited code ∧
          onExit (ProcessOutcome.ofState code s') (eff0 ++ stepEffects Program.pureMem s s')) :
    iprop(ownFrag fAll ∗ ownEffFrag fObs) ⊢
      ExecAtEffRawCore
        ({ view := arm64LinuxCpuView
           statePc := fun s : State => s.pc
           stateDit := fun s : State => s.dit
           exclMonReady := arm64ExclMonReady Program.pureMem
           exclMonNext := arm64ExclMonNext Program.pureMem
           stepRel := Step Program.pureMem
           stepEffects := Arm64.stepEffects Program.pureMem } :
          LinuxEffArch State MachineRegs RegWidth)
        onExit pc := by
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff0 => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun synced => ?_
    refine Iris.BI.forall_intro fun mon => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hcomb :
        iprop(((ownFrag fAll ∗ ownEffFrag fObs) ∗
          ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff0 = traceEffectsCore (Arm64.stepEffects Program.pureMem) tr)⌝) ∗
          (StateInterpMon mon s ∗ StopTraceEffInterpMonCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon synced)) ⊢
        iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff0 = traceEffectsCore (Arm64.stepEffects Program.pureMem) tr)⌝ ∗
          ((StateInterpMon mon s ∗ ownFrag fAll) ∗
           (StopTraceEffInterpMonCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon synced ∗ ownEffFrag fObs))) := by
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine Iris.BI.sep_mono .rfl ?_
      refine Iris.BI.sep_symm.trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
      refine Iris.BI.sep_symm.trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
    refine hcomb.trans ?_
    refine pure_sep_elim_l fun ⟨hrun, hpc, _, _⟩ => ?_
    refine (Iris.BI.sep_mono (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s fAll)
      (stopTraceEffInterpMonCore_ownEffFrag_extract arm64LinuxCpuView RegWidth box.val tr eff0 s.dit memCap fObs
        (fun hr => hobs.extract eff0 s.dit memCap synced hr) horizon)).trans ?_
    refine pure_sep_elim_l fun ⟨_, _, ⟨_, hmov⟩, hrel, _, _⟩ => ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
    intro hpobs
    refine SafeRunTraceEffMonCore.step hrun (hready mon s hrun hpc hrel) (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
    obtain ⟨_, hst, hout⟩ := hexit_step s eff0 hrun hpc hmov hrel hpobs s' hstep
    exact SafeRunTraceEffMonCore.exited hst hout
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun dmBox => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl sep_elim_l_core)).trans ?_
      have hcomb :
          iprop(((ownFrag fAll ∗ ownEffFrag fObs) ∗
            ⌜s.status = .Running ∧ s.pc = pc⌝) ∗
            (StateInterpOomMon true mon s ∗ StopTraceEffInterpOomMonCore arm64LinuxCpuView RegWidth oomBox.val true eff0 s.dit memCap dmBox.val)) ⊢
          iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
            ((StateInterpOomMon true mon s ∗ ownFrag fAll) ∗
             (StopTraceEffInterpOomMonCore arm64LinuxCpuView RegWidth oomBox.val true eff0 s.dit memCap dmBox.val ∗ ownEffFrag fObs))) := by
        refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
        refine Iris.BI.sep_mono .rfl ?_
        refine Iris.BI.sep_symm.trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
      refine hcomb.trans ?_
      refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
      refine (Iris.BI.sep_mono (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw true mon s fAll)
        (stopTraceEffInterpOomMonCore_ownEffFrag_extract arm64LinuxCpuView RegWidth oomBox.val eff0 s.dit memCap fObs
          (fun hr => hobs.extract eff0 s.dit memCap false hr) dmBox.val)).trans ?_
      refine pure_sep_elim_l fun ⟨_, _, ⟨_, hmov⟩, hrel_oom, _, _⟩ => ?_
      refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
      intro hpobs
      have hrel : MachineRelProp s fAll := by
        have h := machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_oom
        rwa [stripOom_of_neutral] at h
      refine SafeRunEffOomInvOrMonCore.step hrun (hready mon s hrun hpc hrel) (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
      obtain ⟨_, hst, hout⟩ := hexit_step s eff0 hrun hpc hmov hrel hpobs s' hstep
      exact SafeRunEffOomInvOrMonCore.exited hst hout
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun mon => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have hcomb :
          iprop(((ownFrag fAll ∗ ownEffFrag fObs) ∗
            ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOomMon true mon s ∗ StopTraceEffInterpMonCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon)) ⊢
          iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ ∗
            ((StateInterpOomMon true mon s ∗ ownFrag fAll) ∗
             (StopTraceEffInterpMonCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon ∗ ownEffFrag fObs))) := by
        refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
        refine Iris.BI.sep_mono .rfl ?_
        refine Iris.BI.sep_symm.trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
        refine Iris.BI.sep_symm.trans ?_
        refine Iris.BI.sep_assoc.mp.trans ?_
        exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
      refine hcomb.trans ?_
      refine pure_sep_elim_l fun ⟨hrun, hpc, _⟩ => ?_
      refine (Iris.BI.sep_mono (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw true mon s fAll)
        (stopTraceEffInterpMonCore_ownEffFrag_extract arm64LinuxCpuView RegWidth box.val tr eff0 s.dit memCap fObs
          (fun hr => hobs.extract eff0 s.dit memCap false hr) horizon)).trans ?_
      refine pure_sep_elim_l fun ⟨_, _, ⟨_, hmov⟩, hrel_oom, _, _⟩ => ?_
      refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
      intro hpobs
      have hrel : MachineRelProp s fAll := by
        have h := machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_oom
        rwa [stripOom_of_neutral] at h
      refine SafeRunTraceEffOomMonCore.step hrun (hready mon s hrun hpc hrel) (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
      obtain ⟨_, hst, hout⟩ := hexit_step s eff0 hrun hpc hmov hrel hpobs s' hstep
      exact SafeRunTraceEffOomMonCore.exited hst hout

/-- `SYS_exit` (`93`) and `SYS_exit_group` (`94`) terminating execution while witnessing remaining
    batch `stdin` bytes (`fragStdin rem` → `fs.unreadStdin = rem`) alongside `stdout`, `stderr`,
    and `fragFsEntries dq entries`. -/
public theorem step_sys_exit_stdin
    {opLaws : MachineOpLaws singleArm64Machine}
    {hstep : ∀ {s : State}, s.status = .Running → ∃ s', Step Program.pureMem s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac}
    {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.entries = entries → fs.unreadStdin = rem →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes,
               stderr := errBytes, fs := fs }) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 0xd4000001#32)) ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragStdin rem) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dq entries)) ⊢
      ExecAtRawCore
        ({ view := arm64LinuxCpuView
           statePc := fun s : State => s.pc
           stateDit := fun s : State => s.dit
           exclMonReady := arm64ExclMonReady Program.pureMem
           exclMonNext := arm64ExclMonNext Program.pureMem
           opLaws := opLaws
           step_exists_of_running := @hstep } : LinuxModelArch singleArm64Machine MachineRegs RegWidth)
        onExit pc := by
  apply execAtRawCore_of_safeRunMon
    (A := ({ view := arm64LinuxCpuView
             statePc := fun s : State => s.pc
             stateDit := fun s : State => s.dit
             exclMonReady := arm64ExclMonReady Program.pureMem
             exclMonNext := arm64ExclMonNext Program.pureMem
             opLaws := opLaws
             step_exists_of_running := @hstep } : LinuxModelArch singleArm64Machine MachineRegs RegWidth))
  refine Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragStdin rem) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dq entries)) ∗
        ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ StateInterpMon mon s) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
        (StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word) •
          (fragRegs rb • (fragStdin rem •
            (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries))))))) := by
    rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
  refine (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s _).trans ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  intro ⟨_, _, ⟨_, hmov⟩, hrel, _, _⟩
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 : MachineRelProp s (fragRegs rb • (fragStdin rem •
      (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)))) :=
    machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb :=
    (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest_in_all : MachineRelProp s (fragStdin rem •
      (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries))) :=
    machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  have hrest_in : MachineRelProp s (fragStdin rem) :=
    machineRelProp_mono hrest_in_all ⟨_, rfl⟩
  have hunread : s.fs.unreadStdin = rem := unreadStdin_of_fragStdin hrest_in
  have hrest2 : MachineRelProp s (fragStdout outBytes •
      (fragStderr errBytes • fragFsEntries dq entries)) :=
    machineRelProp_mono hrest_in_all ⟨_, Iris.ORA.comm⟩
  have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
    (exclOptRel_op_some_frame_none
      (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries) |>
        fun _ => hrest2.2.2.2.2.2.2.2.2.2.2.1)).2.2.2
  have hrest3 : MachineRelProp s (fragStderr errBytes • fragFsEntries dq entries) :=
    machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
  have herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes :=
    (exclOptRel_op_some_frame_none hrest3.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
  have hrest4 : MachineRelProp s (fragFsEntries dq entries) :=
    machineRelProp_mono hrest3 ⟨_, Iris.ORA.comm⟩
  have hent : s.fs.entries = entries := by
    rcases hrest4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _⟩
    obtain ⟨_, v, hag, hrelv⟩ := hr_fs4
    cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    exact hrelv.1
  have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact hr_code)
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
  have hstd : ∀ sRaw, Syscall.standard s sRaw → sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := by
    intro sRaw hrel
    have hd : Syscall.standard s sRaw ↔ sRaw = execExit s := by
      unfold Syscall.standard Syscall.dispatch
      rcases hnr with h | h <;> (rw [hx8, h]; rfl)
    rw [hd.mp hrel, execExit, AsmCore.execExit]; dsimp only; rw [hx0]; rfl
  refine SafeRunMonCore.step hrun (by simp [arm64ExclMonReady, hfetch]) (step_pureMem_exists_of_running hrun) fun s' hstep' => ?_
  obtain ⟨sRaw, sve', hsRaw, _, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch hmov).mp hstep'
  have hsRaw_eq : sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := hstd sRaw hsRaw
  have hwrap : wrapSvcState s sRaw = { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } := by
    rw [hsRaw_eq]
    exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
  rw [hwrap]
  refine SafeRunMonCore.exited rfl ?_
  show onExit (ProcessOutcome.ofState (rb.x0 &&& 0xff#64)
    { { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' })
  have htr : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).trace =
      s.trace := rfl
  have hfs : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).fs =
      s.fs := rfl
  simp only [ProcessOutcome.ofState, htr, hfs, hout, herr]
  exact hexit s.fs hent hunread

/-- `SYS_exit` (`93`) and `SYS_exit_group` (`94`) terminating execution while witnessing remaining
    batch `stdin` bytes (`fragStdin rem` → `fs.unreadStdin = rem`) alongside `stdout`, `stderr`,
    and the full inode-backed filesystem tree (`fragFsTree dq tree`). -/
public theorem step_sys_exit_stdin_tree
    {opLaws : MachineOpLaws singleArm64Machine}
    {hstep : ∀ {s : State}, s.status = .Running → ∃ s', Step Program.pureMem s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac}
    {tree : FsTree}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.tree = tree → fs.unreadStdin = rem →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes,
               stderr := errBytes, fs := fs }) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 0xd4000001#32)) ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragStdin rem) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsTree dq tree)) ⊢
      ExecAtRawCore
        ({ view := arm64LinuxCpuView
           statePc := fun s : State => s.pc
           stateDit := fun s : State => s.dit
           exclMonReady := arm64ExclMonReady Program.pureMem
           exclMonNext := arm64ExclMonNext Program.pureMem
           opLaws := opLaws
           step_exists_of_running := @hstep } : LinuxModelArch singleArm64Machine MachineRegs RegWidth)
        onExit pc := by
  apply execAtRawCore_of_safeRunMon
    (A := ({ view := arm64LinuxCpuView
             statePc := fun s : State => s.pc
             stateDit := fun s : State => s.dit
             exclMonReady := arm64ExclMonReady Program.pureMem
             exclMonNext := arm64ExclMonNext Program.pureMem
             opLaws := opLaws
             step_exists_of_running := @hstep } : LinuxModelArch singleArm64Machine MachineRegs RegWidth))
  refine Iris.BI.forall_intro fun mon => Iris.BI.forall_intro fun s => ?_
  apply Iris.BI.wand_intro
  apply Iris.BI.wand_intro
  have hcomb :
      iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragStdin rem) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsTree dq tree)) ∗
        ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ StateInterpMon mon s) ⊢
      iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
        (StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word) •
          (fragRegs rb • (fragStdin rem •
            (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree))))))) := by
    rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
  refine hcomb.trans ?_
  refine pure_sep_elim_l fun ⟨hrun, hpc⟩ => ?_
  refine (stateInterpOomMon_ownFrag_rel_va_sig_inv_mon_hw false mon s _).trans ?_
  refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
  intro ⟨_, _, ⟨_, hmov⟩, hrel, _, _⟩
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 : MachineRelProp s (fragRegs rb • (fragStdin rem •
      (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree)))) :=
    machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb :=
    (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest_in_all : MachineRelProp s (fragStdin rem •
      (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree))) :=
    machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  have hrest_in : MachineRelProp s (fragStdin rem) :=
    machineRelProp_mono hrest_in_all ⟨_, rfl⟩
  have hunread : s.fs.unreadStdin = rem := unreadStdin_of_fragStdin hrest_in
  have hrest2 : MachineRelProp s (fragStdout outBytes •
      (fragStderr errBytes • fragFsTree dq tree)) :=
    machineRelProp_mono hrest_in_all ⟨_, Iris.ORA.comm⟩
  have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
    (exclOptRel_op_some_frame_none
      (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree) |>
        fun _ => hrest2.2.2.2.2.2.2.2.2.2.2.1)).2.2.2
  have hrest3 : MachineRelProp s (fragStderr errBytes • fragFsTree dq tree) :=
    machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
  have herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes :=
    (exclOptRel_op_some_frame_none hrest3.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
  have hrest4 : MachineRelProp s (fragFsTree dq tree) :=
    machineRelProp_mono hrest3 ⟨_, Iris.ORA.comm⟩
  have htree : s.fs.tree = tree := by
    rcases hrest4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _⟩
    obtain ⟨_, v, hag, hrelv⟩ := hr_fs4
    cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    exact hrelv.1
  have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact hr_code)
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
  have hstd : ∀ sRaw, Syscall.standard s sRaw → sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := by
    intro sRaw hrel
    have hd : Syscall.standard s sRaw ↔ sRaw = execExit s := by
      unfold Syscall.standard Syscall.dispatch
      rcases hnr with h | h <;> (rw [hx8, h]; rfl)
    rw [hd.mp hrel, execExit, AsmCore.execExit]; dsimp only; rw [hx0]; rfl
  refine SafeRunMonCore.step hrun (by simp [arm64ExclMonReady, hfetch]) (step_pureMem_exists_of_running hrun) fun s' hstep' => ?_
  obtain ⟨sRaw, sve', hsRaw, _, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch hmov).mp hstep'
  have hsRaw_eq : sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := hstd sRaw hsRaw
  have hwrap : wrapSvcState s sRaw = { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } := by
    rw [hsRaw_eq]
    exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
  rw [hwrap]
  refine SafeRunMonCore.exited rfl ?_
  show onExit (ProcessOutcome.ofState (rb.x0 &&& 0xff#64)
    { { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' })
  have htr : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).trace =
      s.trace := rfl
  have hfs : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).fs =
      s.fs := rfl
  simp only [ProcessOutcome.ofState, htr, hfs, hout, herr]
  exact hexit s.fs htree hunread

/-- Effect-traced `SYS_exit` (`93`) / `SYS_exit_group` (`94`) witnessing remaining batch `stdin`
    bytes (`fragStdin rem` → `fs.unreadStdin = rem`) alongside any `EffExitObsRawCore fObs Pobs`,
    `stdout`, `stderr`, and `fragFsEntries dq entries`. -/
public theorem step_sys_exit_eff_obs_stdin
    {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fObs : EffFrag} {Pobs : List Effect → Prop}
    {rem outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac}
    {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hobs : EffExitObsRawCore fObs Pobs)
    (hexit : ∀ (fs : FsState) (eff : List Effect),
      fs.entries = entries → fs.unreadStdin = rem → Pobs eff →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes,
               stderr := errBytes, fs := fs }
        (eff ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit (rb.x0 &&& 0xff#64))])) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 0xd4000001#32)) ∗
      ownEffFrag fObs ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragStdin rem) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dq entries)) ⊢
      ExecAtEffRawCore
        ({ view := arm64LinuxCpuView
           statePc := fun s : State => s.pc
           stateDit := fun s : State => s.dit
           exclMonReady := arm64ExclMonReady Program.pureMem
           exclMonNext := arm64ExclMonNext Program.pureMem
           stepRel := Step Program.pureMem
           stepEffects := Arm64.stepEffects Program.pureMem } :
          LinuxEffArch State MachineRegs RegWidth)
        onExit pc := by
  let fAll : MachineFrag :=
    fragCodeAt pc (leBytes32 svc0Word) •
      (fragRegs rb • (fragStdin rem •
        (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries))))
  have hpack :
      iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownEffFrag fObs ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragStdin rem) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dq entries)) ⊢
      iprop(ownFrag fAll ∗ ownEffFrag fObs) := by
    dsimp only [fAll]
    rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_symm
  refine hpack.trans (execAtEffRaw_of_frag_exit hobs (fun mon s _ hpc hrel => by
      have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
        machineRelProp_mono hrel ⟨_, rfl⟩
      have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) :=
        fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
          rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
          exact hr_code)
      simp [arm64ExclMonReady, hfetch])
    fun s eff0 hrun hpc hmov hrel hpobs s' hstep => ?_)
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 : MachineRelProp s (fragRegs rb • (fragStdin rem •
      (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)))) :=
    machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb :=
    (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest_in_all : MachineRelProp s (fragStdin rem •
      (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries))) :=
    machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  have hunread : s.fs.unreadStdin = rem :=
    unreadStdin_of_fragStdin (machineRelProp_mono hrest_in_all ⟨_, rfl⟩)
  have hrest2 : MachineRelProp s (fragStdout outBytes •
      (fragStderr errBytes • fragFsEntries dq entries)) :=
    machineRelProp_mono hrest_in_all ⟨_, Iris.ORA.comm⟩
  have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
    (exclOptRel_op_some_frame_none
      (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries) |>
        fun _ => hrest2.2.2.2.2.2.2.2.2.2.2.1)).2.2.2
  have hrest3 : MachineRelProp s (fragStderr errBytes • fragFsEntries dq entries) :=
    machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
  have herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes :=
    (exclOptRel_op_some_frame_none hrest3.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
  have hrest4 : MachineRelProp s (fragFsEntries dq entries) :=
    machineRelProp_mono hrest3 ⟨_, Iris.ORA.comm⟩
  have hent : s.fs.entries = entries := by
    rcases hrest4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _⟩
    obtain ⟨_, v, hag, hrelv⟩ := hr_fs4
    cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    exact hrelv.1
  have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact hr_code)
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
  have hstd : ∀ sRaw, Syscall.standard s sRaw → sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := by
    intro sRaw hrel_svc
    have hd : Syscall.standard s sRaw ↔ sRaw = execExit s := by
      unfold Syscall.standard Syscall.dispatch
      rcases hnr with h | h <;> (rw [hx8, h]; rfl)
    rw [hd.mp hrel_svc, execExit, AsmCore.execExit]; dsimp only [arm64Abi, arm64Args]
    rw [hx0]; rfl
  have hstepeff : stepEffects Program.pureMem s (s.setStatus (.Exited (rb.x0 &&& 0xff#64))) =
      [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit (rb.x0 &&& 0xff#64))] := by
    unfold stepEffects
    rw [hfetch, hpc]
    rcases hnr with h | h <;> (
      simp only [instEffects_svc0_local, linuxSvcEffects, hx8, hx0, h,
        SYS_EXIT, SYS_EXIT_GROUP]
      rfl)
  obtain ⟨sRaw, sve', hsRaw, _, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch hmov).mp hstep
  have hsRaw_eq : sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := hstd sRaw hsRaw
  have hwrap : wrapSvcState s sRaw = { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } := by
    rw [hsRaw_eq]
    exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
  rw [hwrap]
  refine ⟨rb.x0 &&& 0xff#64, rfl, ?_⟩
  have hstepeff' :
      stepEffects Program.pureMem s { { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } =
      stepEffects Program.pureMem s (s.setStatus (.Exited (rb.x0 &&& 0xff#64))) := by
    unfold stepEffects; rw [hfetch, hpc]; rfl
  rw [hstepeff', hstepeff]
  have htr : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).trace =
      s.trace := rfl
  have hfs : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).fs =
      s.fs := rfl
  simp only [ProcessOutcome.ofState, htr, hfs, hout, herr]
  exact hexit s.fs eff0 hent hunread hpobs

/-- Effect-traced `SYS_exit` (`93`) / `SYS_exit_group` (`94`) witnessing remaining batch `stdin`
    bytes (`fragStdin rem` → `fs.unreadStdin = rem`) alongside any `EffExitObsRawCore fObs Pobs`,
    `stdout`, `stderr`, and the full inode-backed filesystem tree (`fragFsTree dq tree`). -/
public theorem step_sys_exit_eff_obs_stdin_tree
    {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fObs : EffFrag} {Pobs : List Effect → Prop}
    {rem outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac}
    {tree : FsTree}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hobs : EffExitObsRawCore fObs Pobs)
    (hexit : ∀ (fs : FsState) (eff : List Effect),
      fs.tree = tree → fs.unreadStdin = rem → Pobs eff →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes,
               stderr := errBytes, fs := fs }
        (eff ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit (rb.x0 &&& 0xff#64))])) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 0xd4000001#32)) ∗
      ownEffFrag fObs ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragStdin rem) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsTree dq tree)) ⊢
      ExecAtEffRawCore
        ({ view := arm64LinuxCpuView
           statePc := fun s : State => s.pc
           stateDit := fun s : State => s.dit
           exclMonReady := arm64ExclMonReady Program.pureMem
           exclMonNext := arm64ExclMonNext Program.pureMem
           stepRel := Step Program.pureMem
           stepEffects := Arm64.stepEffects Program.pureMem } :
          LinuxEffArch State MachineRegs RegWidth)
        onExit pc := by
  let fAll : MachineFrag :=
    fragCodeAt pc (leBytes32 svc0Word) •
      (fragRegs rb • (fragStdin rem •
        (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree))))
  have hpack :
      iprop(ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
        ownEffFrag fObs ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragStdin rem) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsTree dq tree)) ⊢
      iprop(ownFrag fAll ∗ ownEffFrag fObs) := by
    dsimp only [fAll]
    rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_symm
  refine hpack.trans (execAtEffRaw_of_frag_exit hobs (fun mon s _ hpc hrel => by
      have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
        machineRelProp_mono hrel ⟨_, rfl⟩
      have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) :=
        fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
          rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
          exact hr_code)
      simp [arm64ExclMonReady, hfetch])
    fun s eff0 hrun hpc hmov hrel hpobs s' hstep => ?_)
  have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
    machineRelProp_mono hrel ⟨_, rfl⟩
  have hrest1 : MachineRelProp s (fragRegs rb • (fragStdin rem •
      (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree)))) :=
    machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
  have hrb : MachineRegs.ofState s = rb :=
    (exclOptRel_op_some_frame_none hrest1.1).2
  have hrest_in_all : MachineRelProp s (fragStdin rem •
      (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree))) :=
    machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
  have hunread : s.fs.unreadStdin = rem :=
    unreadStdin_of_fragStdin (machineRelProp_mono hrest_in_all ⟨_, rfl⟩)
  have hrest2 : MachineRelProp s (fragStdout outBytes •
      (fragStderr errBytes • fragFsTree dq tree)) :=
    machineRelProp_mono hrest_in_all ⟨_, Iris.ORA.comm⟩
  have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
    (exclOptRel_op_some_frame_none
      (fragStdout outBytes • (fragStderr errBytes • fragFsTree dq tree) |>
        fun _ => hrest2.2.2.2.2.2.2.2.2.2.2.1)).2.2.2
  have hrest3 : MachineRelProp s (fragStderr errBytes • fragFsTree dq tree) :=
    machineRelProp_mono hrest2 ⟨_, Iris.ORA.comm⟩
  have herr : ProcessOutcome.traceStreamBytes .stderr s.trace = errBytes :=
    (exclOptRel_op_some_frame_none hrest3.2.2.2.2.2.2.2.2.2.2.2.1).2.2.2
  have hrest4 : MachineRelProp s (fragFsTree dq tree) :=
    machineRelProp_mono hrest3 ⟨_, Iris.ORA.comm⟩
  have htree : s.fs.tree = tree := by
    rcases hrest4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr_fs4, _⟩
    obtain ⟨_, v, hag, hrelv⟩ := hr_fs4
    cases Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    exact hrelv.1
  have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) :=
    fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact hr_code)
  have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
  have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
  have hstd : ∀ sRaw, Syscall.standard s sRaw → sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := by
    intro sRaw hrel_svc
    have hd : Syscall.standard s sRaw ↔ sRaw = execExit s := by
      unfold Syscall.standard Syscall.dispatch
      rcases hnr with h | h <;> (rw [hx8, h]; rfl)
    rw [hd.mp hrel_svc, execExit, AsmCore.execExit]; dsimp only [arm64Abi, arm64Args]
    rw [hx0]; rfl
  have hstepeff : stepEffects Program.pureMem s (s.setStatus (.Exited (rb.x0 &&& 0xff#64))) =
      [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit (rb.x0 &&& 0xff#64))] := by
    unfold stepEffects
    rw [hfetch, hpc]
    rcases hnr with h | h <;> (
      simp only [instEffects_svc0_local, linuxSvcEffects, hx8, hx0, h,
        SYS_EXIT, SYS_EXIT_GROUP]
      rfl)
  obtain ⟨sRaw, sve', hsRaw, _, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch hmov).mp hstep
  have hsRaw_eq : sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := hstd sRaw hsRaw
  have hwrap : wrapSvcState s sRaw = { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } := by
    rw [hsRaw_eq]
    exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
  rw [hwrap]
  refine ⟨rb.x0 &&& 0xff#64, rfl, ?_⟩
  have hstepeff' :
      stepEffects Program.pureMem s { { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } =
      stepEffects Program.pureMem s (s.setStatus (.Exited (rb.x0 &&& 0xff#64))) := by
    unfold stepEffects; rw [hfetch, hpc]; rfl
  rw [hstepeff', hstepeff]
  have htr : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).trace =
      s.trace := rfl
  have hfs : ({ { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with exclMon := none } with sve := sve' } : State).fs =
      s.fs := rfl
  simp only [ProcessOutcome.ofState, htr, hfs, hout, herr]
  exact hexit s.fs eff0 htree hunread hpobs

end AtomSep
