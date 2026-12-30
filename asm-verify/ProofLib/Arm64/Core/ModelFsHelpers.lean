/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ModelSyscalls
public import ProofLib.Arm64.Core.ModelSyscallsPpoll
import ProofLib.Arm64.Core.Model
import ProofLib.Core.LinuxMemHelpers

/-!
# Shared `MachineRelProp` & VFS Frame-Update Helpers (`ProofLib.Core.ModelFsHelpers`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Core.ModelOracleSyscalls`, `ProofLib.Core.ModelFileSyscalls`, and `ProofLib.Logic.Core`
  with zero `Iris` or `Model` leakage into public `ProofLib.Logic`).
- **Purpose**: Provides reusable `MachineRelProp` extraction and frame-update lemmas for
  `fragFsEntries`, `fragFdOwn`, non-stdio `appendTrace`, and `RawStepAt4` `bupd` precondition
  weakening.
-/

set_option autoImplicit false

@[expose] public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

local infixr:65 " ⊙ " => Iris.ORA.op

private local instance : Std.Associative (α := MachineFrag) Iris.ORA.op :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩
private local instance : Std.Commutative (α := MachineFrag) Iris.ORA.op :=
  ⟨fun _ _ => Iris.ORA.comm⟩

theorem readReg32_x2 {s : State} {rb : MachineRegs} (h : MachineRegs.ofState s = rb) :
    s.readReg32 Reg.x2 = rb.x2.truncate 32 := by
  change (s.readReg64 Reg.x2).truncate 32 = _; rw [readReg64_x2 h]

theorem bupd_frame_left_raw_fs {P Q : Iris.UPred WorldUR} :
    iprop(P ∗ |==> Q) ⊢ |==> iprop(P ∗ Q) :=
  Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))

theorem rawStepAt4_bupd_pre {word : BitVec 32} {pc : BitVec 64}
    {P' P Q : Iris.UPred WorldUR}
    (hpre : P' ⊢ |==> P)
    (hstep : RawStepAt4 word pc P Q) :
    RawStepAt4 word pc P' Q := by
  obtain ⟨halign, inst, hdec, hready, hs⟩ := hstep
  have h1 : ∀ (mon : Bool) (s : State),
      iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P') ⊢
        |==> iprop(StateInterpMon mon s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) :=
    fun mon s =>
      (Iris.BI.sep_mono .rfl
        ((Iris.BI.sep_mono .rfl hpre).trans bupd_frame_left_raw_fs)).trans
        bupd_frame_left_raw_fs
  refine ⟨halign, inst, hdec,
    fun mon s hrun hpc hfetch =>
      (h1 mon s).trans ((Iris.BIUpdate.mono (hready mon s hrun hpc hfetch)).trans Iris.BIUpdate.trans),
    fun mon s hrun hpc hfetch s' hmstep =>
      (h1 mon s).trans ((Iris.BIUpdate.mono (hs mon s hrun hpc hfetch s' hmstep)).trans Iris.BIUpdate.trans)⟩

theorem entries_of_fragFsEntries {s : State} {dq : Iris.DFrac}
    {entries : FsPath → Option FsEntry} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragFsEntries dq entries ⊙ bf)) :
    s.fs.entries = entries := by
  have hr : MachineRelProp s (fragFsEntries dq entries) := machineRelProp_mono hrel ⟨bf, rfl⟩
  obtain ⟨_, v, hv, hrel_v⟩ := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv_eq : FsView.plain entries = v :=
    congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hv))
  subst hv_eq
  exact hrel_v.1

theorem tree_of_fragFsTree {s : State} {dq : Iris.DFrac}
    {tree : FsTree} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragFsTree dq tree ⊙ bf)) :
    s.fs.tree = tree := by
  have hr : MachineRelProp s (fragFsTree dq tree) := machineRelProp_mono hrel ⟨bf, rfl⟩
  obtain ⟨_, v, hv, hrel_v⟩ := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv_eq : FsView.tree tree = v :=
    congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hv))
  subst hv_eq
  exact hrel_v.1

theorem fdEntry_of_fragFdOwn {s : State} {fd : BitVec 64} {dq : Iris.DFrac}
    {desc : FdEntry} {bf : MachineFrag}
    (hne0 : fd ≠ 0#64)
    (hrel : MachineRelProp s (fragFdOwn fd dq desc ⊙ bf)) :
    FdsEntryRel s.fs fd desc := by
  have hr : MachineRelProp s (fragFdOwn fd dq desc) := machineRelProp_mono hrel ⟨bf, rfl⟩
  have hbeq0 : (fd == 0#64) = false := beq_eq_false_iff_ne.mpr hne0
  have hf : (fragFdOwn fd dq desc).fds fd = some (dq, Iris.toAgree ⟨desc⟩) := by
    simp [fragFdOwn, hbeq0]
  obtain ⟨_, _, e0, he0, hs0⟩ := hr.2.2.2.2.2.2.2.1.2 fd _ hf
  have heq : (⟨desc⟩ : DiscreteVal FdEntry) = ⟨e0⟩ :=
    Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) he0)
  cases heq; exact hs0

theorem machineRelProp_update_fdOwn {s : State} {fd : BitVec 64}
    {desc desc' : FdEntry} {bf : MachineFrag}
    (hne0 : fd ≠ 0#64)
    (hrel : MachineRelProp s (fragFdOwn fd (.own 1) desc ⊙ bf))
    (hkind : desc'.kind = desc.kind := by rfl)
    (hacc : desc'.accMode = desc.accMode := by rfl)
    (hns : ¬ (desc.kind = .stdio ∧ desc.accMode.canRead = true) := by simp) :
    MachineRelProp (s.setFs (s.fs.setFd fd (some desc'))) (fragFdOwn fd (.own 1) desc' ⊙ bf) := by
  have _ := hne0
  rw [machineRelProp_iff_linux] at hrel ⊢
  obtain ⟨hr, htp, hex, hic, hlin⟩ := hrel
  refine ⟨hr, htp, hex, hic, ?_⟩
  have heq1 : toLinux (fragFdOwn fd (.own 1) desc ⊙ bf) =
      LinuxMemFrag.fragFdOwn fd (.own 1) desc • toLinux bf := rfl
  have heq2 : toLinux (fragFdOwn fd (.own 1) desc' ⊙ bf) =
      LinuxMemFrag.fragFdOwn fd (.own 1) desc' • toLinux bf := rfl
  rw [heq1] at hlin
  rw [heq2]
  exact linuxMemRel_upd_fd hlin hkind hacc hns

theorem machineRelProp_update_fsTree {s : State}
    {tree tree' : FsTree} {bf : MachineFrag}
    (hrel : MachineRelProp s (fragFsTree (.own 1) tree ⊙ bf)) :
    MachineRelProp (s.setFs (s.fs.setTree tree'))
      (fragFsTree (.own 1) tree' ⊙ bf) := by
  rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si,
                    hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  have hinv : FsOfdInv s.fs :=
    hr_f.1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      change ((fragFsTree (.own 1) tree).os.fsEntries • bf.os.fsEntries).isSome = true
      cases bf.os.fsEntries <;> rfl))))))
  obtain ⟨hbf_fs_none, _, hcwd, humask⟩ := dfracAgreePredOptRel_op_own_one_frame_none hr_fs
  refine ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ⟨fun _ => fsOfdInv_setTree hinv tree', hr_f.2⟩,
          hr_fc, hr_si, hr_so, hr_se, ?_, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  change DfracAgreePredOptRel (FsViewRel (s.setFs (s.fs.setTree tree')).os)
    ((fragFsTree (.own 1) tree').os.fsEntries • bf.os.fsEntries)
  rw [hbf_fs_none]
  exact ⟨Iris.DFrac.valid_own_one, .tree tree', rfl, rfl, hcwd, humask⟩

theorem machineRelProp_appendTrace_nonstdio {s : State} {evs : List TraceEvent} {f : MachineFrag}
    (hout : ProcessOutcome.traceStreamBytes .stdout evs = [])
    (herr : ProcessOutcome.traceStreamBytes .stderr evs = [])
    (hrel : MachineRelProp s f)
    (hch : stdioChannelTrace evs = [] := by rfl) :
    MachineRelProp (s.appendTrace evs) f := by
  rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si,
                    hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  refine ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si,
          ?_, ?_, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
  · cases hf : f.stdout with
    | none => trivial
    | some e =>
      rw [hf] at hr_so
      cases e with
      | invalid => exact False.elim hr_so
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch _ =>
          refine ⟨hr_so.1, hr_so.2.1, ?_⟩
          show ProcessOutcome.traceStreamBytes .stdout (s.trace ++ evs) = _
          rw [traceStreamBytes_append, hout, List.append_nil]; exact hr_so.2.2
        | channel _ =>
          refine ⟨hr_so.1, ?_⟩
          show stdioChannelTrace (s.trace ++ evs) = _
          unfold stdioChannelTrace at hch ⊢
          rw [List.filterMap_append, hch, List.append_nil]; exact hr_so.2
  · cases hf : f.stderr with
    | none => trivial
    | some e =>
      rw [hf] at hr_se
      cases e with
      | invalid => exact False.elim hr_se
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | inChannel => trivial
        | batch _ =>
          refine ⟨hr_se.1, hr_se.2.1, ?_⟩
          show ProcessOutcome.traceStreamBytes .stderr (s.trace ++ evs) = _
          rw [traceStreamBytes_append, herr, List.append_nil]; exact hr_se.2.2

end AtomSep
