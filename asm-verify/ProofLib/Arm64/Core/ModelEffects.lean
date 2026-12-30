/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.World
public import ProofLib.Core.ModelEffectsCore
import ProofLib.Arm64.Core.Model

/-!
# Effect-Trace Operational Model, Step Rules, & Adequacy (`ProofLib.Core.ModelEffects`)

- **Layer / Role**: Internal engine model (`ProofLib:Proof`, imported privately by
  `ProofLib.Logic.Core`).
- **Purpose**: Specializes the ISA-neutral effect-traced operational model
  (`ProofLib.Core.ModelEffectsCore`) to AArch64 (`arm64EffArch`) and proves the AArch64-specific
  traced instruction and `SVC #0` syscall step rules:
  1. Backward-compatible specializations of `SafeRunEff`, `ExecAtEffRaw`, `EffFragStep`,
     `RawSlotSpec`, `CtSlotSpec`, `SyscSlotSpec`, `MemSlotSpec`, `DitSlotSpec`, `EffExitObsRaw`,
     `initEffFrag`, and budgeted traced adequacy delegating to `ProofLib.Core.ModelEffectsCore`.
  2. Traced primitive AArch64 step rules (`step_msr_dit_imm_eff_frag`, `step_pure_instr_eff_frag`,
     `step_mrs_tpidr_eff_frag`, `step_mem_read_eff_frag`, `step_mem_write_uninit_eff_frag`,
     `step_mem_write_eff_frag`, `step_sys_write_stdout*_eff_frag`, `step_sys_read_stdin*_eff_frag`,
     `step_sys_tid_eff_frag`, `step_sys_exit_eff_obs`) and `loadState_dit`.
-/

set_option autoImplicit false

@[expose] public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

/-! ## 1. AArch64 Traced Architecture Bundle & `SafeRunEff` -/

/-- AArch64 instantiation of `LinuxEffArch` connecting `Arm64.Step Program.pureMem` and
    `Arm64.stepEffects Program.pureMem` to `arm64LinuxCpuView`. -/
def arm64EffArch : LinuxEffArch State MachineRegs RegWidth where
  view := arm64LinuxCpuView
  statePc := fun s => s.pc
  stateDit := fun s => s.dit
  stepRel := Step Program.pureMem
  stepEffects := Arm64.stepEffects Program.pureMem

/-- Inductive total-correctness witness over `Step Program.pureMem` accumulating the exact
    `stepEffects Program.pureMem s s'` trace prefix `eff`. -/
abbrev SafeRunEff (onExit : ProcessOutcome → List Effect → Prop) :
    List Effect → State → Prop :=
  SafeRunEffCore (fun s : State => s.status) (fun s : State => s.os)
    (Step Program.pureMem) (Arm64.stepEffects Program.pureMem) onExit

namespace SafeRunEff

abbrev exited {onExit : ProcessOutcome → List Effect → Prop}
    {eff : List Effect} {s : State} {code : BitVec 64}
    (hst : s.status = .Exited code) (hout : onExit (ProcessOutcome.ofState code s) eff) :
    SafeRunEff onExit eff s :=
  SafeRunEffCore.exited hst hout

abbrev signaled {onExit : ProcessOutcome → List Effect → Prop}
    {eff : List Effect} {s : State} {sig : BitVec 7}
    (hst : s.status = .Signaled sig) (hout : onExit (ProcessOutcome.ofSignal sig s) eff) :
    SafeRunEff onExit eff s :=
  SafeRunEffCore.signaled hst hout

abbrev step {onExit : ProcessOutcome → List Effect → Prop} {eff : List Effect} {s : State}
    (hrun : s.status = .Running)
    (hprog : ∃ s', Step Program.pureMem s s')
    (hnext : ∀ s', Step Program.pureMem s s' →
      SafeRunEff onExit (eff ++ stepEffects Program.pureMem s s') s') :
    SafeRunEff onExit eff s :=
  SafeRunEffCore.step hrun hprog hnext

theorem mono {onExit1 onExit2 : ProcessOutcome → List Effect → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) {eff : List Effect} {s : State}
    (h : SafeRunEff onExit1 eff s) : SafeRunEff onExit2 eff s :=
  SafeRunEffCore.mono himp h

theorem to_exits {onExit : ProcessOutcome → List Effect → Prop} {eff : List Effect} {s0 : State}
    (h : SafeRunEff onExit eff s0) :
    ∃ out tr, ProcessExitsWithTrace Program.pureMem s0 out tr ∧ onExit out (eff ++ tr) :=
  SafeRunEffCore.to_exits arm64MachineOpLaws h

theorem stepsTrace_inv {onExit : ProcessOutcome → List Effect → Prop}
    {eff tr : List Effect} {s0 s' : State}
    (h : SafeRunEff onExit eff s0) (hsteps : StepsTrace Program.pureMem s0 s' tr) :
    SafeRunEff onExit (eff ++ tr) s' :=
  SafeRunEffCore.stepsTrace_inv arm64MachineOpLaws h hsteps

theorem to_processPartialRunsTo {onExit : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} {s0 : State}
    (h : SafeRunEff (fun out tr => onExit out ∧ tracePost out tr) [] s0) :
    ProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => False) tracePost :=
  SafeRunEffCore.to_processPartialRunsTo arm64MachineOpLaws h

theorem to_processRunsTo {onExit : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop} {s0 : State}
    (h : SafeRunEff (fun out tr => onExit out ∧ tracePost out tr) [] s0) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => False) tracePost :=
  SafeRunEffCore.to_processRunsTo arm64MachineOpLaws h

end SafeRunEff

/-! ## 2. Traced Execution Anchor `ExecAtEffRaw`, `EffFragStep`, & Generic Step Rule -/

/-- Continuation-passing traced execution anchor at `pc` in `UPred WorldUR`. -/
abbrev ExecAtEffRaw (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) :
    Iris.UPred WorldUR :=
  ExecAtEffRawCore arm64EffArch onExit pc

theorem bupd_execAtEffRaw {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64} :
    (|==> ExecAtEffRaw onExit pc) ⊢ ExecAtEffRaw onExit pc :=
  bupd_execAtEffRawCore arm64EffArch

theorem execAtEffRaw_mono {onExit1 onExit2 : ProcessOutcome → List Effect → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) (pc : BitVec 64) :
    ExecAtEffRaw onExit1 pc ⊢ ExecAtEffRaw onExit2 pc :=
  execAtEffRawCore_mono arm64EffArch himp pc

/-- Materialize `ownFrag (fragPtsToUninit addr len)` into `ownFrag (fragPtsTo addr (.own 1) bs)`
    on demand under traced execution (`ExecAtEffRaw`). -/
theorem execAtEffRaw_materialize_uninit {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {P : Iris.UPred WorldUR} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownFrag (fragPtsTo addr (.own 1) bs) ∗ P) ⊢ ExecAtEffRaw onExit pc) :
    iprop(ownFrag (fragPtsToUninit addr len) ∗ P) ⊢ ExecAtEffRaw onExit pc :=
  execAtEffRawCore_materialize_uninit arm64EffArch addr len h

/-! ### Composable Channel Specifications (`EffFragStep` & `EffExitObsRaw`) -/

abbrev EffFragStep (Pdelta : List Effect → Prop) (Pdit : Bool → Prop)
    (ditNext : Bool → Bool) (fPre fPost : EffFrag) : Prop :=
  EffFragStepCore Pdelta Pdit ditNext fPre fPost

abbrev RawSlotSpec (Pdelta : List Effect → Prop) :
    TrackSlot (List Effect) → TrackSlot (List Effect) → Prop :=
  RawSlotSpecCore Pdelta

abbrev CtSlotSpec (Pdelta : List Effect → Prop) :
    TrackSlot (List Effect) → TrackSlot (List Effect) → Prop :=
  CtSlotSpecCore Pdelta

abbrev SyscSlotSpec (Pdelta : List Effect → Prop) :
    TrackSlot (List SyscallEvent) → TrackSlot (List SyscallEvent) → Prop :=
  SyscSlotSpecCore Pdelta

abbrev MemSlotSpec (Pdelta : List Effect → Prop) :
    MemCredit → NatAdd → MemCredit → NatAdd → Prop :=
  MemSlotSpecCore Pdelta

abbrev DitSlotSpec :
    (Bool → Prop) → (Bool → Bool) →
    Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)) →
    Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)) → Prop :=
  DitSlotSpecCore

theorem EffFragStep.of_channels {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {ditNext : Bool → Bool}
    {r1 r2 : TrackSlot (List Effect)} {c1 c2 : TrackSlot (List Effect)}
    {s1 s2 : TrackSlot (List SyscallEvent)}
    {mc1 mc2 : MemCredit} {ms1 ms2 : NatAdd}
    {d1 d2 : Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool))}
    (hr : RawSlotSpec Pdelta r1 r2)
    (hc : CtSlotSpec Pdelta c1 c2)
    (hs : SyscSlotSpec Pdelta s1 s2)
    (hm : MemSlotSpec Pdelta mc1 ms1 mc2 ms2)
    (hd : DitSlotSpec Pdit ditNext d1 d2) :
    EffFragStep Pdelta Pdit ditNext
      { eff := r1, ct := c1, sysc := s1, dit := d1, memCred := mc1, memSpent := ms1 }
      { eff := r2, ct := c2, sysc := s2, dit := d2, memCred := mc2, memSpent := ms2 } :=
  EffFragStepCore.of_channels hr hc hs hm hd

abbrev EffExitObsRaw (fObs : EffFrag) (Pobs : List Effect → Prop) : Prop :=
  EffExitObsRawCore fObs Pobs

namespace EffExitObsRaw

theorem emp : EffExitObsRaw ({} : EffFrag) (fun _ => True) :=
  EffExitObsRawCore.emp

theorem raw (eff : List Effect) :
    EffExitObsRaw { eff := .own eff } (fun e => e = eff) :=
  EffExitObsRawCore.raw eff

theorem ct (ct : List Effect) :
    EffExitObsRaw { ct := .own ct } (fun e => ctTrace? e = some ct) :=
  EffExitObsRawCore.ct ct

theorem sysc (st : List SyscallEvent) :
    EffExitObsRaw { sysc := .own st } (fun e => syscallTrace e = st) :=
  EffExitObsRawCore.sysc st

theorem memBound (B : Nat) :
    EffExitObsRaw { memCap := some (Iris.toAgree ⟨some B⟩) }
      (fun e => memAccessBytes e ≤ B) :=
  EffExitObsRawCore.memBound B

theorem memBoundCredits (B r : Nat) :
    EffExitObsRaw { memCap := some (Iris.toAgree ⟨some B⟩), memCred := .finite r }
      (fun e => memAccessBytes e + r ≤ B) :=
  EffExitObsRawCore.memBoundCredits B r

theorem memSpent (k : Nat) :
    EffExitObsRaw { memSpent := ⟨k⟩ } (fun e => k ≤ memAccessBytes e) :=
  EffExitObsRawCore.memSpent k

theorem sep {f1 f2 : EffFrag} {P1 P2 : List Effect → Prop}
    (h1 : EffExitObsRaw f1 P1) (h2 : EffExitObsRaw f2 P2) :
    EffExitObsRaw (f1 • f2) (fun e => P1 e ∧ P2 e) :=
  EffExitObsRawCore.sep h1 h2

end EffExitObsRaw

private theorem cont_fixed_pc_eff {onExit : ProcessOutcome → List Effect → Prop}
    {nextPc : BitVec 64} {R Q : Iris.UPred WorldUR} :
    iprop((R ∗ Q) -∗ ExecAtEffRaw onExit nextPc) ⊢
      iprop(∀ pc' : BitVec 64, (R ∗ (⌜pc' = nextPc⌝ ∗ Q)) -∗ ExecAtEffRaw onExit pc') :=
  cont_fixed_pc_eff_core arm64EffArch

/-- Unified relational single-step traced transition rule over any
    `EffFragStep Pdelta Pdit ditNext fPre fPost`. -/
theorem step_exec_eff_frag_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [hQ : ∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit ditNext fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧
                   Pdelta (.pc pc :: instEffects s s' inst)⌝ ∗
                  StateInterp s' ∗ Q nextPc)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  @step_exec_eff_frag_raw_core _ _ _ arm64EffArch onExit pc Pdelta Pdit ditNext fPre fPost
    (ownFrag (fragCodeAt pc (leBytes32 word))) P Q
    (instNoOomUPredCore_ownFrag_arm64 _) hP hQ
    step_pureMem_exists_of_running heff fun s hrun hpc hdit s' hmstep => by
    change s.pc = pc at hpc
    have hfetch_pre :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        iprop(⌜Program.pureMem.fetchState s = some inst⌝ ∗
          (StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
      refine assert_pure_l ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono (stateInterp_ownFrag_rel s (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
      refine pure_sep_elim_l fun hrel_code => ?_
      apply Iris.BI.pure_intro
      exact fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign hdec (by
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact hrel_code)
    refine hfetch_pre.trans (pure_sep_elim_l fun hfetch => ?_)
    have hdelta_eq : Arm64.stepEffects Program.pureMem s s' = .pc pc :: instEffects s s' inst := by
      unfold Arm64.stepEffects
      rw [hfetch, hpc]
    change iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
      |==> ∃ nextPc : BitVec 64,
        iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧
               Pdelta (Arm64.stepEffects Program.pureMem s s')⌝ ∗
              StateInterp s' ∗ Q nextPc)
    rw [hdelta_eq]
    exact hstep s hrun hpc hdit hfetch s' hmstep

/-- OOM-aware AArch64 single-step traced transition rule over `EffFragStep`: does not require
    `NoOomUPredCore` on `P` or `Q`, and allows `s'.status = .OutOfMemory` when `allowOom = true`. -/
theorem step_exec_eff_frag_oom_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit ditNext fPre fPost)
    (hstep : ∀ (allowOom : Bool) (s : State),
      s.status = .Running → s.pc = pc → Pdit s.dit →
      Program.pureMem.fetchState s = some inst →
      ∀ s' : State, Step Program.pureMem s s' →
        iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          |==> (⌜allowOom = true ∧ s'.status = .OutOfMemory ∧ s'.mem = s.mem⌝ ∨
            ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧
                     Pdelta (.pc pc :: instEffects s s' inst)⌝ ∗
                    StateInterpOom allowOom s' ∗ Q nextPc))) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  @step_exec_eff_frag_oom_raw_core _ _ _ arm64EffArch onExit pc Pdelta Pdit ditNext fPre fPost
    (ownFrag (fragCodeAt pc (leBytes32 word))) P Q
    step_pureMem_exists_of_running heff fun allowOom s hrun hpc hdit s' hmstep => by
    change s.pc = pc at hpc
    have hfetch_pre :
        iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        iprop(⌜Program.pureMem.fetchState s = some inst⌝ ∗
          (StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
      refine assert_pure_l ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono (stateInterpOom_ownFrag_rel_va_sig (allowOom := allowOom) s
        (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
      refine pure_sep_elim_l fun ⟨_, _, hrel_code⟩ => ?_
      apply Iris.BI.pure_intro
      exact fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign hdec (by
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_code)
    refine hfetch_pre.trans (pure_sep_elim_l fun hfetch => ?_)
    have hdelta_eq : Arm64.stepEffects Program.pureMem s s' = .pc pc :: instEffects s s' inst := by
      unfold Arm64.stepEffects
      rw [hfetch, hpc]
    change iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
      |==> (⌜allowOom = true ∧ s'.status = .OutOfMemory ∧ s'.mem = s.mem⌝ ∨
        ∃ nextPc : BitVec 64,
          iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧
                 Pdelta (Arm64.stepEffects Program.pureMem s s')⌝ ∗
                StateInterpOom allowOom s' ∗ Q nextPc))
    rw [hdelta_eq]
    exact hstep allowOom s hrun hpc hdit hfetch s' hmstep

/-- Deterministic non-`SVC #0` traced step rule over any `EffFragStep`. -/
theorem step_exec_eff_frag_det_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {inst : Instr}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit ditNext fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> ∃ nextPc : BitVec 64,
          iprop(⌜(execInstPure inst s).status = .Running ∧
                 (execInstPure inst s).pc = nextPc ∧
                 (execInstPure inst s).dit = ditNext s.dit ∧
                 Pdelta (.pc pc :: instEffects s (execInstPure inst s) inst)⌝ ∗
                StateInterp (execInstPure inst s) ∗ Q nextPc))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_exec_eff_frag_raw halign hdec heff fun s hrun hpc hdit hfetch s' hmstep => by
    rw [step_pureMem_non_svc_eq hfetch h_not_svc hmstep]
    exact hstep s hrun hpc hdit

/-- Two-branch deterministic non-`SVC #0` traced step rule splitting on `cond s` so each branch
    may use its own `EffFragStep` (e.g. `STXR` commit vs spurious failure). -/
private theorem step_exec_eff_frag_if_det_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} (cond : State → Bool)
    {PdeltaF PdeltaT : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {fPreF fPostF fPreT fPostT : EffFrag}
    {Rpre P QF QT : Iris.UPred WorldUR}
    [hP : NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [hQF : NoOomUPredCore arm64LinuxCpuView RegWidth QF]
    [hQT : NoOomUPredCore arm64LinuxCpuView RegWidth QT]
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hpreF : Rpre ⊢ ownEffFrag fPreF)
    (heffF : EffFragStep PdeltaF Pdit ditNext fPreF fPostF)
    (hpreT : Rpre ⊢ ownEffFrag fPreT)
    (heffT : EffFragStep PdeltaT Pdit ditNext fPreT fPostT)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> iprop(⌜(execInstPure inst s).status = .Running ∧
                    (execInstPure inst s).pc = nextPc ∧
                    (execInstPure inst s).dit = ditNext s.dit ∧
                    (if cond s then PdeltaT (.pc pc :: instEffects s (execInstPure inst s) inst)
                     else PdeltaF (.pc pc :: instEffects s (execInstPure inst s) inst))⌝ ∗
                   StateInterp (execInstPure inst s) ∗ (if cond s then QT else QF)))
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗ Rpre ∗ P ∗
      (((ownEffFrag fPostF ∗ QF) ∨ (ownEffFrag fPostT ∗ QT)) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  @step_exec_eff_frag_if_core _ _ _ arm64EffArch onExit pc nextPc cond
    PdeltaF PdeltaT Pdit ditNext fPreF fPostF fPreT fPostT
    (ownFrag (fragCodeAt pc (leBytes32 word))) Rpre P QF QT
    (instNoOomUPredCore_ownFrag_arm64 _) hP hQF hQT
    step_pureMem_exists_of_running
    hpreF heffF hpreT heffT fun s hrun hpc hdit s' hmstep => by
      change s.pc = pc at hpc
      have hfetch_pre :
          iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
          iprop(⌜Program.pureMem.fetchState s = some inst⌝ ∗
            (StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P)) := by
        refine assert_pure_l ?_
        refine Iris.BI.sep_assoc.mpr.trans ?_
        refine (Iris.BI.sep_mono (stateInterp_ownFrag_rel s (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
        refine pure_sep_elim_l fun hrel_code => ?_
        apply Iris.BI.pure_intro
        exact fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign hdec (by
          rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
          exact hrel_code)
      refine hfetch_pre.trans (pure_sep_elim_l fun hfetch => ?_)
      have hs' := step_pureMem_non_svc_eq hfetch h_not_svc hmstep
      have hdelta_eq : Arm64.stepEffects Program.pureMem s s' = .pc pc :: instEffects s s' inst := by
        unfold Arm64.stepEffects; rw [hfetch, hpc]
      change iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ P) ⊢
        |==> iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = ditNext s.dit ∧
                    (if cond s then PdeltaT (Arm64.stepEffects Program.pureMem s s')
                     else PdeltaF (Arm64.stepEffects Program.pureMem s s'))⌝ ∗
                   StateInterp s' ∗ (if cond s then QT else QF))
      rw [hdelta_eq, hs']
      exact hstep s hrun hpc hdit

/-- Machine-code word encoding `SVC #0` (`0xd4000001`). -/
abbrev svc0WordEff : BitVec 32 := 0xd4000001#32

/-- Relational traced `SVC #0` step rule over any `EffFragStep`. -/
theorem step_exec_svc_eff_frag_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      ∀ sRaw : State, Syscall.standard s sRaw →
        let s' := wrapSvcState s sRaw
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ P) ⊢
          |==> ∃ nextPc : BitVec 64,
            iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = s.dit ∧
                   Pdelta (.pc pc :: instEffects s s' (.system false 0#16))⌝ ∗
                  StateInterp s' ∗ Q nextPc)) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_exec_eff_frag_raw halign decode_svc0Word heff fun s hrun hpc hdit hfetch s' hmstep => by
    obtain ⟨sRaw, sve', hsRaw, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hmstep
    refine (hstep s hrun hpc hdit sRaw hsRaw).trans ?_
    refine (Iris.BIUpdate.mono (Iris.BI.exists_elim fun nextPc => ?_)).trans Iris.BIUpdate.trans
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono (stateInterp_setSve _ sve') .rfl)).trans ?_
    refine (Iris.BI.sep_mono .rfl Iris.BIUpdate.frame_right).trans ?_
    refine (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm))).trans ?_
    exact Iris.BIUpdate.mono (Iris.BI.exists_intro_trans nextPc .rfl)

/-- Deterministic traced `SVC #0` step rule over any `EffFragStep`. -/
theorem step_exec_det_svc_eff_frag_raw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    {P : Iris.UPred WorldUR} {Q : BitVec 64 → Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth P]
    [∀ nextPc, NoOomUPredCore arm64LinuxCpuView RegWidth (Q nextPc)]
    (halign : pc.toNat % 4 = 0)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hstep : ∀ s : State, s.status = .Running → s.pc = pc → Pdit s.dit →
      iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ P) ⊢
        ∃ s' : State,
          iprop(⌜∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s'⌝ ∗
            |==> ∃ nextPc : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = nextPc ∧ s'.dit = s.dit ∧
                     Pdelta (.pc pc :: instEffects s s' (.system false 0#16))⌝ ∗
                    StateInterp s' ∗ Q nextPc))) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗ ownEffFrag fPre ∗ P ∗
      (∀ nextPc : BitVec 64, (ownEffFrag fPost ∗ Q nextPc) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_exec_svc_eff_frag_raw halign heff fun s hrun hpc hdit sRaw hsRaw => by
    refine (hstep s hrun hpc hdit).trans ?_
    refine Iris.BI.exists_elim fun s' => ?_
    refine pure_sep_elim_l fun hdet => ?_
    rw [hdet sRaw hsRaw]

/-! ## 3. Traced Primitive Step Rules -/

private theorem stateInterp_setDit_advancePC (s : State) (d : Bool) :
    StateInterp s ⊢ |==> StateInterp ((s.setDit d).advancePC) := by
  have h0 : StateInterp s ⊢ iprop(StateInterp s ∗ ownFrag ({} : MachineFrag)) := by
    rw [ownFrag_unit]; exact Iris.BI.sep_emp.mpr
  have h1 : iprop(StateInterp s ∗ ownFrag ({} : MachineFrag)) ⊢
      iprop(|==> (StateInterp ((s.setDit d).advancePC) ∗ ownFrag ({} : MachineFrag))) :=
    stateInterp_ownFrag_bupd_update (fun _ hrel => hrel) (fun h => h) (fun h => h)
  exact h0.trans (h1.trans (Iris.BIUpdate.mono Iris.BI.sep_elim_left))

/-- Traced `MSR DIT, #<imm4>` (`Instr.msrDitImm imm4`) step over any `EffFragStep` updating `PSTATE.DIT`
    to `imm4.getLsbD 0` and emitting `[.pc pc]`. -/
theorem step_msr_dit_imm_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {imm4 : BitVec 4}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.msrDitImm imm4))
    (heff : EffFragStep Pdelta Pdit (fun _ => imm4.getLsbD 0) fPre fPost)
    (hpd : Pdelta [.pc pc]) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownEffFrag fPost -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .msrDitImm imm4) (P := iprop(emp))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ emp))
    halign hdec heff ?_
  · have hcont :
        iprop(ownEffFrag fPost -∗ ExecAtEffRaw onExit (pc + 4#64)) ⊢
        iprop(∀ pc' : BitVec 64, (ownEffFrag fPost ∗ (⌜pc' = pc + 4#64⌝ ∗ emp)) -∗
          ExecAtEffRaw onExit pc') := by
      have h0 : iprop(ownEffFrag fPost -∗ ExecAtEffRaw onExit (pc + 4#64)) ⊢
          iprop((ownEffFrag fPost ∗ emp) -∗ ExecAtEffRaw onExit (pc + 4#64)) := by
        apply Iris.BI.wand_intro
        exact (Iris.BI.sep_mono .rfl Iris.BI.sep_emp.mp).trans (Iris.BI.wand_elim .rfl)
      exact h0.trans cont_fixed_pc_eff
    refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl ?_)).trans h
    exact Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono .rfl hcont)
  · intro s hrun hpc _
    have hdrop : iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ emp) ⊢
        StateInterp s := Iris.BI.sep_elim_left
    refine hdrop.trans ((stateInterp_setDit_advancePC s (imm4.getLsbD 0)).trans ?_)
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    have hie : instEffects s (execInstPure (.msrDitImm imm4) s) (.msrDitImm imm4) = [] := by
      rw [instEffects]
      have hb : instEffectsBase s (execInstPure (.msrDitImm imm4) s) (.msrDitImm imm4) = [] := rfl
      have hnd : nonDitDataVals s (execInstPure (.msrDitImm imm4) s) (.msrDitImm imm4) [] = [] := rfl
      rw [hb]
      cases s.dit <;> simp [hnd]
    refine pure_sep_intro_l ⟨hrun, by change s.pc + 4#64 = pc + 4#64; rw [hpc],
      rfl, by rw [hie]; exact hpd⟩ ?_
    exact Iris.BI.sep_emp.mpr.trans (Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl))

/-- Traced pure/branching register-only instruction step over any `EffFragStep`, exposing the
    `UserVaMapped` and `s.fpcr = 0#32` invariants to `heval` and checking `s'.fpcr = s.fpcr`. -/
theorem step_pure_instr_eff_frag_inv {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      UserVaMapped s.mem →
      s.fpcr = 0#32 →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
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
      s'.dit = s.dit ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      ownFrag (fragRegs rb) ∗
      ((ownEffFrag fPost ∗ ownFrag (fragRegs rb')) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb')))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s (fragRegs rb))).trans
      (pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_)
    refine (assert_pure_l (stateInterpOom_ownFrag_inv (allowOom := false) s (fragRegs rb))).trans
      (pure_sep_elim_l fun hfpcr => ?_)
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit', hfpcr'⟩ := heval s hrun hpc hrb hdit hva hfpcr
    refine (stateInterp_ownFrag_bupd_update (fun bf hrel =>
      machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa'
        hsas' hexcl' hrel hsm' hsp' (execInstPure_icache_rank_mono inst s))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => hfpcr'.trans h)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced pure/branching register-only instruction step over any `EffFragStep`. -/
theorem step_pure_instr_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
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
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      ownFrag (fragRegs rb) ∗
      ((ownEffFrag fPost ∗ ownFrag (fragRegs rb')) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_pure_instr_eff_frag_inv halign hdec heff (fun s hrun hpc hrb hdit _ _ =>
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
      heval s hrun hpc hrb hdit
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc

/-- Value observed in destination register `rt` immediately after writing `v` via `MRS`. -/
def mrsWriteResult (rt : Reg) (v : BitVec 64) : BitVec 64 :=
  match rt with
  | .xzr => 0#64
  | .gpr idx => if idx == 31#5 then 0#64 else v
  | .sp => v

/-- Traced `MRS Xt, TPIDR_EL0` (`Instr.sysReg true 0x5e82#15 rt`) step over
    `ownFrag (fragTpidr dqTp tp)` and any `EffFragStep`. -/
theorem step_mrs_tpidr_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rt : Reg} {rb : MachineRegs}
    {dqTp : Iris.DFrac} {tp : BitVec 64}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt))
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : ∀ d, Pdit d →
      Pdelta [.pc pc, .nonDit [tp]]) :
    let rb' := rb.writeReg64 rt tp
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dqTp tp)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragTpidr dqTp tp))) -∗
        ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro rb'
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word)
    (inst := .sysReg true 0x5e82#15 rt)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dqTp tp)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragTpidr dqTp tp))))
    halign hdec heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragTpidr dqTp tp))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragTpidr dqTp tp)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s _)).trans (pure_sep_elim_l fun hrel0 => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have htp : s.tpidrEl0 = tp := by
      have ht := hrel0.2.1
      have heq : (⟨tp⟩ : DiscreteVal (BitVec 64)) = ⟨s.tpidrEl0⟩ :=
        Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) ht.2)
      exact (congrArg DiscreteVal.val heq).symm
    have hs'_eq : execInstPure (.sysReg true 0x5e82#15 rt) s = (s.writeReg64 rt tp).advancePC := by
      change (s.writeReg64 rt s.tpidrEl0).advancePC = (s.writeReg64 rt tp).advancePC
      rw [htp]
    have hst' : (execInstPure (.sysReg true 0x5e82#15 rt) s).status = .Running := by
      rw [hs'_eq]; exact hrun
    have hpc' : (execInstPure (.sysReg true 0x5e82#15 rt) s).pc = pc + 4#64 := by
      simp [hs'_eq, CpuState.advancePC, CpuState.writeReg64, hpc]
    have hrb' : MachineRegs.ofState (execInstPure (.sysReg true 0x5e82#15 rt) s) = rb' := by
      simp only [hs'_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb, rb']
    have hdit' : (execInstPure (.sysReg true 0x5e82#15 rt) s).dit = s.dit := by
      rw [hs'_eq]; rfl
    have hie' : Pdelta (.pc pc :: instEffects s (execInstPure (.sysReg true 0x5e82#15 rt) s)
        (.sysReg true 0x5e82#15 rt)) := by
      have hie_eq :
          instEffects s (execInstPure (.sysReg true 0x5e82#15 rt) s) (.sysReg true 0x5e82#15 rt) =
            [.nonDit [tp]] := by
        have hbase : instEffectsBase s (execInstPure (.sysReg true 0x5e82#15 rt) s)
            (.sysReg true 0x5e82#15 rt) = [] := rfl
        have hcov : isDitCovered (.sysReg true 0x5e82#15 rt) = false := rfl
        have hnd : nonDitDataVals s (execInstPure (.sysReg true 0x5e82#15 rt) s)
            (.sysReg true 0x5e82#15 rt) [] = [s.tpidrEl0] := rfl
        unfold instEffects
        dsimp only
        rw [hbase, hcov, Bool.and_false, hnd, htp]
        rfl
      rw [hie_eq]
      exact hpd s.dit hdit
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragTpidr dqTp tp)
      (b' := fragRegs rb' • fragTpidr dqTp tp) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
          ⟨by rw [hs'_eq]; rfl, by rw [hs'_eq]; rfl⟩ (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
          (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl)
          hrel (by rw [hs'_eq]; rfl) (by rw [hs'_eq]; rfl))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => (execInstPure_fpcr_eq _ (fun _ hc => by cases hc)).trans h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

private theorem syscallTrace_filterMap_no_syscall {α : Type} (xs : List α)
    (f : α → Option Effect)
    (h : ∀ x e, f x = some e → ∀ ev, e ≠ .syscall ev) :
    syscallTrace (xs.filterMap f) = [] := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filterMap_cons]
    cases hf : f a with
    | none => exact ih
    | some e =>
      have hne := h a e hf
      cases e with
      | syscall ev => exact absurd rfl (hne ev)
      | pc _ | branch _ | memRead _ _ | memWrite _ _ | nonDit _ | divOp _ _ _ _ | varTime | svcObs _ _ =>
        exact ih

private theorem syscallTrace_append (xs ys : List Effect) :
    syscallTrace (xs ++ ys) = syscallTrace xs ++ syscallTrace ys := by
  simp [syscallTrace, List.filterMap_append]

private theorem syscallTrace_map_no_syscall {α : Type} (xs : List α)
    (f : α → Effect) (h : ∀ x ev, f x ≠ .syscall ev) :
    syscallTrace (xs.map f) = [] := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, syscallTrace, List.filterMap_cons]
    cases hf : f a with
    | syscall ev => exact absurd hf (h a ev)
    | pc _ | branch _ | memRead _ _ | memWrite _ _ | nonDit _ | divOp _ _ _ _ | varTime | svcObs _ _ =>
      exact ih

private theorem syscallTrace_flatMap_no_syscall {α : Type} (xs : List α)
    (f : α → List Effect) (h : ∀ x, syscallTrace (f x) = []) :
    syscallTrace (xs.flatMap f) = [] := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    rw [List.flatMap_cons, syscallTrace_append, h a, ih]; rfl

private theorem syscallTrace_simdElemEffects (isLoad : Bool) (s : State) (elemBytes : Nat) :
    ∀ (k : Nat) (rawEa : BitVec 64),
      syscallTrace (simdElemEffects isLoad s rawEa elemBytes k) = []
  | 0, _ => rfl
  | k + 1, rawEa => by
    cases isLoad <;>
      simp only [simdElemEffects, syscallTrace, List.filterMap_cons, Bool.false_eq_true, ↓reduceIte] <;>
      exact syscallTrace_simdElemEffects _ s elemBytes k _

private theorem syscallTrace_ite {c : Prop} [Decidable c] {xs ys : List Effect}
    (hx : syscallTrace xs = []) (hy : syscallTrace ys = []) :
    syscallTrace (if c then xs else ys) = [] := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

private theorem syscallTrace_map_append_varTime {α : Type} (xs : List α) (f : α → Effect)
    (h : ∀ x ev, f x ≠ .syscall ev) :
    syscallTrace (xs.map f ++ [.varTime]) = [] := by
  rw [syscallTrace_append, syscallTrace_map_no_syscall xs f h]; rfl

private theorem syscallTrace_varTime_cons_filterMap {α : Type} (xs : List α)
    (f : α → Option Effect) (h : ∀ x e, f x = some e → ∀ ev, e ≠ .syscall ev) :
    syscallTrace (.varTime :: xs.filterMap f) = [] :=
  syscallTrace_filterMap_no_syscall xs f h

/-- Every non-`SVC #0` instruction emits zero `SyscallEvent`s (`syscallTrace (instEffects ...) = []`),
    regardless of `PSTATE.DIT`. -/
theorem syscallTrace_instEffects_non_svc (s s' : State) (inst : Instr)
    (h_not_svc : inst ≠ .system false 0#16) :
    syscallTrace (instEffects s s' inst) = [] := by
  have hbase : syscallTrace (instEffectsBase s s' inst) = [] := by
    cases inst with
    | dataProc2 _ op _ _ _ => cases op <;> rfl
    | system isHalt imm =>
      have hcond : (!isHalt && imm == 0#16) = false := by
        cases isHalt with
        | true => rfl
        | false =>
          by_cases himm : imm = 0#16
          · exact absurd (by subst himm; rfl) h_not_svc
          · simp [Bool.eq_false_iff, beq_iff_eq, himm]
      change syscallTrace (if (!isHalt && imm == 0#16) then linuxSvcEffects s s' else [.varTime]) = []
      rw [hcond]; rfl
    | sve op =>
      cases op with
      | ld1Imm kind _ _ _ _ _ _ _ | ld1Reg kind _ _ _ _ _ _ _ =>
        cases kind with
        | firstFault | nonFault => rfl
        | normal | nonTemporal =>
          exact syscallTrace_map_append_varTime _ _ (fun _ _ h => by cases h)
      | st1Imm _ _ _ _ _ _ _ | st1Reg _ _ _ _ _ _ _
      | ld1rqImm _ _ _ _ _ | ld1rqReg _ _ _ _ _
      | ldNImm _ _ _ _ _ _ | ldNReg _ _ _ _ _ _
      | stNImm _ _ _ _ _ _ | stNReg _ _ _ _ _ _ =>
        exact syscallTrace_map_append_varTime _ _ (fun _ _ h => by cases h)
      | ld1GatherScalarVec _ _ _ firstFault _ _ _ _ _ _ _ | ld1GatherVecImm _ _ _ firstFault _ _ _ _ =>
        cases firstFault with
        | true => rfl
        | false =>
          exact syscallTrace_varTime_cons_filterMap _ _ (fun _ _ hf _ => by
            repeat (first | (cases hf; intro h; cases h) | cases hf | split at hf))
      | st1ScatterScalarVec _ _ _ _ _ _ _ _ _ | st1ScatterVecImm _ _ _ _ _ _ =>
        exact syscallTrace_varTime_cons_filterMap _ _ (fun _ _ hf _ => by
          repeat (first | (cases hf; intro h; cases h) | cases hf | split at hf))
      | _ => rfl
    | _ =>
      repeat (first | rfl | exact syscallTrace_simdElemEffects _ _ _ _ _ | apply syscallTrace_ite)
  unfold instEffects
  split
  · exact hbase
  · dsimp only
    split
    · exact hbase
    · rw [syscallTrace_append, hbase]; rfl


/-- Traced memory load instruction step exposing `UserVaMapped s.mem` and `s.fpcr = 0#32`. -/
theorem step_mem_read_eff_frag_va {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      UserVaMapped s.mem →
      s.fpcr = 0#32 →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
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
      s'.dit = s.dit ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs))))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsTo ea dq bs)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans (pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_)
    refine (assert_pure_l (stateInterpOom_ownFrag_inv (allowOom := false) s _)).trans
      (pure_sep_elim_l fun hfpcr => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea dq bs • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcan, hrbytes, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit', hfpcr'⟩ := heval s hrun hpc hrb hdit hva hfpcr hcan hrbytes hr8
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragPtsTo ea dq bs)
      (b' := fragRegs rb' • fragPtsTo ea dq bs) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hrel hsm' hsp' (execInstPure_icache_rank_mono inst s))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => hfpcr'.trans h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced memory load instruction step (`LDR*`, `LDP*`, `LDR` literal, `LDR`/`LDP` SIMD) over
    `fragPtsTo ea dq bs` and any `EffFragStep`. -/
theorem step_mem_read_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Iris.DFrac} {bs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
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
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq bs)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq bs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_mem_read_eff_frag_va halign hdec heff (fun s hrun hpc hrb hdit _ _ hcan hrbytes hr8 =>
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
      heval s hrun hpc hrb hdit hcan hrbytes hr8
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc

/-- Traced pair-load instruction step over two adjacent byte ranges exposing `UserVaMapped s.mem`
    and `s.fpcr = 0#32`. -/
theorem step_mem_read_pair_eff_frag_va {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq1 dq2 : Iris.DFrac} {bs1 bs2 : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      UserVaMapped s.mem →
      s.fpcr = 0#32 →
      s.mem.canRead ea (bs1 ++ bs2).length = true →
      s.mem.readBytes ea (bs1 ++ bs2).length = bs1 ++ bs2 →
      (∀ (i : Nat) (hi : i < (bs1 ++ bs2).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs1 ++ bs2)[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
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
      s'.dit = s.dit ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
      ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
      ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2))))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    let fPair : MachineFrag := fragPtsTo ea dq1 bs1 • fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
            ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fPair)) := by
      have hjoin :
          iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
            ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) =
          ownFrag (fragRegs rb • fPair) := by
        dsimp only [fPair]
        rw [ownFrag_op, ownFrag_op]
      rw [hjoin]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans (pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_)
    refine (assert_pure_l (stateInterpOom_ownFrag_inv (allowOom := false) s _)).trans
      (pure_sep_elim_l fun hfpcr => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_1 : MachineRelProp s (fragPtsTo ea dq1 bs1 • (fragRegs rb • fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) := by
      have hp : fragRegs rb • fPair = fragPtsTo ea dq1 bs1 • (fragRegs rb • fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2) := by
        dsimp only [fPair]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb) (y := fragPtsTo ea dq1 bs1), ← Iris.ORA.assoc]
      exact hp ▸ hrel0
    have hrel_2 : MachineRelProp s (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2 • (fragRegs rb • fragPtsTo ea dq1 bs1)) := by
      have hp : fragRegs rb • fPair = fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2 • (fragRegs rb • fragPtsTo ea dq1 bs1) := by
        dsimp only [fPair]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb • fragPtsTo ea dq1 bs1)]
      exact hp ▸ hrel0
    obtain ⟨_, hcan1, hrbytes1, hr8_1⟩ := canRead_and_readBytes_of_fragPtsTo hrel_1
    obtain ⟨_, hcan2, hrbytes2, hr8_2⟩ := canRead_and_readBytes_of_fragPtsTo hrel_2
    have hallPerm_add : ∀ {V : Type} (m : AsmCore.Mem V) (p : Option AsmCore.Perm → Bool)
        (a : BitVec 64) (n1 n2 : Nat),
        m.allPerm p a (n1 + n2) = (m.allPerm p a n1 && m.allPerm p (a + BitVec.ofNat 64 n1) n2) := by
      intro V m p a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.allPerm]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.allPerm, AsmCore.Mem.allPerm, ih, Bool.and_assoc]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hallMeta_add : ∀ {V : Type} [AsmCore.VmMeta V] (m : AsmCore.Mem V)
        (a : BitVec 64) (n1 n2 : Nat),
        m.allMetaReadable a (n1 + n2) = (m.allMetaReadable a n1 && m.allMetaReadable (a + BitVec.ofNat 64 n1) n2) := by
      intro V _ m a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.allMetaReadable]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.allMetaReadable, AsmCore.Mem.allMetaReadable, ih, Bool.and_assoc]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hreadBytes_add : ∀ {V : Type} (m : AsmCore.Mem V) (a : BitVec 64) (n1 n2 : Nat),
        m.readBytes a (n1 + n2) = m.readBytes a n1 ++ m.readBytes (a + BitVec.ofNat 64 n1) n2 := by
      intro V m a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.readBytes]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.readBytes, AsmCore.Mem.readBytes, List.cons_append, ih]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hcan : s.mem.canRead ea (bs1 ++ bs2).length = true := by
      rw [List.length_append]
      simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at hcan1 hcan2 ⊢
      rw [hallPerm_add, hallMeta_add, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hcan1.1, hcan2.1⟩, ⟨hcan1.2, hcan2.2⟩⟩
    have hrbytes : s.mem.readBytes ea (bs1 ++ bs2).length = bs1 ++ bs2 := by
      rw [List.length_append, hreadBytes_add, hrbytes1, hrbytes2]
    have hr8 : ∀ (i : Nat) (hi : i < (bs1 ++ bs2).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs1 ++ bs2)[i]'hi := by
      intro i hi
      by_cases h1 : i < bs1.length
      · rw [List.getElem_append_left h1]
        exact hr8_1 i h1
      · have h2 : i - bs1.length < bs2.length := by rw [List.length_append] at hi; omega
        rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
        have haddr : ea + BitVec.ofNat 64 i = (ea + BitVec.ofNat 64 bs1.length) + BitVec.ofNat 64 (i - bs1.length) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (Nat.le_of_not_lt h1)]
        rw [haddr]
        exact hr8_2 (i - bs1.length) h2
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit', hfpcr'⟩ := heval s hrun hpc hrb hdit hva hfpcr hcan hrbytes hr8
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fPair)
      (b' := fragRegs rb' • fPair) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hrel hsm' hsp' (execInstPure_icache_rank_mono inst s))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => hfpcr'.trans h)).trans ?_
    have hsplit : ownFrag (fragRegs rb' • fPair) =
        iprop(ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
          ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) := by
      dsimp only [fPair]
      rw [ownFrag_op, ownFrag_op]
    rw [hsplit]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced pair-load instruction step over two adjacent byte ranges with independent fractional
    permissions `dq1` and `dq2` (`LDP` 64-bit / SIMD pair loads). -/
theorem step_mem_read_pair_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq1 dq2 : Iris.DFrac} {bs1 bs2 : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea (bs1 ++ bs2).length = true →
      s.mem.readBytes ea (bs1 ++ bs2).length = bs1 ++ bs2 →
      (∀ (i : Nat) (hi : i < (bs1 ++ bs2).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs1 ++ bs2)[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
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
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_mem_read_pair_eff_frag_va halign hdec heff (fun s hrun hpc hrb hdit _ _ hcan hrbytes hr8 =>
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
      heval s hrun hpc hrb hdit hcan hrbytes hr8
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc

/-- Traced quad-load instruction step over four adjacent byte ranges exposing `UserVaMapped s.mem`
    and `s.fpcr = 0#32`. -/
theorem step_mem_read_quad_eff_frag_va {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq0 dq1 dq2 dq3 : Iris.DFrac} {bs0 bs1 bs2 bs3 : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      UserVaMapped s.mem →
      s.fpcr = 0#32 →
      s.mem.canRead ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = true →
      s.mem.readBytes ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = bs0 ++ bs1 ++ bs2 ++ bs3 →
      (∀ (i : Nat) (hi : i < (bs0 ++ bs1 ++ bs2 ++ bs3).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs0 ++ bs1 ++ bs2 ++ bs3)[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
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
      s'.dit = s.dit ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq0 bs0) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq0 bs0) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  let f0 : MachineFrag := fragPtsTo ea dq0 bs0
  let f1 : MachineFrag := fragPtsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1
  let f2 : MachineFrag := fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2
  let f3 : MachineFrag := fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag f0 ∗ ownFrag f1 ∗ ownFrag f2 ∗ ownFrag f3))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗
      (ownFrag (fragRegs rb') ∗ ownFrag f0 ∗ ownFrag f1 ∗ ownFrag f2 ∗ ownFrag f3)))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    let fQuad : MachineFrag := f0 • (f1 • (f2 • f3))
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag f0 ∗ ownFrag f1 ∗ ownFrag f2 ∗ ownFrag f3)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fQuad)) := by
      have hjoin :
          iprop(ownFrag (fragRegs rb) ∗ ownFrag f0 ∗ ownFrag f1 ∗ ownFrag f2 ∗ ownFrag f3) =
          ownFrag (fragRegs rb • fQuad) := by
        dsimp only [fQuad]
        rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
      rw [hjoin]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans (pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_)
    refine (assert_pure_l (stateInterpOom_ownFrag_inv (allowOom := false) s _)).trans
      (pure_sep_elim_l fun hfpcr => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_0 : MachineRelProp s (f0 • (fragRegs rb • (f1 • (f2 • f3)))) := by
      have hp : fragRegs rb • fQuad = f0 • (fragRegs rb • (f1 • (f2 • f3))) := by
        dsimp only [fQuad]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb) (y := f0), ← Iris.ORA.assoc]
      exact hp ▸ hrel0
    have hrel_1 : MachineRelProp s (f1 • (fragRegs rb • (f0 • (f2 • f3)))) := by
      have hp : fragRegs rb • fQuad = f1 • (fragRegs rb • (f0 • (f2 • f3))) := by
        dsimp only [fQuad]
        rw [Iris.ORA.assoc (x := f0), Iris.ORA.comm (x := f0) (y := f1), ← Iris.ORA.assoc (x := f1)]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb) (y := f1), ← Iris.ORA.assoc]
      exact hp ▸ hrel0
    have hrel_2 : MachineRelProp s (f2 • (fragRegs rb • (f0 • (f1 • f3)))) := by
      have hp : fragRegs rb • fQuad = f2 • (fragRegs rb • (f0 • (f1 • f3))) := by
        dsimp only [fQuad]
        rw [Iris.ORA.assoc (x := f1), Iris.ORA.comm (x := f1) (y := f2), ← Iris.ORA.assoc (x := f2)]
        rw [Iris.ORA.assoc (x := f0), Iris.ORA.comm (x := f0) (y := f2), ← Iris.ORA.assoc (x := f2)]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb) (y := f2), ← Iris.ORA.assoc]
      exact hp ▸ hrel0
    have hrel_3 : MachineRelProp s (f3 • (fragRegs rb • (f0 • (f1 • f2)))) := by
      have hp : fragRegs rb • fQuad = f3 • (fragRegs rb • (f0 • (f1 • f2))) := by
        dsimp only [fQuad]
        rw [Iris.ORA.comm (x := f2) (y := f3)]
        rw [Iris.ORA.assoc (x := f1), Iris.ORA.comm (x := f1) (y := f3), ← Iris.ORA.assoc (x := f3)]
        rw [Iris.ORA.assoc (x := f0), Iris.ORA.comm (x := f0) (y := f3), ← Iris.ORA.assoc (x := f3)]
        rw [Iris.ORA.assoc, Iris.ORA.comm (x := fragRegs rb) (y := f3), ← Iris.ORA.assoc]
      exact hp ▸ hrel0
    obtain ⟨_, hcan0, hrbytes0, hr8_0⟩ := canRead_and_readBytes_of_fragPtsTo hrel_0
    obtain ⟨_, hcan1, hrbytes1, hr8_1⟩ := canRead_and_readBytes_of_fragPtsTo hrel_1
    obtain ⟨_, hcan2, hrbytes2, hr8_2⟩ := canRead_and_readBytes_of_fragPtsTo hrel_2
    obtain ⟨_, hcan3, hrbytes3, hr8_3⟩ := canRead_and_readBytes_of_fragPtsTo hrel_3
    have hallPerm_add : ∀ {V : Type} (m : AsmCore.Mem V) (p : Option AsmCore.Perm → Bool)
        (a : BitVec 64) (n1 n2 : Nat),
        m.allPerm p a (n1 + n2) = (m.allPerm p a n1 && m.allPerm p (a + BitVec.ofNat 64 n1) n2) := by
      intro V m p a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.allPerm]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.allPerm, AsmCore.Mem.allPerm, ih, Bool.and_assoc]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hallMeta_add : ∀ {V : Type} [AsmCore.VmMeta V] (m : AsmCore.Mem V)
        (a : BitVec 64) (n1 n2 : Nat),
        m.allMetaReadable a (n1 + n2) = (m.allMetaReadable a n1 && m.allMetaReadable (a + BitVec.ofNat 64 n1) n2) := by
      intro V _ m a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.allMetaReadable]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.allMetaReadable, AsmCore.Mem.allMetaReadable, ih, Bool.and_assoc]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hreadBytes_add : ∀ {V : Type} (m : AsmCore.Mem V) (a : BitVec 64) (n1 n2 : Nat),
        m.readBytes a (n1 + n2) = m.readBytes a n1 ++ m.readBytes (a + BitVec.ofNat 64 n1) n2 := by
      intro V m a n1 n2
      induction n1 generalizing a with
      | zero => simp [AsmCore.Mem.readBytes]
      | succ k ih =>
          rw [Nat.succ_add, AsmCore.Mem.readBytes, AsmCore.Mem.readBytes, List.cons_append, ih]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k]
    have hcan_add : ∀ {V : Type} [AsmCore.VmMeta V] (m : AsmCore.Mem V) (a : BitVec 64) (n1 n2 : Nat),
        m.canRead a n1 = true → m.canRead (a + BitVec.ofNat 64 n1) n2 = true →
        m.canRead a (n1 + n2) = true := by
      intro V _ m a n1 n2 hc1 hc2
      simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at hc1 hc2 ⊢
      rw [hallPerm_add, hallMeta_add, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hc1.1, hc2.1⟩, ⟨hc1.2, hc2.2⟩⟩
    have hAddr2 : (ea + BitVec.ofNat 64 bs0.length) + BitVec.ofNat 64 bs1.length =
        ea + BitVec.ofNat 64 (bs0.length + bs1.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hAddr3 : (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) + BitVec.ofNat 64 bs2.length =
        ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hcan01 : s.mem.canRead ea (bs0.length + bs1.length) = true :=
      hcan_add s.mem ea bs0.length bs1.length hcan0 hcan1
    have hcan012 : s.mem.canRead ea (bs0.length + bs1.length + bs2.length) = true :=
      hcan_add s.mem ea (bs0.length + bs1.length) bs2.length hcan01 hcan2
    have hcan : s.mem.canRead ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = true := by
      have hlen : (bs0 ++ bs1 ++ bs2 ++ bs3).length =
          bs0.length + bs1.length + bs2.length + bs3.length := by
        simp [List.length_append, Nat.add_assoc]
      rw [hlen]
      exact hcan_add s.mem ea (bs0.length + bs1.length + bs2.length) bs3.length hcan012 hcan3
    have hrbytes : s.mem.readBytes ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = bs0 ++ bs1 ++ bs2 ++ bs3 := by
      have hlen : (bs0 ++ bs1 ++ bs2 ++ bs3).length =
          ((bs0.length + bs1.length) + bs2.length) + bs3.length := by
        simp [List.length_append]; omega
      rw [hlen, hreadBytes_add, hreadBytes_add, hreadBytes_add,
        hrbytes0, hrbytes1, hrbytes2, hrbytes3]
    have hr8 : ∀ (i : Nat) (hi : i < (bs0 ++ bs1 ++ bs2 ++ bs3).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs0 ++ bs1 ++ bs2 ++ bs3)[i]'hi := by
      intro i hi
      have hlen01 : (bs0 ++ bs1).length = bs0.length + bs1.length := List.length_append
      have hlen012 : (bs0 ++ bs1 ++ bs2).length = bs0.length + bs1.length + bs2.length := by
        simp [List.length_append]; omega
      have hlenAll : (bs0 ++ bs1 ++ bs2 ++ bs3).length =
          bs0.length + bs1.length + bs2.length + bs3.length := by
        simp [List.length_append]; omega
      by_cases h2 : i < (bs0 ++ bs1 ++ bs2).length
      · rw [List.getElem_append_left h2]
        by_cases h1 : i < (bs0 ++ bs1).length
        · rw [List.getElem_append_left h1]
          by_cases h0 : i < bs0.length
          · rw [List.getElem_append_left h0]
            exact hr8_0 i h0
          · have hk : i - bs0.length < bs1.length := by omega
            have haddr : ea + BitVec.ofNat 64 i =
                (ea + BitVec.ofNat 64 bs0.length) + BitVec.ofNat 64 (i - bs0.length) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (Nat.le_of_not_lt h0)]
            rw [List.getElem_append_right (Nat.le_of_not_lt h0), haddr]
            exact hr8_1 (i - bs0.length) hk
        · have hk : i - (bs0 ++ bs1).length < bs2.length := by omega
          have haddr : ea + BitVec.ofNat 64 i =
              (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) +
                BitVec.ofNat 64 (i - (bs0 ++ bs1).length) := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hlen01,
              Nat.add_sub_of_le (Nat.le_of_not_lt h1)]
          rw [List.getElem_append_right (Nat.le_of_not_lt h1), haddr]
          exact hr8_2 (i - (bs0 ++ bs1).length) hk
      · have hk : i - (bs0 ++ bs1 ++ bs2).length < bs3.length := by omega
        have haddr : ea + BitVec.ofNat 64 i =
            (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) +
              BitVec.ofNat 64 (i - (bs0 ++ bs1 ++ bs2).length) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hlen012,
            Nat.add_sub_of_le (Nat.le_of_not_lt h2)]
        rw [List.getElem_append_right (Nat.le_of_not_lt h2), haddr]
        exact hr8_3 (i - (bs0 ++ bs1 ++ bs2).length) hk
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit', hfpcr'⟩ := heval s hrun hpc hrb hdit hva hfpcr hcan hrbytes hr8
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fQuad)
      (b' := fragRegs rb' • fQuad) (fun bf hrel => by
        rw [← Iris.ORA.assoc] at hrel ⊢
        exact machineRelProp_update_regs hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hrel hsm' hsp' (execInstPure_icache_rank_mono inst s))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => hfpcr'.trans h)).trans ?_
    have hsplit : ownFrag (fragRegs rb' • fQuad) =
        iprop(ownFrag (fragRegs rb') ∗ ownFrag f0 ∗ ownFrag f1 ∗ ownFrag f2 ∗ ownFrag f3) := by
      dsimp only [fQuad]
      rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    rw [hsplit]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced quad-load instruction step over four adjacent byte ranges with independent fractional
    permissions `dq0`..`dq3` (`LD4` 64-byte quad loads). -/
theorem step_mem_read_quad_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq0 dq1 dq2 dq3 : Iris.DFrac} {bs0 bs1 bs2 bs3 : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = true →
      s.mem.readBytes ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = bs0 ++ bs1 ++ bs2 ++ bs3 →
      (∀ (i : Nat) (hi : i < (bs0 ++ bs1 ++ bs2 ++ bs3).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs0 ++ bs1 ++ bs2 ++ bs3)[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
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
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea dq0 bs0) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea dq0 bs0) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2) ∗
        ownFrag (fragPtsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_mem_read_quad_eff_frag_va halign hdec heff (fun s hrun hpc hrb hdit _ _ hcan hrbytes hr8 =>
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
      heval s hrun hpc hrb hdit hcan hrbytes hr8
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc

/-- Traced memory store instruction step onto uninitialized writable bytes exposing
    `UserVaMapped s.mem` and `s.fpcr = 0#32`. -/
theorem step_mem_write_uninit_eff_frag_va {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      UserVaMapped s.mem →
      s.fpcr = 0#32 →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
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
      s'.dit = s.dit ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsToUninit ea newBs.length)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans (pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_)
    refine (assert_pure_l (stateInterpOom_ownFrag_inv (allowOom := false) s _)).trans
      (pure_sep_elim_l fun hfpcr => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_uninit : MachineRelProp s (fragPtsToUninit ea newBs.length • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_uninit
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit', hfpcr'⟩ := heval s hrun hpc hrb hdit hva hfpcr hcw
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragPtsToUninit ea newBs.length)
      (b' := fragRegs rb' • fragPtsTo ea (.own 1) newBs) (fun bf hrel => by
        have hrel_comm : MachineRelProp s (fragPtsToUninit ea newBs.length • (fragRegs rb • bf)) := by
          have heq : (fragRegs rb • fragPtsToUninit ea newBs.length) • bf =
              fragPtsToUninit ea newBs.length • (fragRegs rb • bf) := by
            rw [Iris.ORA.comm (x := fragRegs rb) (y := fragPtsToUninit ea newBs.length),
                ← Iris.ORA.assoc]
          rwa [← heq]
        have hmem_upd := machineRelProp_setMem_writeBytes_uninit hrel_comm
        have hcomm_out : (fragRegs rb' • fragPtsTo ea (.own 1) newBs) • bf =
            fragRegs rb' • (fragPtsTo ea (.own 1) newBs • bf) :=
          Iris.ORA.assoc.symm
        rw [hcomm_out]
        have hcomm_in : fragPtsTo ea (.own 1) newBs • (fragRegs rb • bf) =
            fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf) := by
          rw [Iris.ORA.comm (x := fragPtsTo ea (.own 1) newBs) (y := fragRegs rb • bf),
              ← Iris.ORA.assoc,
              Iris.ORA.comm (x := bf) (y := fragPtsTo ea (.own 1) newBs)]
        rw [hcomm_in] at hmem_upd
        exact machineRelProp_update_regs (s := s.setMem (s.mem.writeBytes ea newBs))
          hrb' hmem' htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
          hsa' hsas' hexcl' hmem_upd hsm' hsp' (execInstPure_icache_rank_mono inst s))
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => hfpcr'.trans h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced memory store instruction step (`STR*`, `STP`, `STR`/`STP` SIMD) onto uninitialized
    writable bytes over any `EffFragStep`. -/
theorem step_mem_write_uninit_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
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
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_mem_write_uninit_eff_frag_va halign hdec heff (fun s hrun hpc hrb hdit _ _ hcw =>
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
      heval s hrun hpc hrb hdit hcw
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc

/-- Traced memory store instruction step overwriting initialized writable bytes exposing
    `UserVaMapped s.mem` and `s.fpcr = 0#32`. -/
theorem step_mem_write_eff_frag_va {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      UserVaMapped s.mem →
      s.fpcr = 0#32 →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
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
      s'.dit = s.dit ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have huninit :
      ownFrag (fragPtsTo ea (.own 1) oldBs) ⊢ |==> ownFrag (fragPtsToUninit ea newBs.length) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full ea oldBs
  have hinner :
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ⊢
      iprop(|==> (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length))) :=
    (Iris.BI.sep_mono .rfl huninit).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  have h1 :
      iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
        ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
          ExecAtEffRaw onExit nextPc)) ⊢
      iprop(|==> (ownFrag (fragCodeAt pc (leBytes32 word)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
        ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
          ExecAtEffRaw onExit nextPc))) := by
    have hmid :
        iprop((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
          ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
            ExecAtEffRaw onExit nextPc)) ⊢
        iprop(|==> ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
          ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
            ExecAtEffRaw onExit nextPc))) :=
      (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
    have hmid1 :
        iprop(ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
            ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
              ExecAtEffRaw onExit nextPc))) ⊢
        iprop(|==> (ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea newBs.length)) ∗
            ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
              ExecAtEffRaw onExit nextPc)))) :=
      (Iris.BI.sep_mono .rfl hmid).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    exact (Iris.BI.sep_mono .rfl hmid1).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  exact h1.trans ((Iris.BIUpdate.mono (step_mem_write_uninit_eff_frag_va halign hdec heff heval h_not_svc)).trans bupd_execAtEffRaw)

/-- Traced memory store instruction step (`STR*`, `STP`, `STR`/`STP` SIMD) overwriting initialized
    writable bytes over any `EffFragStep`. -/
theorem step_mem_write_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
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
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_mem_write_eff_frag_va halign hdec hlen heff (fun s hrun hpc hrb hdit _ _ hcw =>
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
      heval s hrun hpc hrb hdit hcw
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc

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

private theorem state_writeReg32_dit (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).dit = s.dit := by cases r <;> rfl

private theorem state_writeReg32_icache (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg .W32 r v).icache = s.icache := by cases r <;> rfl

private theorem machineRelProp_update_regs_excl_le {s s' : State} {rb rb' : MachineRegs}
    {bf : MachineFrag}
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
    (hrel : MachineRelProp s (fragRegs rb • bf))
    (hsm : s'.sigMask = s.sigMask)
    (hsp : s'.sigPending = s.sigPending)
    (hic : s'.icache = s.icache) :
    MachineRelProp s' (fragRegs rb' • bf) := by
  rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                    hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                    hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom, hr_ic⟩
  dsimp only [arm64LinuxCpuView] at *
  obtain ⟨hbf_regs, _⟩ := exclOptRel_op_some_frame_none hr_regs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr_oom,
    ⟨fun a ag hag => by simpa [arm64LinuxCpuView, hic] using hr_ic.1 a ag hag,
     fun a r hr => by simpa [arm64LinuxCpuView, hmem, hic] using hr_ic.2 a r hr⟩⟩
  · show ExclOptRel (fun r => MachineRegs.ofState s' = r) (some (Iris.Excl.excl ⟨rb'⟩) • bf.regs)
    rw [hbf_regs]
    exact hrb'
  · dsimp only [arm64LinuxCpuView]; rw [htpidr]; exact hr_tpidr
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_data
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_code
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_anon
  · dsimp only [arm64LinuxCpuView]; rcases hbrk with ⟨hbs, hb⟩
    rw [show s'.os.brkStart = s.os.brkStart from hbs, show s'.os.brk = s.os.brk from hb]; exact hr_brk
  · dsimp only [arm64LinuxCpuView]; show s'.physMemAvail ≥ _; rw [hphys]; exact hr_phys
  · dsimp only [arm64LinuxCpuView]; rw [show s'.os.fs = s.os.fs from hfs]; exact hr_fds
  · dsimp only [arm64LinuxCpuView]; change _ ≤ freeDynamicFds s'.fs; rw [hfs]; exact hr_fdc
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
  · change DfracAgreePredOptRel (FsViewRel s'.os) bf.fsEntries
    change DfracAgreePredOptRel (FsViewRel s.os) bf.fsEntries at hr_fs
    cases h : bf.fsEntries with
    | none => trivial
    | some p =>
      rw [h] at hr_fs
      obtain ⟨hdq, v, hag, hv⟩ := hr_fs
      refine ⟨hdq, v, hag, ?_⟩
      have hfs' : s'.os.fs = s.os.fs := hfs
      cases v <;> simpa [FsViewRel, hfs'] using hv
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_vas
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun acts => s'.sigActions = acts) _; rw [hsa]; exact hr_sa
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun sas => s'.sigAltStack = sas) _; rw [hsas]; exact hr_sas
  · intro k0 hk0
    dsimp only [arm64LinuxCpuView]
    exact Nat.le_trans hexcl (hr_excl k0 hk0)
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun mask => s'.sigMask = mask) _; rw [hsm]; exact hr_sm
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun pend => s'.sigPending = pend) _; rw [hsp]; exact hr_sp

private theorem machineRelProp_update_regs_excl_dec {s s' : State} {rb rb' : MachineRegs}
    {k : Nat} {bf : MachineFrag}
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
    (hrel : MachineRelProp s ((fragRegs rb • fragExclFuel k) • bf))
    (hsm : s'.sigMask = s.sigMask)
    (hsp : s'.sigPending = s.sigPending)
    (hic : s'.icache = s.icache) :
    MachineRelProp s' ((fragRegs rb' • fragExclFuel (k - 1)) • bf) := by
  rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                    hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                    hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom, hr_ic⟩
  dsimp only [arm64LinuxCpuView] at *
  have hregs_lhs :
      ((fragRegs rb • fragExclFuel k) • bf).regs = some (Iris.Excl.excl ⟨rb⟩) • bf.regs := rfl
  rw [hregs_lhs] at hr_regs
  obtain ⟨hbf_regs, _⟩ := exclOptRel_op_some_frame_none hr_regs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr_oom,
    ⟨fun a ag hag => by simpa [arm64LinuxCpuView, hic] using hr_ic.1 a ag hag,
     fun a r hr => by simpa [arm64LinuxCpuView, hmem, hic] using hr_ic.2 a r hr⟩⟩
  · show ExclOptRel (fun r => MachineRegs.ofState s' = r) (some (Iris.Excl.excl ⟨rb'⟩) • bf.regs)
    rw [hbf_regs]
    exact hrb'
  · dsimp only [arm64LinuxCpuView]; rw [htpidr]; exact hr_tpidr
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_data
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_code
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_anon
  · dsimp only [arm64LinuxCpuView]; rcases hbrk with ⟨hbs, hb⟩
    rw [show s'.os.brkStart = s.os.brkStart from hbs, show s'.os.brk = s.os.brk from hb]; exact hr_brk
  · dsimp only [arm64LinuxCpuView]; show s'.physMemAvail ≥ _; rw [hphys]; exact hr_phys
  · dsimp only [arm64LinuxCpuView]; rw [show s'.os.fs = s.os.fs from hfs]; exact hr_fds
  · dsimp only [arm64LinuxCpuView]; change _ ≤ freeDynamicFds s'.fs; rw [hfs]; exact hr_fdc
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
  · change DfracAgreePredOptRel (FsViewRel s'.os) bf.fsEntries
    change DfracAgreePredOptRel (FsViewRel s.os) bf.fsEntries at hr_fs
    cases h : bf.fsEntries with
    | none => trivial
    | some p =>
      rw [h] at hr_fs
      obtain ⟨hdq, v, hag, hv⟩ := hr_fs
      refine ⟨hdq, v, hag, ?_⟩
      have hfs' : s'.os.fs = s.os.fs := hfs
      cases v <;> simpa [FsViewRel, hfs'] using hv
  · dsimp only [arm64LinuxCpuView]; rw [hmem]; exact hr_vas
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun acts => s'.sigActions = acts) _; rw [hsa]; exact hr_sa
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun sas => s'.sigAltStack = sas) _; rw [hsas]; exact hr_sas
  · intro k0 hk0
    dsimp only [arm64LinuxCpuView]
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
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun mask => s'.sigMask = mask) _; rw [hsm]; exact hr_sm
  · dsimp only [arm64LinuxCpuView]; change ExclOptRel (fun pend => s'.sigPending = pend) _; rw [hsp]; exact hr_sp

private theorem machineRelProp_ptsTo_full_to_uninit {s : State} {addr : BitVec 64}
    {bs : List (BitVec 8)} {bf : MachineFrag}
    (hlen : bs.length ≤ 2 ^ 64)
    (hrel : MachineRelProp s (fragPtsTo addr (.own 1) bs • bf)) :
    MachineRelProp s (fragPtsToUninit addr bs.length • bf) := by
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin,
                    hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  refine ⟨hregs, htpidr, ?_, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin,
          hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  intro a c hc
  change ((fragPtsToUninit addr bs.length).dataMem a) • (bf.dataMem a) = some c at hc
  by_cases hidx : (a - addr).toNat < bs.length
  · let b := bs[(a - addr).toNat]'hidx
    have hfrag_q : (fragPtsTo addr (.own 1) bs).dataMem a =
        some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b))) := by
      simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
    have hcell : ∀ c0,
        Iris.ORA.op (some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b)) : DataCellUR))
          (bf.dataMem a) = some c0 → DataCellRel s.mem a c0 := by
      intro c0 hc0
      apply hdata a c0
      change (fragPtsTo addr (.own 1) bs).dataMem a • bf.dataMem a = some c0
      rw [hfrag_q]; exact hc0
    obtain ⟨hbfa, hperm, hnlf, _⟩ := dataCellRel_op_own_one_frame_none hcell
    have hfrag_u : (fragPtsToUninit addr bs.length).dataMem a =
        some (.inl (.excl (DiscreteVal.mk .uninit))) := by
      simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
    rw [hfrag_u, hbfa] at hc
    injection hc with hc_eq
    subst hc_eq
    exact ⟨hperm, hnlf⟩
  · have hfrag_u : (fragPtsToUninit addr bs.length).dataMem a = none := by
      simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
    have hfrag_q : (fragPtsTo addr (.own 1) bs).dataMem a = none := by
      simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
    apply hdata a c
    change (fragPtsTo addr (.own 1) bs).dataMem a • bf.dataMem a = some c
    rw [hfrag_q]; rw [hfrag_u] at hc; exact hc

/-- Traced atomic read-modify-write instruction step exposing `UserVaMapped s.mem` and
    `s.fpcr = 0#32`. -/
theorem step_mem_rmw_ptsTo_eff_frag_va {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      UserVaMapped s.mem →
      s.fpcr = 0#32 →
      s.mem.canRead ea oldBs.length = true →
      s.mem.canWrite ea oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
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
      s'.dit = s.dit ∧
      s'.fpcr = s.fpcr)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc := by
  have h := step_exec_eff_frag_det_raw (onExit := onExit) (pc := pc) (word := word) (inst := inst)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)))
    (Q := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))))
    halign hdec heff ?_ h_not_svc
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • fragPtsTo ea (.own 1) oldBs)) := by
      rw [ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans (pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_)
    refine (assert_pure_l (stateInterpOom_ownFrag_inv (allowOom := false) s _)).trans
      (pure_sep_elim_l fun hfpcr => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hrel_pts : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • fragRegs rb) := by
      rw [Iris.ORA.comm]; exact hrel0
    obtain ⟨hlen64, hcr, _, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel_pts
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit (machineRelProp_ptsTo_full_to_uninit hlen64 hrel_pts)
    obtain ⟨hst', hpc', hrb', hie', hmem_or, htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit', hfpcr'⟩ := heval s hrun hpc hrb hdit hva hfpcr hcr hcw hr8
    refine (stateInterp_ownFrag_bupd_update (b := fragRegs rb • fragPtsTo ea (.own 1) oldBs)
      (b' := fragRegs rb' • fragPtsTo ea (.own 1) newBs) (fun bf hrel => by
        rcases hmem_or with ⟨hmem_eq, hnew_eq⟩ | hmem_wr
        · subst hnew_eq
          rw [← Iris.ORA.assoc] at hrel ⊢
          exact machineRelProp_update_regs hrb' hmem_eq htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace'
            hsa' hsas' hexcl' hrel hsm' hsp' (execInstPure_icache_rank_mono inst s)
        · have hrel_comm : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • (fragRegs rb • bf)) := by
            rw [cmra_swap12 (fragPtsTo ea (.own 1) oldBs) (fragRegs rb) bf, Iris.ORA.assoc]
            exact hrel
          have hrel_u := machineRelProp_ptsTo_full_to_uninit hlen64 hrel_comm
          rw [hlen] at hrel_u
          have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_u
          have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
              (fragRegs rb • (fragPtsTo ea (.own 1) newBs • bf)) := by
            rw [cmra_swap12 (fragRegs rb)]; exact hstep1
          have hstep2 := machineRelProp_update_regs (s := s.setMem (s.mem.writeBytes ea newBs))
            (s' := execInstPure inst s) (rb := rb) (rb' := rb')
            hrb' hmem_wr htpidr' ⟨hbrks', hbrk'⟩ hphys' hfs' htrace' hsa' hsas' hexcl' hstep1'
            hsm' hsp' (execInstPure_icache_rank_mono inst s)
          rw [← Iris.ORA.assoc]
          exact hstep2)
      (fun h => execInstPure_userVaMapped _ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => hfpcr'.trans h)).trans ?_
    rw [ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans nextPc ?_
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced atomic read-modify-write instruction step (`CAS*`, `SWP*`, `LD<op>*`, `ST<op>*`)
    over `fragPtsTo ea (.own 1) oldBs` and any `EffFragStep`. -/
theorem step_mem_rmw_ptsTo_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea oldBs.length = true →
      s.mem.canWrite ea oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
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
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs)) ∗
      ((ownEffFrag fPost ∗ (ownFrag (fragRegs rb') ∗ ownFrag (fragPtsTo ea (.own 1) newBs))) -∗
        ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffRaw onExit pc :=
  step_mem_rmw_ptsTo_eff_frag_va halign hdec hlen heff (fun s hrun hpc hrb hdit _ _ hcr hcw hr8 =>
    let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
      heval s hrun hpc hrb hdit hcr hcw hr8
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
      execInstPure_fpcr_eq inst h_not_msr_fpcr⟩) h_not_svc

private theorem instEffects_stxr {s s' : State} {ea : BitVec 64}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    (hsp_s : checkRegSPAligned s rn = true)
    (hrn : s.readReg64 rn = ea)
    (huntag : s.untagDataAddr ea = ea)
    (hal : sz.isAligned ea = true)
    (hcw : s.mem.canWrite ea sz.bytes = true) :
    instEffects s s' (.stxr sz rel rs rn rt) =
      if s.dit then [.memWrite ea (if s.exclWillFail then 0 else sz.bytes)]
      else [.memWrite ea (if s.exclWillFail then 0 else sz.bytes),
            .nonDit (s.readReg64 rt ::
              memDataWords s s' [.memWrite ea (if s.exclWillFail then 0 else sz.bytes)])] := by
  have hbase : instEffectsBase s s' (.stxr sz rel rs rn rt) =
      [.memWrite ea (if s.exclWillFail then 0 else sz.bytes)] := by
    change (if !checkRegSPAligned s rn then ([] : List Effect)
      else
        let ea' := s.untagDataAddr (s.readReg64 rn)
        if sz.isAligned ea' && s.mem.canWrite ea' sz.bytes then
          [.memWrite ea' (if s.exclWillFail then 0 else sz.bytes)]
        else []) = _
    rw [hsp_s]; dsimp only; rw [hrn, huntag, hal, hcw]; rfl
  have hcov : isDitCovered (.stxr sz rel rs rn rt) = true := rfl
  have hnd : nonDitDataVals s s' (.stxr sz rel rs rn rt)
      [.memWrite ea (if s.exclWillFail then 0 else sz.bytes)] =
      s.readReg64 rt :: memDataWords s s' [.memWrite ea (if s.exclWillFail then 0 else sz.bytes)] := rfl
  unfold instEffects
  dsimp only
  rw [hbase, hcov, Bool.and_true]
  cases s.dit with
  | false => rw [hnd]; rfl
  | true => rfl

private theorem execInstPure_stxr_ok {s : State} {ea : BitVec 64}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    (hsp_s : checkRegSPAligned s rn = true)
    (hrn : s.readReg64 rn = ea)
    (huntag : s.untagDataAddr ea = ea)
    (hal : sz.isAligned ea = true)
    (hcw : s.mem.canWrite ea sz.bytes = true)
    (hfail : s.exclWillFail = false) :
    execInstPure (.stxr sz rel rs rn rt) s =
      (((s.stepExclOracle).setMem (s.mem.writeSized sz ea (s.readReg64 rt))).writeReg .W32 rs 0#64).advancePC := by
  change (if !checkRegSPAligned s rn then s.setStatus (.Exception "SP alignment fault")
    else
      let ea' := s.untagDataAddr (s.readReg64 rn)
      if !sz.isAligned ea' then s.setStatus (.Exception "alignment fault")
      else if !s.mem.canWrite ea' sz.bytes then s.setStatus (.Exception "permission fault")
      else
        let val := s.readReg64 rt
        if s.exclWillFail then ((s.stepExclOracle).writeReg .W32 rs 1#64).advancePC
        else (((s.stepExclOracle).setMem (s.mem.writeSized sz ea' val)).writeReg .W32 rs 0#64).advancePC) = _
  rw [hsp_s]; dsimp only; rw [hrn, huntag, hal, hcw, hfail]; rfl

private theorem execInstPure_stxr_fail {s : State} {ea : BitVec 64}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    (hsp_s : checkRegSPAligned s rn = true)
    (hrn : s.readReg64 rn = ea)
    (huntag : s.untagDataAddr ea = ea)
    (hal : sz.isAligned ea = true)
    (hcw : s.mem.canWrite ea sz.bytes = true)
    (hfail : s.exclWillFail = true) :
    execInstPure (.stxr sz rel rs rn rt) s =
      ((s.stepExclOracle).writeReg .W32 rs 1#64).advancePC := by
  change (if !checkRegSPAligned s rn then s.setStatus (.Exception "SP alignment fault")
    else
      let ea' := s.untagDataAddr (s.readReg64 rn)
      if !sz.isAligned ea' then s.setStatus (.Exception "alignment fault")
      else if !s.mem.canWrite ea' sz.bytes then s.setStatus (.Exception "permission fault")
      else
        let val := s.readReg64 rt
        if s.exclWillFail then ((s.stepExclOracle).writeReg .W32 rs 1#64).advancePC
        else (((s.stepExclOracle).setMem (s.mem.writeSized sz ea' val)).writeReg .W32 rs 0#64).advancePC) = _
  rw [hsp_s]; dsimp only; rw [hrn, huntag, hal, hcw, hfail]; rfl

private theorem pdelta_stxr {s s' : State} {pc ea : BitVec 64}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {n : Nat}
    (hsp_s : checkRegSPAligned s rn = true)
    (hrn : s.readReg64 rn = ea)
    (huntag : s.untagDataAddr ea = ea)
    (hal : sz.isAligned ea = true)
    (hcw : s.mem.canWrite ea sz.bytes = true)
    (hn : (if s.exclWillFail then 0 else sz.bytes) = n)
    (hdit : Pdit s.dit)
    (hpd : ∀ d, Pdit d →
      if d then Pdelta [.pc pc, .memWrite ea n]
      else ∀ vals : List (BitVec 64), Pdelta [.pc pc, .memWrite ea n, .nonDit vals]) :
    Pdelta (.pc pc :: instEffects s s' (.stxr sz rel rs rn rt)) := by
  rw [instEffects_stxr hsp_s hrn huntag hal hcw, hn]
  cases hd : s.dit with
  | true =>
    have hpd_s := hpd true (hd ▸ hdit)
    simpa using hpd_s
  | false =>
    have hpd_s := hpd false (hd ▸ hdit)
    simp only [Bool.false_eq_true, ↓reduceIte] at hpd_s ⊢
    exact hpd_s _

/-- Traced `STXR*` / `STLXR*` step on uninitialized writable memory `fragPtsToUninit ea sz.bytes`
    with persistent failure fuel `fragExclFuel k`, allowing separate `EffFragStep` transitions for
    commit (`.memWrite ea sz.bytes`, `Ws = 0`) and spurious failure (`.memWrite ea 0`, `Ws = 1`). -/
theorem step_stxr_uninit_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {newBs : List (BitVec 8)} {k : Nat}
    {PdeltaOk PdeltaFail : List Effect → Prop} {Pdit : Bool → Prop}
    {fPreOk fPostOk fPreFail fPostFail : EffFrag} {Rpre : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs)
    (hpreOk : Rpre ⊢ ownEffFrag fPreOk)
    (heffOk : EffFragStep PdeltaOk Pdit id fPreOk fPostOk)
    (hpreFail : Rpre ⊢ ownEffFrag fPreFail)
    (heffFail : EffFragStep PdeltaFail Pdit id fPreFail fPostFail)
    (hpdOk : ∀ d, Pdit d →
      if d then PdeltaOk [.pc pc, .memWrite ea sz.bytes]
      else ∀ vals : List (BitVec 64), PdeltaOk [.pc pc, .memWrite ea sz.bytes, .nonDit vals])
    (hpdFail : ∀ d, Pdit d →
      if d then PdeltaFail [.pc pc, .memWrite ea 0]
      else ∀ vals : List (BitVec 64), PdeltaFail [.pc pc, .memWrite ea 0, .nonDit vals]) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      Rpre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea sz.bytes) ∗ ownFrag (fragExclFuel k)) ∗
      (((ownEffFrag fPostOk ∗
          (ownFrag (fragRegs (rb.writeReg .W32 rs 0#64)) ∗
           ownFrag (fragPtsTo ea (.own 1) newBs) ∗
           ownFrag (fragExclFuel k))) ∨
        (ownEffFrag fPostFail ∗
          (⌜0 < k⌝ ∗
           ownFrag (fragRegs (rb.writeReg .W32 rs 1#64)) ∗
           ownFrag (fragPtsToUninit ea sz.bytes) ∗
           ownFrag (fragExclFuel (k - 1))))) -∗
        ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  refine step_exec_eff_frag_if_det_raw (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (word := word) (inst := .stxr sz rel rs rn rt) CpuState.exclWillFail
    halign hdec hpreOk heffOk hpreFail heffFail ?_
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit ea sz.bytes) ∗ ownFrag (fragExclFuel k))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsToUninit ea sz.bytes • fragExclFuel k))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans (pure_sep_elim_l fun ⟨hva, hrel_b⟩ => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel_b.1).2
    have hrn : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
    have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hsp_s : checkRegSPAligned s rn = true := by
      cases rn <;> simp only [checkRegSPAligned] at hsp ⊢
      all_goals try rfl
      change (MachineRegs.ofState s).spAligned = true
      rw [hrb]; exact hsp
    have hrel_u0 : MachineRelProp s (fragPtsToUninit ea sz.bytes • (fragRegs rb • fragExclFuel k)) := by
      rw [← cmra_swap12]; exact hrel_b
    obtain ⟨_, hcw⟩ := canWrite_of_fragPtsToUninit hrel_u0
    have huntag : s.untagDataAddr ea = ea :=
      untagDataAddr_eq_of_canWrite s hva (by cases sz <;> decide) (by cases sz <;> decide) hcw
    cases hfail : s.exclWillFail
    · -- Success (`s.exclWillFail = false`, `Ws := 0`)
      have heval_eq :
          execInstPure (.stxr sz rel rs rn rt) s =
            (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).advancePC := by
        rw [execInstPure_stxr_ok hsp_s hrn huntag hal hcw hfail, hrt, hwrite]
      let s' := execInstPure (.stxr sz rel rs rn rt) s
      have hrun' : s'.status = .Running := by
        dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).status = .Running
        rw [state_writeReg32_status]; exact hrun
      have hpc' : s'.pc = pc + 4#64 := by
        dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).pc + 4#64 = pc + 4#64
        rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
      have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 0#64 := by
        dsimp only [s']
        rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg,
            MachineRegs.ofState_setMem, MachineRegs.ofState_stepExclOracle, hrb]
      have hdit' : s'.dit = s.dit := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_dit _ rs 0#64
      have hie' : PdeltaOk (.pc pc :: instEffects s s' (.stxr sz rel rs rn rt)) :=
        pdelta_stxr hsp_s hrn huntag hal hcw (by simp [hfail]) hdit hpdOk
      refine (stateInterp_ownFrag_bupd_update
        (b := fragRegs rb • (fragPtsToUninit ea sz.bytes • fragExclFuel k))
        (b' := fragRegs (rb.writeReg .W32 rs 0#64) • (fragPtsTo ea (.own 1) newBs • fragExclFuel k))
        (fun bf hrel => by
          have hrel_comm : MachineRelProp s
              (fragPtsToUninit ea newBs.length • (fragRegs rb • (fragExclFuel k • bf))) := by
            rw [hlen_new, ← cmra_pull2_of3_frame]; exact hrel
          have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_comm
          have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
              (fragRegs rb • ((fragPtsTo ea (.own 1) newBs • fragExclFuel k) • bf)) := by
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
          rw [← Iris.ORA.assoc]
          exact hstep2)
        (fun h => execInstPure_userVaMapped _ h)
        (execInstPure_sigStateInv _ hrun')
        (fun h => (execInstPure_fpcr_eq _ (fun _ hc => by cases hc)).trans h)).trans ?_
      rw [ownFrag_op, ownFrag_op]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Iris.BIUpdate.mono
      exact pure_sep_intro_l ⟨hrun', hpc', hdit', hie'⟩ .rfl
    · -- Spurious failure (`s.exclWillFail = true`, `Ws := 1`)
      have hlen_pos : 0 < s.exclFails.length := by
        cases hf : s.exclFails with
        | nil => simp [CpuState.exclWillFail, hf] at hfail
        | cons _ _ => simp
      have hk_pos : 0 < k := by
        have hrel_ex : MachineRelProp s (fragExclFuel k) :=
          machineRelProp_mono hrel_b ⟨fragRegs rb • fragPtsToUninit ea sz.bytes, by
            rw [Iris.ORA.comm (x := fragExclFuel k), ← Iris.ORA.assoc]⟩
        have hle : s.exclFails.length ≤ k := hrel_ex.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k rfl
        omega
      have heval_eq :
          execInstPure (.stxr sz rel rs rn rt) s =
            ((s.stepExclOracle).writeReg .W32 rs 1#64).advancePC :=
        execInstPure_stxr_fail hsp_s hrn huntag hal hcw hfail
      let s' := execInstPure (.stxr sz rel rs rn rt) s
      have hrun' : s'.status = .Running := by
        dsimp only [s']; rw [heval_eq]
        show ((s.stepExclOracle).writeReg .W32 rs 1#64).status = .Running
        rw [state_writeReg32_status]; exact hrun
      have hpc' : s'.pc = pc + 4#64 := by
        dsimp only [s']; rw [heval_eq]
        show ((s.stepExclOracle).writeReg .W32 rs 1#64).pc + 4#64 = pc + 4#64
        rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
      have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 1#64 := by
        dsimp only [s']
        rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg,
            MachineRegs.ofState_stepExclOracle, hrb]
      have hdit' : s'.dit = s.dit := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_dit _ rs 1#64
      have hie' : PdeltaFail (.pc pc :: instEffects s s' (.stxr sz rel rs rn rt)) :=
        pdelta_stxr hsp_s hrn huntag hal hcw (by simp [hfail]) hdit hpdFail
      refine (stateInterp_ownFrag_bupd_update
        (b := fragRegs rb • (fragPtsToUninit ea sz.bytes • fragExclFuel k))
        (b' := fragRegs (rb.writeReg .W32 rs 1#64) • (fragPtsToUninit ea sz.bytes • fragExclFuel (k - 1)))
        (fun bf hrel => by
          have hrel_re : MachineRelProp s
              ((fragRegs rb • fragExclFuel k) • (fragPtsToUninit ea sz.bytes • bf)) := by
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
          rw [cmra_pair13_frame]
          exact hstep)
        (fun h => execInstPure_userVaMapped _ h)
        (execInstPure_sigStateInv _ hrun')
        (fun h => (execInstPure_fpcr_eq _ (fun _ hc => by cases hc)).trans h)).trans ?_
      rw [ownFrag_op, ownFrag_op]
      simp only [↓reduceIte]
      apply Iris.BIUpdate.mono
      refine pure_sep_intro_l ⟨hrun', hpc', hdit', hie'⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l hk_pos .rfl)

/-- Traced `STXR*` / `STLXR*` step on initialized writable memory `fragPtsTo ea (.own 1) oldBs`
    (`oldBs.length = sz.bytes`) with persistent failure fuel `fragExclFuel k`, allowing separate
    `EffFragStep` transitions for commit (`.memWrite ea sz.bytes`, `Ws = 0`) and spurious failure
    (`.memWrite ea 0`, `Ws = 1`, preserving `oldBs`). -/
theorem step_stxr_ptsTo_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {oldBs newBs : List (BitVec 8)} {k : Nat}
    {PdeltaOk PdeltaFail : List Effect → Prop} {Pdit : Bool → Prop}
    {fPreOk fPostOk fPreFail fPostFail : EffFrag} {Rpre : Iris.UPred WorldUR}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_old : oldBs.length = sz.bytes)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs)
    (hpreOk : Rpre ⊢ ownEffFrag fPreOk)
    (heffOk : EffFragStep PdeltaOk Pdit id fPreOk fPostOk)
    (hpreFail : Rpre ⊢ ownEffFrag fPreFail)
    (heffFail : EffFragStep PdeltaFail Pdit id fPreFail fPostFail)
    (hpdOk : ∀ d, Pdit d →
      if d then PdeltaOk [.pc pc, .memWrite ea sz.bytes]
      else ∀ vals : List (BitVec 64), PdeltaOk [.pc pc, .memWrite ea sz.bytes, .nonDit vals])
    (hpdFail : ∀ d, Pdit d →
      if d then PdeltaFail [.pc pc, .memWrite ea 0]
      else ∀ vals : List (BitVec 64), PdeltaFail [.pc pc, .memWrite ea 0, .nonDit vals]) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      Rpre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs) ∗ ownFrag (fragExclFuel k)) ∗
      (((ownEffFrag fPostOk ∗
          (ownFrag (fragRegs (rb.writeReg .W32 rs 0#64)) ∗
           ownFrag (fragPtsTo ea (.own 1) newBs) ∗
           ownFrag (fragExclFuel k))) ∨
        (ownEffFrag fPostFail ∗
          (⌜0 < k⌝ ∗
           ownFrag (fragRegs (rb.writeReg .W32 rs 1#64)) ∗
           ownFrag (fragPtsTo ea (.own 1) oldBs) ∗
           ownFrag (fragExclFuel (k - 1))))) -∗
        ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  refine step_exec_eff_frag_if_det_raw (onExit := onExit) (pc := pc) (nextPc := pc + 4#64)
    (word := word) (inst := .stxr sz rel rs rn rt) CpuState.exclWillFail
    halign hdec hpreOk heffOk hpreFail heffFail ?_
  · intro s hrun hpc hdit
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo ea (.own 1) oldBs) ∗ ownFrag (fragExclFuel k))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsTo ea (.own 1) oldBs • fragExclFuel k))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans (pure_sep_elim_l fun ⟨hva, hrel_b⟩ => ?_)
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel_b.1).2
    have hrn : s.readReg64 rn = ea := by rw [← MachineRegs.readReg64_ofState, hrb, hea]
    have hrt : s.readReg64 rt = rb.readReg64 rt := by rw [← MachineRegs.readReg64_ofState, hrb]
    have hsp_s : checkRegSPAligned s rn = true := by
      cases rn <;> simp only [checkRegSPAligned] at hsp ⊢
      all_goals try rfl
      change (MachineRegs.ofState s).spAligned = true
      rw [hrb]; exact hsp
    have hlen64 : oldBs.length ≤ 2 ^ 64 := by
      rw [hlen_old]; cases sz <;> simp [MemWidth.bytes]
    have hrel_p0 : MachineRelProp s (fragPtsTo ea (.own 1) oldBs • (fragRegs rb • fragExclFuel k)) := by
      rw [← cmra_swap12]; exact hrel_b
    obtain ⟨_, hcw0⟩ := canWrite_of_fragPtsToUninit (machineRelProp_ptsTo_full_to_uninit hlen64 hrel_p0)
    have hcw : s.mem.canWrite ea sz.bytes = true := by rwa [← hlen_old]
    have huntag : s.untagDataAddr ea = ea :=
      untagDataAddr_eq_of_canWrite s hva (by cases sz <;> decide) (by cases sz <;> decide) hcw
    cases hfail : s.exclWillFail
    · -- Success (`s.exclWillFail = false`, `Ws := 0`)
      have heval_eq :
          execInstPure (.stxr sz rel rs rn rt) s =
            (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).advancePC := by
        rw [execInstPure_stxr_ok hsp_s hrn huntag hal hcw hfail, hrt, hwrite]
      let s' := execInstPure (.stxr sz rel rs rn rt) s
      have hrun' : s'.status = .Running := by
        dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).status = .Running
        rw [state_writeReg32_status]; exact hrun
      have hpc' : s'.pc = pc + 4#64 := by
        dsimp only [s']; rw [heval_eq]
        show (((s.stepExclOracle).setMem (s.mem.writeBytes ea newBs)).writeReg .W32 rs 0#64).pc + 4#64 = pc + 4#64
        rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
      have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 0#64 := by
        dsimp only [s']
        rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg,
            MachineRegs.ofState_setMem, MachineRegs.ofState_stepExclOracle, hrb]
      have hdit' : s'.dit = s.dit := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_dit _ rs 0#64
      have hie' : PdeltaOk (.pc pc :: instEffects s s' (.stxr sz rel rs rn rt)) :=
        pdelta_stxr hsp_s hrn huntag hal hcw (by simp [hfail]) hdit hpdOk
      refine (stateInterp_ownFrag_bupd_update
        (b := fragRegs rb • (fragPtsTo ea (.own 1) oldBs • fragExclFuel k))
        (b' := fragRegs (rb.writeReg .W32 rs 0#64) • (fragPtsTo ea (.own 1) newBs • fragExclFuel k))
        (fun bf hrel => by
          have hrel_comm : MachineRelProp s
              (fragPtsTo ea (.own 1) oldBs • (fragRegs rb • (fragExclFuel k • bf))) := by
            rw [← cmra_pull2_of3_frame]; exact hrel
          have hrel_u := machineRelProp_ptsTo_full_to_uninit hlen64 hrel_comm
          rw [hlen_old, ← hlen_new] at hrel_u
          have hstep1 := machineRelProp_setMem_writeBytes_uninit hrel_u
          have hstep1' : MachineRelProp (s.setMem (s.mem.writeBytes ea newBs))
              (fragRegs rb • ((fragPtsTo ea (.own 1) newBs • fragExclFuel k) • bf)) := by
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
          rw [← Iris.ORA.assoc]
          exact hstep2)
        (fun h => execInstPure_userVaMapped _ h)
        (execInstPure_sigStateInv _ hrun')
        (fun h => (execInstPure_fpcr_eq _ (fun _ hc => by cases hc)).trans h)).trans ?_
      rw [ownFrag_op, ownFrag_op]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Iris.BIUpdate.mono
      exact pure_sep_intro_l ⟨hrun', hpc', hdit', hie'⟩ .rfl
    · -- Spurious failure (`s.exclWillFail = true`, `Ws := 1`)
      have hlen_pos : 0 < s.exclFails.length := by
        cases hf : s.exclFails with
        | nil => simp [CpuState.exclWillFail, hf] at hfail
        | cons _ _ => simp
      have hk_pos : 0 < k := by
        have hrel_ex : MachineRelProp s (fragExclFuel k) :=
          machineRelProp_mono hrel_b ⟨fragRegs rb • fragPtsTo ea (.own 1) oldBs, by
            rw [Iris.ORA.comm (x := fragExclFuel k), ← Iris.ORA.assoc]⟩
        have hle : s.exclFails.length ≤ k := hrel_ex.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 k rfl
        omega
      have heval_eq :
          execInstPure (.stxr sz rel rs rn rt) s =
            ((s.stepExclOracle).writeReg .W32 rs 1#64).advancePC :=
        execInstPure_stxr_fail hsp_s hrn huntag hal hcw hfail
      let s' := execInstPure (.stxr sz rel rs rn rt) s
      have hrun' : s'.status = .Running := by
        dsimp only [s']; rw [heval_eq]
        show ((s.stepExclOracle).writeReg .W32 rs 1#64).status = .Running
        rw [state_writeReg32_status]; exact hrun
      have hpc' : s'.pc = pc + 4#64 := by
        dsimp only [s']; rw [heval_eq]
        show ((s.stepExclOracle).writeReg .W32 rs 1#64).pc + 4#64 = pc + 4#64
        rw [state_writeReg32_pc]; exact congrArg (· + 4#64) hpc
      have hrb' : MachineRegs.ofState s' = rb.writeReg .W32 rs 1#64 := by
        dsimp only [s']
        rw [heval_eq, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg,
            MachineRegs.ofState_stepExclOracle, hrb]
      have hdit' : s'.dit = s.dit := by
        dsimp only [s']; rw [heval_eq]; exact state_writeReg32_dit _ rs 1#64
      have hie' : PdeltaFail (.pc pc :: instEffects s s' (.stxr sz rel rs rn rt)) :=
        pdelta_stxr hsp_s hrn huntag hal hcw (by simp [hfail]) hdit hpdFail
      refine (stateInterp_ownFrag_bupd_update
        (b := fragRegs rb • (fragPtsTo ea (.own 1) oldBs • fragExclFuel k))
        (b' := fragRegs (rb.writeReg .W32 rs 1#64) • (fragPtsTo ea (.own 1) oldBs • fragExclFuel (k - 1)))
        (fun bf hrel => by
          have hrel_re : MachineRelProp s
              ((fragRegs rb • fragExclFuel k) • (fragPtsTo ea (.own 1) oldBs • bf)) := by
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
          rw [cmra_pair13_frame]
          exact hstep)
        (fun h => execInstPure_userVaMapped _ h)
        (execInstPure_sigStateInv _ hrun')
        (fun h => (execInstPure_fpcr_eq _ (fun _ hc => by cases hc)).trans h)).trans ?_
      rw [ownFrag_op, ownFrag_op]
      simp only [↓reduceIte]
      apply Iris.BIUpdate.mono
      refine pure_sep_intro_l ⟨hrun', hpc', hdit', hie'⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l hk_pos .rfl)

private theorem instEffects_svc0 (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by
  have hbase : instEffectsBase s s' (.system false 0#16) = linuxSvcEffects s s' := rfl
  have hcov : isDitCovered (.system false 0#16) = true := rfl
  have hnd : nonDitDataVals s s' (.system false 0#16) (linuxSvcEffects s s') = [] := rfl
  unfold instEffects
  dsimp only
  rw [hbase, hcov, Bool.and_true]
  cases s.dit with
  | false => rw [hnd]; rfl
  | true => rfl

private def withX8 (s : State) (v : BitVec 64) : State :=
  { s with regs := { regs := fun i => match i == 8#5 with | true => v | false => s.regs.regs i } }

private theorem withX8_eq_self {s : State} {v : BitVec 64}
    (hx8 : s.readReg64 Reg.x8 = v) : withX8 s v = s := by
  cases s with
  | mk regs sp pc pstate vregs fpcr fpsr tpidr dit icache excl sve mem status os =>
    cases regs with
    | mk rf =>
      unfold withX8
      congr 2
      funext i
      cases h : (i == 8#5)
      · rfl
      · have hi : i = 8#5 := eq_of_beq h
        subst hi
        exact hx8.symm

private def withStatus (s : State) (st : ExecStatus) : State :=
  { s with status := st }

private theorem withStatus_eq_self {s : State} {st : ExecStatus}
    (hst : s.status = st) : withStatus s st = s := by
  cases s; cases hst; rfl

private theorem linuxSvcEffects_running_63 {s s' : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_READ) (hstat : s'.status = .Running) :
    linuxSvcEffects s s' =
      let ret := s'.readReg64 Reg.x0
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memWrite (s.readReg64 Reg.x1) ret.toNat] else []
      .svcObs SYS_READ [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2] ::
        memEv ++ [.syscall (.read (s.readReg32 Reg.x0) (s.readReg64 Reg.x2).toNat ret)] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem linuxSvcEffects_running_64 {s s' : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_WRITE) (hstat : s'.status = .Running) :
    linuxSvcEffects s s' =
      let data := readLogicalWriteBuf s.mem (s.readReg64 Reg.x1) (s.readReg64 Reg.x2)
      let ret := s'.readReg64 Reg.x0
      let memEv := if !ret.slt 0#64 && ret.toNat > 0 then [.memRead (s.readReg64 Reg.x1) ret.toNat] else []
      .svcObs SYS_WRITE [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2] ::
        memEv ++ [.syscall (.write (s.readReg32 Reg.x0) data ret)] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem linuxSvcEffects_running_96 {s s' : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_SET_TID_ADDRESS) (hstat : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs SYS_SET_TID_ADDRESS [s.readReg64 Reg.x0, s'.readReg64 Reg.x0]] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem linuxSvcEffects_running_172 {s s' : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_GETPID) (hstat : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs SYS_GETPID [s'.readReg64 Reg.x0]] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem linuxSvcEffects_running_178 {s s' : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_GETTID) (hstat : s'.status = .Running) :
    linuxSvcEffects s s' = [.svcObs SYS_GETTID [s'.readReg64 Reg.x0]] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem linuxSvcEffects_running_222 {s s' : State}
    (hx8 : s.readReg64 Reg.x8 = SYS_MMAP) (hstat : s'.status = .Running) :
    linuxSvcEffects s s' =
      let a3 := s.readReg64 Reg.x3
      let a4' := if (a3 &&& 0x20#64) == 0#64 then s.readReg64 Reg.x4 else 0#64
      [.svcObs SYS_MMAP [s.readReg64 Reg.x0, s.readReg64 Reg.x1, s.readReg64 Reg.x2, a3, a4',
        s.readReg64 Reg.x5, s'.readReg64 Reg.x0]] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem linuxSvcEffects_exited_93 {s s' : State} {code : BitVec 64}
    (hx8 : s.readReg64 Reg.x8 = SYS_EXIT) (hstat : s'.status = .Exited code) :
    linuxSvcEffects s s' = [.svcObs SYS_EXIT [s.readReg64 Reg.x0], .syscall (.exit code)] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem linuxSvcEffects_exited_94 {s s' : State} {code : BitVec 64}
    (hx8 : s.readReg64 Reg.x8 = SYS_EXIT_GROUP) (hstat : s'.status = .Exited code) :
    linuxSvcEffects s s' = [.svcObs SYS_EXIT_GROUP [s.readReg64 Reg.x0], .syscall (.exit code)] := by
  rw [← withX8_eq_self hx8, ← withStatus_eq_self hstat]; rfl

private theorem canWrite_prefix' {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (h : m.canWrite addr n = true) : m.canWrite addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem allPerm_prefix' {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (h : m.allPerm p addr n = true) : m.allPerm p addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Mem.allPerm, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem allMetaReadable_prefix' {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (h : m.allMetaReadable addr n = true) : m.allMetaReadable addr k = true := by
  induction k generalizing addr n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Mem.allMetaReadable, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih (by omega) h.2⟩

private theorem canRead_prefix' {m : Memory} {addr : BitVec 64} {k n : Nat}
    (hle : k ≤ n) (h : m.canRead addr n = true) : m.canRead addr k = true := by
  simp only [Mem.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨allPerm_prefix' hle h.1, allMetaReadable_prefix' hle h.2⟩

private theorem readBytes_take_of_le' (m : Memory) :
    ∀ (addr : BitVec 64) (k m0 : Nat), k ≤ m0 → m.readBytes addr k = (m.readBytes addr m0).take k
  | _, 0, _, _ => rfl
  | _, _ + 1, 0, h => by omega
  | addr, k + 1, m0 + 1, h =>
    congrArg (m.read8 addr :: ·) (readBytes_take_of_le' m (addr + 1#64) k m0 (by omega))

private theorem freeDynamicFds_setFd_zero' (fs : FsState) (e : Option FdEntry) :
    freeDynamicFds (fs.setFd 0#64 e) = freeDynamicFds fs := by
  unfold freeDynamicFds
  apply List.countP_congr
  intro i hi
  have hlt : i < FsState.maxOpenFds - 3 := List.mem_range.mp hi
  have hne : BitVec.ofNat 64 (i + 3) ≠ 0#64 := by
    intro heq
    have hval : (BitVec.ofNat 64 (i + 3)).toNat = (0#64).toNat :=
      congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat, FsState.maxOpenFds] at hlt hval
    omega
  simp [FsState.setFd, hne]

private theorem ofNat64_slt_zero_false (k : Nat) (hk : k ≤ MAX_RW_COUNT) :
    (BitVec.ofNat 64 k).slt 0#64 = false := by
  have hmax : MAX_RW_COUNT < 2 ^ 63 := by decide
  have hlt64 : k < 2 ^ 64 := by omega
  have htoNat : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have htoInt : (BitVec.ofNat 64 k).toInt = (k : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, htoNat]
    simp [show 2 * k < 2 ^ 64 by omega]
  simp only [BitVec.slt, decide_eq_false_iff_not, htoInt, BitVec.toInt_zero]
  omega

/-- Traced `SYS_write` (`64`) on `stdout` (`W0 = 1`), clamped to `MAX_RW_COUNT`, over any
    `EffFragStep` accepting `delta`. -/
theorem step_sys_write_stdout_clamped_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Iris.DFrac} {bs outBytes : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd :
      let n := min bs.length MAX_RW_COUNT
      Pdelta
        (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if n > 0 then [.memRead rb.x1 n] else []) ++
           [.syscall (.write 1#32 (some (bs.take n)) (BitVec.ofNat 64 n))])))
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
         ownFrag (fragPtsTo rb.x1 dq bs) ∗
         ownFrag (fragStdout (outBytes ++ bs.take n)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro n
  let delta : List Effect :=
    .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
      ((if n > 0 then [.memRead rb.x1 n] else []) ++
       [.syscall (.write 1#32 (some (bs.take n)) (BitVec.ofNat 64 n))])
  have h := step_exec_det_svc_eff_frag_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 n }) ∗
       ownFrag (fragPtsTo rb.x1 dq bs) ∗
       ownFrag (fragStdout (outBytes ++ bs.take n)))))
    halign heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc _
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsTo rb.x1 dq bs • fragStdout outBytes))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans ?_
    refine pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_pts_op : MachineRelProp s (fragPtsTo rb.x1 dq bs • fragStdout outBytes) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    obtain ⟨hlen_u64, hcanRead, hreadBytes, _⟩ := canRead_and_readBytes_of_fragPtsTo hr_pts_op
    have hva_le : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT := by
      rw [hlen]
      cases bs with
      | nil => have h0 := hzero rfl; simp only [List.length_nil]; omega
      | cons _ _ => exact va_bound_of_canRead hva (by simp) hlen_u64 hcanRead
    have hn_le : n ≤ bs.length := Nat.min_le_left _ _
    have hn_max : n ≤ MAX_RW_COUNT := Nat.min_le_right _ _
    have hcr_n : s.mem.canRead rb.x1 n = true := canRead_prefix' hn_le hcanRead
    have hrb_n : s.mem.readBytes rb.x1 n = bs.take n := by
      rw [readBytes_take_of_le' s.mem rb.x1 n bs.length hn_le, hreadBytes]
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = 1#32 := by
      change (s.readReg64 Reg.x0).truncate 32 = 1#32
      rw [hx0]; exact hfd
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    have hopen : s.fs.isStdioClosed 1#64 = false :=
      (machineRelProp_mono hr_pts_op ⟨_, Iris.ORA.comm⟩).2.2.2.2.2.2.2.2.2.2.1.1
    have hfd1 : ∃ d : FdEntry, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true :=
      (machineRelProp_mono hr_pts_op ⟨_, Iris.ORA.comm⟩).2.2.2.2.2.2.2.2.2.2.1.2.1
    let s_post := ((s.appendTrace (TraceEvent.ofBytes .stdout (bs.take n))).writeReg64
      Reg.x0 (BitVec.ofNat 64 n)).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hd : Syscall.standard s sRaw ↔ sRaw = execWrite s := by
        unfold Syscall.standard Syscall.dispatch
        rw [hx8, hnr]; rfl
      have hsRaw_eq : sRaw = s_post := by
        rw [hd.mp hsRaw]
        unfold execWrite AsmCore.execWrite AsmCore.execWriteCommon
        dsimp only [arm64Abi, arm64Args]
        obtain ⟨d1, hfd1_eq, hdk1, hdw1⟩ := hfd1
        dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hopen hfd1_eq
        rw [hx0_32, hx1, hx2]
        have hgt : decide (rb.x1.toNat + rb.x2.toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
          decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
        have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
        have hop : (FdKind.stdio == FdKind.oPath) = false := rfl
        simp only [FsState.lookupFd, show ((1#32 : BitVec 32).slt 0#32) = false from rfl,
          show ((1#32 : BitVec 32).zeroExtend 64) = 1#64 from rfl,
          hfd1_eq, hdk1, hop, hst, hdw1, hopen, beq_self_eq_true, Bool.true_or, Bool.false_and,
          Bool.not_true, hgt, Bool.false_eq_true, ↓reduceIte]
        by_cases hc0 : (rb.x2 == 0#64) = true
        · have hx2_eq : rb.x2 = 0#64 := eq_of_beq hc0
          have hbs0 : bs.length = 0 := by rw [← hlen, hx2_eq]; rfl
          have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hbs0
          subst hbs_nil
          simp [hc0, s_post, n, CpuState.appendTrace, TraceEvent.ofBytes, AsmCore.SyscallResult.retVal]
          rfl
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte, hlen, hcr_n, hrb_n,
            OutputStream.ofFd, s_post, n, AsmCore.SyscallResult.retVal]
          rfl
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    have hinstEff :
        .pc pc :: instEffects s s_post (.system false 0#16) = delta := by
      have hgt : decide (rb.x1.toNat + min rb.x2.toNat MAX_RW_COUNT > USER_VA_LIMIT) = false :=
        decide_eq_false (by omega)
      have hret_eq : s_post.readReg64 Reg.x0 = BitVec.ofNat 64 n := by
        simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.write, RegFile.read]
      have hret_toNat : (BitVec.ofNat 64 n).toNat = n := by
        have hlt : n < 2 ^ 64 := by
          have : MAX_RW_COUNT < 2 ^ 64 := by decide
          omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hret_slt : (BitVec.ofNat 64 n).slt 0#64 = false :=
        ofNat64_slt_zero_false n hn_max
      have hpost_run : s_post.status = .Running := hrun
      have hreadBuf : readLogicalWriteBuf s.mem rb.x1 rb.x2 = some (bs.take n) := by
        unfold readLogicalWriteBuf AsmCore.readLogicalWriteBuf
        dsimp only []
        rw [hgt]
        simp only [Bool.false_eq_true, ↓reduceIte, hlen]
        change (if s.mem.canRead rb.x1 n then some (s.mem.readBytes rb.x1 n) else none) = some (bs.take n)
        simp only [hcr_n, hrb_n, ↓reduceIte]
      rw [instEffects_svc0, linuxSvcEffects_running_64 (hx8.trans hnr) hpost_run]
      simp only [hx0, hx0_32, hx1, hx2, hret_eq, hreadBuf, hret_slt, hret_toNat, delta, hnr]
      by_cases hpos : n > 0
      · simp [hpos]
      · simp [hpos]
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb • (fragPtsTo rb.x1 dq bs • fragStdout outBytes))
      (b' := fragRegs { rb with x0 := BitVec.ofNat 64 n } •
        (fragPtsTo rb.x1 dq bs • fragStdout (outBytes ++ bs.take n))) (fun bf hrel => by
        rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so, hr_se,
          hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none
          (show ExclOptRel (fun r => MachineRegs.ofState s = r) ((fragRegs rb).regs • bf.regs) from hr_r)
        obtain ⟨hbf_so, hso_open, hso_fd, hso_eq⟩ := exclOptRel_op_some_frame_none
          (show ExclOptRel (StdoutViewRel s.os bf.stderr)
            ((fragStdout outBytes).stdout • bf.stdout) from hr_so)
        refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, ?_, ?_, ?_, hr_fs, hr_vas,
          hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
        · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
            ((fragRegs { rb with x0 := BitVec.ofNat 64 n }).regs • bf.regs)
          rw [hbf_r]
          show MachineRegs.ofState s_post = { rb with x0 := BitVec.ofNat 64 n }
          simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
          have htr : MachineRegs.ofState (s.appendTrace (TraceEvent.ofBytes .stdout (bs.take n))) =
              MachineRegs.ofState s := rfl
          rw [htr, hrb]; rfl
        · show ExclOptRel (StdinViewRel s_post.os ((fragStdout (outBytes ++ bs.take n)).stdout • bf.stdout)) bf.stdin
          change ExclOptRel (StdinViewRel s.os ((fragStdout outBytes).stdout • bf.stdout)) bf.stdin at hr_si
          cases hbfi : bf.stdin with
          | none => trivial
          | some e =>
            rw [hbfi] at hr_si
            cases e with
            | invalid => exact False.elim hr_si
            | excl w =>
              rcases w with ⟨w⟩
              cases w with
              | interactive _ _ _ _ _ _ => exact hr_si
              | batch _ => refine ⟨(fun evs hch => by rw [hbf_so] at hch; cases hch), hr_si.2⟩
        · show ExclOptRel (StdoutViewRel s_post.os bf.stderr)
            ((fragStdout (outBytes ++ bs.take n)).stdout • bf.stdout)
          rw [hbf_so]
          refine ⟨hso_open, hso_fd, ?_⟩
          show ProcessOutcome.traceStreamBytes .stdout (s.os.trace ++ TraceEvent.ofBytes .stdout (bs.take n)) =
            outBytes ++ bs.take n
          rw [traceStreamBytes_append, hso_eq, traceStreamBytes_ofBytes_self]
        · show ExclOptRel (StderrViewRel s_post.os) bf.stderr
          change ExclOptRel (StderrViewRel s.os) bf.stderr at hr_se
          cases hbfe : bf.stderr with
          | none => trivial
          | some e =>
            rw [hbfe] at hr_se
            cases e with
            | invalid => exact False.elim hr_se
            | excl w =>
              rcases w with ⟨w⟩
              cases w with
              | inChannel => trivial
              | batch _ =>
                refine ⟨hr_se.1, hr_se.2.1, ?_⟩
                show ProcessOutcome.traceStreamBytes .stderr (s.os.trace ++ TraceEvent.ofBytes .stdout (bs.take n)) = _
                rw [traceStreamBytes_append, traceStreamBytes_ofBytes_ne rfl, List.append_nil]
                exact hr_se.2.2)
      (fun h => h)
      (fun h => h)).trans ?_
    rw [ownFrag_op, ownFrag_op]
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun,
      by simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.appendTrace, hpc],
      rfl, by rw [hinstEff]; exact hpd⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced `SYS_write` (`64`) on `stdout` (`W0 = 1`) over any `EffFragStep` accepting `delta`. -/
theorem step_sys_write_stdout_eff_frag {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Iris.DFrac} {bs outBytes : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta
      (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
        ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
         [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))])))
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 dq bs) ∗ ownFrag (fragStdout outBytes)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 bs.length }) ∗
         ownFrag (fragPtsTo rb.x1 dq bs) ∗
         ownFrag (fragStdout (outBytes ++ bs)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  have hn_eq : min bs.length MAX_RW_COUNT = bs.length := Nat.min_eq_left hmax
  have hcl := step_sys_write_stdout_clamped_eff_frag (onExit := onExit) (pc := pc) (rb := rb)
    (dq := dq) (bs := bs) (outBytes := outBytes) halign hnr hfd hlen heff
    (by dsimp only; rw [hn_eq, List.take_length]; exact hpd) hzero
  dsimp only at hcl
  rwa [hn_eq, List.take_length] at hcl

/-- Traced `SYS_read` (`63`) on `stdin` (`W0 = 0`), clamped to `MAX_RW_COUNT`, over
    `fragPtsToUninit rb.x1 rb.x2.toNat` and any `EffFragStep`. -/
theorem step_sys_read_stdin_clamped_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd :
      let n := min rb.x2.toNat MAX_RW_COUNT
      let chunk := rem.take n
      Pdelta
        (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if chunk.length > 0 then [.memWrite rb.x1 chunk.length] else []) ++
           [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length))])))
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
         ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
         ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
         ownFrag (fragStdin (rem.drop n)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro n chunk
  let delta : List Effect :=
    .pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
      ((if chunk.length > 0 then [.memWrite rb.x1 chunk.length] else []) ++
       [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length))])
  have h := step_exec_det_svc_eff_frag_raw (onExit := onExit) (pc := pc)
    (P := iprop(ownFrag (fragRegs rb) ∗
      ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
      ownFrag (fragStdin rem)))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗
      (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
       ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
       ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
       ownFrag (fragStdin (rem.drop n)))))
    halign heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc _
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗
          (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem))) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb • (fragPtsToUninit rb.x1 rb.x2.toNat • fragStdin rem))) := by
      rw [ownFrag_op, ownFrag_op]
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel_va s _)).trans ?_
    refine pure_sep_elim_l fun ⟨hva, hrel0⟩ => ?_
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    have hr_uninit_op : MachineRelProp s (fragPtsToUninit rb.x1 rb.x2.toNat • fragStdin rem) :=
      machineRelProp_mono hrel0 ⟨_, Iris.ORA.comm⟩
    obtain ⟨hlen_u64, hcw_full⟩ := canWrite_of_fragPtsToUninit hr_uninit_op
    have hva_le : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT := by
      by_cases hc0 : rb.x2 = 0#64
      · have h0 := hzero hc0; rw [hc0]; simp only [BitVec.toNat_ofNat]; omega
      · have hpos : 0 < rb.x2.toNat := by
          apply Nat.pos_of_ne_zero; intro hz; exact hc0 (BitVec.eq_of_toNat_eq hz)
        exact va_bound_of_canWrite hva hpos hlen_u64 hcw_full
    have hr_stdin : MachineRelProp s (fragStdin rem) :=
      machineRelProp_mono hr_uninit_op ⟨_, Iris.ORA.comm⟩
    obtain ⟨hstd0, pos, hfd0, hposEq, hq, hdrop_pos⟩ :
        s.fs.stdioClosed = 0#3 ∧ ∃ pos : Nat, s.fs.fds 0#64 = some (stdioStdinFd pos) ∧
          s.fs.stdinPos = pos ∧ s.fs.stdinQueue = [] ∧ s.fs.stdin.drop pos = rem :=
      hr_stdin.2.2.2.2.2.2.2.2.2.1.2
    have hchunk_le : chunk.length ≤ rb.x2.toNat := by
      simp only [chunk, n, List.length_take]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    have hchunk_max : chunk.length ≤ MAX_RW_COUNT := by
      simp only [chunk, n, List.length_take]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    have hcw_chunk : s.mem.canWrite rb.x1 chunk.length = true :=
      canWrite_prefix' hchunk_le hcw_full
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    have hx0_32 : s.readReg32 Reg.x0 = 0#32 := by
      change (s.readReg64 Reg.x0).truncate 32 = 0#32
      rw [hx0]; exact hfd
    have hx1 : s.readReg64 Reg.x1 = rb.x1 := by rw [← hrb]; rfl
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := by rw [← hrb]; rfl
    have hsplit_uninit :
        fragPtsToUninit rb.x1 rb.x2.toNat =
          fragPtsToUninit rb.x1 chunk.length •
            fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) := by
      have hsum : chunk.length + (rb.x2.toNat - chunk.length) = rb.x2.toNat :=
        Nat.add_sub_of_le hchunk_le
      rw [← fragPtsToUninit_add (by omega), hsum]
    rw [hsplit_uninit]
    let remUninit := fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)
    by_cases hempty : (rem.isEmpty && decide (n > 0)) = true
    · have hremNil : rem = [] := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp hempty).1
      have hchunkNil : chunk = [] := by simp [chunk, hremNil]
      let s_post := (s.writeReg64 Reg.x0 0#64).advancePC
      have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
        intro sRaw hsRaw
        have hd : Syscall.standard s sRaw ↔ sRaw = execRead s := by
          unfold Syscall.standard Syscall.dispatch
          rw [hx8, hnr]
          change execReadRel s sRaw ↔ sRaw = execRead s
          unfold execReadRel AsmCore.execReadRel FsState.lookupFd
          have hx0t : (s.readReg64 Reg.x0).truncate 32 = 0#32 := hx0_32
          have hfd0' : s.os.fs.fds 0#64 = some (stdioStdinFd pos) := hfd0
          simp [arm64Args, hx0t, hfd0', stdioStdinFd, execRead,
            show (FdKind.stdio == .devUrandom) = false from rfl]
        have hsRaw_eq : sRaw = s_post := by
          rw [hd.mp hsRaw]
          unfold execRead AsmCore.execRead
          dsimp only [arm64Abi, arm64Args]
          dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hfd0 hposEq hq hdrop_pos
          rw [hx0_32, hx1, hx2]
          have hfd_zero : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := rfl
          have hcond2 : ((0#32 : BitVec 32).slt 0#32) = false := rfl
          have hcw0 : s.mem.canWrite rb.x1 0 = true := rfl
          simp only [FsState.lookupFd, hcond2, Bool.false_eq_true, ↓reduceIte, hfd_zero, hfd0]
          have hop : (FdKind.stdio == FdKind.oPath) = false := rfl
          have hdir : (FdKind.stdio == FdKind.localDir) = false := rfl
          have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
          have hlf : (FdKind.stdio == FdKind.localFile) = false := rfl
          have hmf : (FdKind.stdio == FdKind.memfd) = false := rfl
          have hgt : decide (rb.x1.toNat + rb.x2.toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
            decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
          simp only [stdioStdinFd, FdAccessMode.canRead, hop, hdir, hst, hlf, hmf, hgt, hposEq,
            hdrop_pos, hempty, hq, hcw0, Bool.or_true, Bool.false_or,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte, s_post, n, AsmCore.SyscallResult.retVal]
          rfl
        rw [hsRaw_eq]
        exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
      have hinstEff :
          .pc pc :: instEffects s s_post (.system false 0#16) = delta := by
        have hret_eq : s_post.readReg64 Reg.x0 = 0#64 := by
          simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
            RegFile.write, RegFile.read]
        have hpost_run : s_post.status = .Running := hrun
        rw [instEffects_svc0, linuxSvcEffects_running_63 (hx8.trans hnr) hpost_run]
        simp only [hx0, hx0_32, hx1, hx2, hret_eq, delta, hnr, hchunkNil]
        rfl
      refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
      refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
        (b := fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem))
        (b' := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
          (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) (fun bf hrel => by
          have hreassoc1 :
              (fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem)) • bf =
                fragPtsToUninit rb.x1 chunk.length •
                  (fragRegs rb • (remUninit • (fragStdin rem • bf))) := by
            simp only [Iris.ORA.assoc]
            rw [Iris.ORA.comm (x := fragRegs rb) (y := fragPtsToUninit rb.x1 chunk.length)]
          rw [hreassoc1] at hrel
          have hmem_upd := machineRelProp_setMem_writeBytes_uninit (s := s) (ea := rb.x1)
            (newBs := chunk) (bf := fragRegs rb • (remUninit • (fragStdin rem • bf))) hrel
          have hreassoc2 :
              (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
                (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) • bf =
                fragPtsTo rb.x1 (.own 1) chunk •
                  (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
                    (remUninit • (fragStdin (rem.drop n) • bf))) := by
            simp only [Iris.ORA.assoc]
            rw [Iris.ORA.comm (x := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length })
              (y := fragPtsTo rb.x1 (.own 1) chunk)]
          rw [hreassoc2]
          rw [hchunkNil, hremNil] at hmem_upd ⊢
          have hs_mem : s.setMem (s.mem.writeBytes rb.x1 []) = s := by cases s; rfl
          rw [hs_mem] at hmem_upd
          rcases hmem_upd with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so,
            hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          have hregs_eq :
              (fragPtsTo rb.x1 (.own 1) [] •
                (fragRegs rb • (remUninit • (fragStdin [] • bf)))).regs =
              (fragRegs rb).regs • bf.regs := rfl
          rw [hregs_eq] at hr_r
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none hr_r
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, ?_, hr_so, hr_se, hr_fs, hr_vas,
            hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 [].length }).regs • bf.regs)
            rw [hbf_r]
            simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl
          · rw [List.drop_nil]; exact hr_si)
        (fun h => evalSvcRel_standard_userVaMapped (evalSvcRel_standard_of_det hdet) h)
        (fun h => h)).trans ?_
      rw [ownFrag_op, ownFrag_op, ownFrag_op]
      apply Iris.BIUpdate.mono
      refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
      refine pure_sep_intro_l ⟨hrun,
        by simp [s_post, CpuState.advancePC, CpuState.writeReg64, hpc],
        rfl, by rw [hinstEff]; exact hpd⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)
    · let s1 := s.setMem (s.mem.writeBytes rb.x1 chunk)
      let s_post := ((((s1.setFs ({ s1.fs with stdinPos := pos + chunk.length }.setFd 0#64
        (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk)).writeReg64
        Reg.x0 (BitVec.ofNat 64 chunk.length))).advancePC
      have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
        intro sRaw hsRaw
        have hd : Syscall.standard s sRaw ↔ sRaw = execRead s := by
          unfold Syscall.standard Syscall.dispatch
          rw [hx8, hnr]
          change execReadRel s sRaw ↔ sRaw = execRead s
          unfold execReadRel AsmCore.execReadRel FsState.lookupFd
          have hx0t : (s.readReg64 Reg.x0).truncate 32 = 0#32 := hx0_32
          have hfd0' : s.os.fs.fds 0#64 = some (stdioStdinFd pos) := hfd0
          simp [arm64Args, hx0t, hfd0', stdioStdinFd, execRead,
            show (FdKind.stdio == .devUrandom) = false from rfl]
        have hsRaw_eq : sRaw = s_post := by
          rw [hd.mp hsRaw]
          unfold execRead AsmCore.execRead
          dsimp only [arm64Abi, arm64Args]
          dsimp only [CpuState.readReg32, CpuState.fs] at hx0_32 hfd0 hposEq hdrop_pos
          rw [hx0_32, hx1, hx2]
          have hfd_zero : (0#32 : BitVec 32).zeroExtend 64 = 0#64 := rfl
          have hcond2 : ((0#32 : BitVec 32).slt 0#32) = false := rfl
          simp only [FsState.lookupFd, hcond2, Bool.false_eq_true, ↓reduceIte, hfd_zero, hfd0]
          have hop : (FdKind.stdio == FdKind.oPath) = false := rfl
          have hdir : (FdKind.stdio == FdKind.localDir) = false := rfl
          have hst : (FdKind.stdio == FdKind.stdio) = true := rfl
          have hlf : (FdKind.stdio == FdKind.localFile) = false := rfl
          have hmf : (FdKind.stdio == FdKind.memfd) = false := rfl
          have hgt : decide (rb.x1.toNat + rb.x2.toNat > (BitVec.ofNat 64 USER_VA_LIMIT).toNat) = false :=
            decide_eq_false (by rw [show (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT from rfl]; omega)
          have hempty' : (rem.isEmpty && decide (min rb.x2.toNat MAX_RW_COUNT > 0)) = false :=
            Bool.eq_false_iff.mpr hempty
          simp only [stdioStdinFd, FdAccessMode.canRead, hop, hdir, hst, hlf, hmf, hgt, hposEq,
            Bool.or_true, Bool.false_or, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, hdrop_pos, hempty']
          simp only [hcw_chunk, ↓reduceIte, s_post, s1, chunk, n, stdioStdinFd,
            AsmCore.SyscallResult.retVal]
          rfl
        rw [hsRaw_eq]
        exact wrapSvcState_eq_of_preserves_frozen (fun a hf => writeBytes_preserves_frozen hcw_chunk a hf) rfl
      have hinstEff :
          .pc pc :: instEffects s s_post (.system false 0#16) = delta := by
        have hret_eq : s_post.readReg64 Reg.x0 = BitVec.ofNat 64 chunk.length := by
          simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
            RegFile.write, RegFile.read]
        have hret_toNat : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := by
          have hlt : chunk.length < 2 ^ 64 := by
            have : MAX_RW_COUNT < 2 ^ 64 := by decide
            omega
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        have hret_slt : (BitVec.ofNat 64 chunk.length).slt 0#64 = false :=
          ofNat64_slt_zero_false chunk.length hchunk_max
        have hpost_run : s_post.status = .Running := hrun
        rw [instEffects_svc0, linuxSvcEffects_running_63 (hx8.trans hnr) hpost_run]
        simp only [hx0, hx0_32, hx1, hx2, hret_eq, hret_slt, hret_toNat, delta, hnr]
        by_cases hpos : chunk.length > 0
        · simp [hpos]
        · simp [hpos]
      refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
      refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
        (b := fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem))
        (b' := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
          (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) (fun bf hrel => by
          have hreassoc1 :
              (fragRegs rb • ((fragPtsToUninit rb.x1 chunk.length • remUninit) • fragStdin rem)) • bf =
                fragPtsToUninit rb.x1 chunk.length •
                  (fragRegs rb • (remUninit • (fragStdin rem • bf))) := by
            simp only [Iris.ORA.assoc]
            rw [Iris.ORA.comm (x := fragRegs rb) (y := fragPtsToUninit rb.x1 chunk.length)]
          rw [hreassoc1] at hrel
          have hmem_upd := machineRelProp_setMem_writeBytes_uninit (s := s) (ea := rb.x1)
            (newBs := chunk) (bf := fragRegs rb • (remUninit • (fragStdin rem • bf))) hrel
          have hreassoc2 :
              (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
                (fragPtsTo rb.x1 (.own 1) chunk • (remUninit • fragStdin (rem.drop n)))) • bf =
                fragPtsTo rb.x1 (.own 1) chunk •
                  (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length } •
                    (remUninit • (fragStdin (rem.drop n) • bf))) := by
            simp only [Iris.ORA.assoc]
            rw [Iris.ORA.comm (x := fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length })
              (y := fragPtsTo rb.x1 (.own 1) chunk)]
          rw [hreassoc2]
          rcases hmem_upd with ⟨hr_r, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, hr_f, hr_fc, hr_si, hr_so,
            hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          have hregs_eq :
              (fragPtsTo rb.x1 (.own 1) chunk •
                (fragRegs rb • (remUninit • (fragStdin rem • bf)))).regs =
              (fragRegs rb).regs • bf.regs := rfl
          rw [hregs_eq] at hr_r
          obtain ⟨hbf_r, _⟩ := exclOptRel_op_some_frame_none hr_r
          have hsi_eq :
              (fragPtsTo rb.x1 (.own 1) chunk •
                (fragRegs rb • (remUninit • (fragStdin rem • bf)))).stdin =
              (fragStdin rem).stdin • bf.stdin := rfl
          rw [hsi_eq] at hr_si
          obtain ⟨hbf_si, hnoCh, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (StdinViewRel s1.os bf.stdout) ((fragStdin rem).stdin • bf.stdin) from hr_si)
          have hts : ∀ st : OutputStream,
              ProcessOutcome.traceStreamBytes st (s1.trace ++ TraceEvent.ofStdinBytes chunk) =
                ProcessOutcome.traceStreamBytes st s1.trace := fun st => by
            have hnil : ProcessOutcome.traceStreamBytes st (TraceEvent.ofStdinBytes chunk) = [] := by
              induction chunk with
              | nil => rfl
              | cons _ _ ih => exact ih
            unfold ProcessOutcome.traceStreamBytes at hnil ⊢
            rw [List.filterMap_append, hnil, List.append_nil]
          refine ⟨?_, hr_tp, hr_d, hr_c, hr_v, hr_b, hr_p, ?_, ?_, ?_, ?_, ?_, hr_fs, hr_vas,
            hr_sa, hr_sas, hr_excl, hr_sm, hr_sp⟩
          · show ExclOptRel (fun r => MachineRegs.ofState s_post = r)
              ((fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }).regs • bf.regs)
            rw [hbf_r]
            show MachineRegs.ofState s_post = { rb with x0 := BitVec.ofNat 64 chunk.length }
            simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64]
            have hs1_r : MachineRegs.ofState (((s1.setFs ({ s1.fs with stdinPos := pos + chunk.length }.setFd 0#64
                (some (stdioStdinFd (pos + chunk.length))))).appendTrace (TraceEvent.ofStdinBytes chunk))) = MachineRegs.ofState s := rfl
            rw [hs1_r, hrb]; rfl
          · intro fd x hfd_x
            obtain ⟨hne0, hdq_x, entry, hag_x, hsfd⟩ := hr_f fd x hfd_x
            refine ⟨hne0, hdq_x, entry, hag_x, ?_⟩
            show ({ s1.fs with stdinPos := pos + chunk.length }.setFd 0#64
              (some (stdioStdinFd (pos + chunk.length)))).fds fd = some entry
            have hbeq_f : (fd == 0#64) = false := Bool.eq_false_iff.mpr fun h => hne0.1 (eq_of_beq h)
            simp only [FsState.setFd, hbeq_f]
            exact hsfd
          · exact (freeDynamicFds_setFd_zero' { s1.fs with stdinPos := pos + chunk.length }
              (some (stdioStdinFd (pos + chunk.length)))).symm ▸ hr_fc
          · show ExclOptRel (StdinViewRel s_post.os bf.stdout)
              ((fragStdin (rem.drop n)).stdin • bf.stdin)
            rw [hbf_si]
            refine ⟨hnoCh, hstd0, pos + chunk.length, rfl, rfl, hq, ?_⟩
            show s.fs.stdin.drop (pos + chunk.length) = rem.drop n
            rw [← List.drop_drop, hdrop_pos]
            simp only [chunk, List.length_take]
            by_cases hle : n ≤ rem.length
            · rw [Nat.min_eq_left hle]
            · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_of_length_le (by omega)]
          · show ExclOptRel (StdoutViewRel s_post.os bf.stderr) bf.stdout
            change ExclOptRel (StdoutViewRel s1.os bf.stderr) bf.stdout at hr_so
            cases hbfo : bf.stdout with
            | none => trivial
            | some e =>
              rw [hbfo] at hr_so
              cases e with
              | invalid => exact False.elim hr_so
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | batch _ =>
                  refine ⟨hr_so.1, ?_, ?_⟩
                  · obtain ⟨d1, hget1, hk1, ha1⟩ := hr_so.2.1
                    exact ⟨d1, hget1, hk1, ha1⟩
                  · show ProcessOutcome.traceStreamBytes .stdout (s1.trace ++ TraceEvent.ofStdinBytes chunk) = _
                    rw [hts .stdout]; exact hr_so.2.2
                | channel evs => exact False.elim (hnoCh evs hbfo)
          · show ExclOptRel (StderrViewRel s_post.os) bf.stderr
            change ExclOptRel (StderrViewRel s1.os) bf.stderr at hr_se
            cases hbfe : bf.stderr with
            | none => trivial
            | some e =>
              rw [hbfe] at hr_se
              cases e with
              | invalid => exact False.elim hr_se
              | excl w =>
                rcases w with ⟨w⟩
                cases w with
                | inChannel => trivial
                | batch _ =>
                  refine ⟨hr_se.1, ?_, ?_⟩
                  · obtain ⟨d2, hget2, hk2, ha2⟩ := hr_se.2.1
                    exact ⟨d2, hget2, hk2, ha2⟩
                  · show ProcessOutcome.traceStreamBytes .stderr (s1.trace ++ TraceEvent.ofStdinBytes chunk) = _
                    rw [hts .stderr]; exact hr_se.2.2)
        (fun h => evalSvcRel_standard_userVaMapped (evalSvcRel_standard_of_det hdet) h)
        (fun h => h)).trans ?_
      rw [ownFrag_op, ownFrag_op, ownFrag_op]
      apply Iris.BIUpdate.mono
      refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
      refine pure_sep_intro_l ⟨hrun,
        by simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.appendTrace, CpuState.setFs, s1, CpuState.setMem, hpc],
        rfl, by rw [hinstEff]; exact hpd⟩ ?_
      exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced `SYS_read` (`63`) on `stdin` (`W0 = 0`) over `fragPtsToUninit rb.x1 rb.x2.toNat` and any
    `EffFragStep`. -/
theorem step_sys_read_stdin_eff_frag {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta
      (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
        ((if (rem.take rb.x2.toNat).length > 0 then [.memWrite rb.x1 (rem.take rb.x2.toNat).length] else []) ++
         [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 (rem.take rb.x2.toNat).length))])))
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
         ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
         ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
         ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro chunk
  have hmin_eq : min rb.x2.toNat MAX_RW_COUNT = rb.x2.toNat := Nat.min_eq_left hmax
  have hcl := step_sys_read_stdin_clamped_eff_frag (onExit := onExit) (pc := pc) (rb := rb)
    (rem := rem) halign hnr hfd heff
    (by dsimp only; rw [hmin_eq]; exact hpd) hzero
  dsimp only at hcl
  rwa [hmin_eq] at hcl

/-- Traced `SYS_read` (`63`) on `stdin` (`W0 = 0`) over initialized writable buffer `fragPtsTo`
    and any `EffFragStep`. -/
theorem step_sys_read_stdin_ptsTo_eff_frag {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta
      (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
        ((if (rem.take rb.x2.toNat).length > 0 then [.memWrite rb.x1 (rem.take rb.x2.toNat).length] else []) ++
         [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 (rem.take rb.x2.toNat).length))])))
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      (ownFrag (fragRegs rb) ∗
       ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗
       ownFrag (fragStdin rem)) ∗
      ((ownEffFrag fPost ∗
        (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
         ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
         ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
         ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  intro chunk
  have huninit :
      ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ⊢ |==> ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) := by
    rw [← hlen]
    exact ownFrag_fragPtsTo_uninit_of_full rb.x1 oldBs
  have hinner :
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ⊢
      iprop(|==> (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem))) := by
    have h1 :
        iprop(ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ⊢
        iprop(|==> (ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem))) :=
      (Iris.BI.sep_mono huninit .rfl).trans Iris.BIUpdate.frame_right
    exact (Iris.BI.sep_mono .rfl h1).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  have hstep := step_sys_read_stdin_eff_frag (onExit := onExit) (pc := pc) (rb := rb) (rem := rem)
    halign hnr hfd heff hpd hmax hzero
  have hlift :
      iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ∗
        ((ownEffFrag fPost ∗
          (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
           ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
           ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
           ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      iprop(|==> (ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
        ownEffFrag fPre ∗
        (ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)) ∗
        ((ownEffFrag fPost ∗
          (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
           ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
           ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
           ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64)))) := by
    have hmid :
        iprop((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ∗
          ((ownEffFrag fPost ∗
            (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
             ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
             ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
             ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
        iprop(|==> ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)) ∗
          ((ownEffFrag fPost ∗
            (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
             ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
             ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
             ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64)))) :=
      (Iris.BI.sep_mono hinner .rfl).trans Iris.BIUpdate.frame_right
    have hmid2 :
        iprop(ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBs) ∗ ownFrag (fragStdin rem)) ∗
            ((ownEffFrag fPost ∗
              (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
               ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
               ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
               ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64)))) ⊢
        iprop(|==> (ownEffFrag fPre ∗
          ((ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗ ownFrag (fragStdin rem)) ∗
            ((ownEffFrag fPost ∗
              (ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
               ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
               ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
               ownFrag (fragStdin (rem.drop rb.x2.toNat)))) -∗ ExecAtEffRaw onExit (pc + 4#64))))) :=
      (Iris.BI.sep_mono .rfl hmid).trans
        (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
    exact (Iris.BI.sep_mono .rfl hmid2).trans
      (Iris.BI.sep_symm.trans (Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono Iris.BI.sep_symm)))
  exact hlift.trans ((Iris.BIUpdate.mono hstep).trans bupd_execAtEffRaw)

/-- Traced `SYS_set_tid_address` (`96`), `SYS_getpid` (`172`), and `SYS_gettid` (`178`) returning
    `SIM_TID = 1` in `X0` over any `EffFragStep`. -/
theorem step_sys_tid_eff_frag {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SET_TID_ADDRESS ∨ rb.x8 = SYS_GETPID ∨ rb.x8 = SYS_GETTID)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta
      [.pc pc, .svcObs rb.x8 (if rb.x8 = SYS_SET_TID_ADDRESS then [rb.x0, SIM_TID] else [SIM_TID])]) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      ownFrag (fragRegs rb) ∗
      ((ownEffFrag fPost ∗
        ownFrag (fragRegs { rb with x0 := SIM_TID })) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  let delta : List Effect :=
    [.pc pc, .svcObs rb.x8 (if rb.x8 = SYS_SET_TID_ADDRESS then [rb.x0, SIM_TID] else [SIM_TID])]
  have h := step_exec_det_svc_eff_frag_raw (onExit := onExit) (pc := pc)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ ownFrag (fragRegs { rb with x0 := SIM_TID })))
    halign heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc _
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s (fragRegs rb))).trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have hx8 : s.readReg64 Reg.x8 = rb.x8 := by rw [← hrb]; rfl
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := by rw [← hrb]; rfl
    let s_post := (s.writeReg64 Reg.x0 SIM_TID).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hsRaw_eq : sRaw = s_post := by
        unfold Syscall.standard Syscall.dispatch at hsRaw
        rcases hnr with h | h | h <;> (rw [hx8, h] at hsRaw; exact hsRaw)
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    have hinstEff :
        .pc pc :: instEffects s s_post (.system false 0#16) = delta := by
      have hpost_run : s_post.status = .Running := hrun
      have hret_eq : s_post.readReg64 Reg.x0 = SIM_TID := by
        simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.write, RegFile.read]
      rcases hnr with h | h | h
      · rw [instEffects_svc0, linuxSvcEffects_running_96 (hx8.trans h) hpost_run, hx0, hret_eq]
        dsimp only [delta]; rw [h]; rfl
      · rw [instEffects_svc0, linuxSvcEffects_running_172 (hx8.trans h) hpost_run, hret_eq]
        dsimp only [delta]; rw [h]; rfl
      · rw [instEffects_svc0, linuxSvcEffects_running_178 (hx8.trans h) hpost_run, hret_eq]
        dsimp only [delta]; rw [h]; rfl
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb) (b' := fragRegs { rb with x0 := SIM_TID }) (fun bf hrel => by
        refine machineRelProp_update_regs (s := s) (s' := s_post) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
        simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl)
      (fun h => h)
      (fun h => h)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun,
      by simp [s_post, CpuState.advancePC, CpuState.writeReg64, hpc],
      rfl, by rw [hinstEff]; exact hpd⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- Traced deterministic `SYS_mmap` (`222`) zero-length error path (`rb.x1 = 0`, valid anonymous
    private protection/flags, `rb.x5 = 0`): returns `-EINVAL` in `X0`, leaves memory and OS state
    unchanged, and emits `[.pc pc, .svcObs SYS_MMAP [rb.x0, 0#64, rb.x2, rb.x3, 0#64, 0#64, -EINVAL]]`. -/
theorem step_sys_mmap_zero_einval_eff_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen : rb.x1 = 0#64)
    (hprot : rb.x2 = MMAP_PROT_RW ∨ rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK ∨
      rb.x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff : rb.x5 = 0#64)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (hpd : Pdelta [.pc pc, .svcObs SYS_MMAP [rb.x0, 0#64, rb.x2, rb.x3, 0#64, 0#64, -EINVAL]]) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fPre ∗
      ownFrag (fragRegs rb) ∗
      ((ownEffFrag fPost ∗
        ownFrag (fragRegs { rb with x0 := -EINVAL })) -∗ ExecAtEffRaw onExit (pc + 4#64))) ⊢
      ExecAtEffRaw onExit pc := by
  let delta : List Effect :=
    [.pc pc, .svcObs SYS_MMAP [rb.x0, 0#64, rb.x2, rb.x3, 0#64, 0#64, -EINVAL]]
  have h := step_exec_det_svc_eff_frag_raw (onExit := onExit) (pc := pc)
    (P := ownFrag (fragRegs rb))
    (Q := fun pc' => iprop(⌜pc' = pc + 4#64⌝ ∗ ownFrag (fragRegs { rb with x0 := -EINVAL })))
    halign heff ?_
  · exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl cont_fixed_pc_eff))).trans h
  · intro s hrun hpc _
    have hdrop :
        iprop(StateInterp s ∗ ownFrag (fragCodeAt pc (leBytes32 svc0Word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterp s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterp_ownFrag_rel s (fragRegs rb))).trans ?_
    refine pure_sep_elim_l fun hrel0 => ?_
    have hrb : MachineRegs.ofState s = rb := hrel0.1
    have hx0 : s.readReg64 Reg.x0 = rb.x0 := congrArg MachineRegs.x0 hrb
    have hx1 : s.readReg64 Reg.x1 = 0#64 := (congrArg MachineRegs.x1 hrb).trans hlen
    have hx2 : s.readReg64 Reg.x2 = rb.x2 := congrArg MachineRegs.x2 hrb
    have hx3 : s.readReg64 Reg.x3 = rb.x3 := congrArg MachineRegs.x3 hrb
    have hx5 : s.readReg64 Reg.x5 = 0#64 := (congrArg MachineRegs.x5 hrb).trans hoff
    have hx8 : s.readReg64 Reg.x8 = SYS_MMAP := (congrArg MachineRegs.x8 hrb).trans hnr
    let s_post := (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
    have hdet : ∀ sRaw, Syscall.standard s sRaw → wrapSvcState s sRaw = s_post := by
      intro sRaw hsRaw
      have hmmap : Arm64.execMmapRel s sRaw := by
        unfold Syscall.standard Syscall.dispatch at hsRaw
        rw [hx8] at hsRaw
        exact hsRaw
      have hbad :
          ((rb.x2 != MMAP_PROT_RW && rb.x2 != MMAP_PROT_NONE) ||
            (rb.x3 != MMAP_FLAGS_PRIVATE_ANON && rb.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
              rb.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
            (0#64 : BitVec 64) != 0#64) = false := by
        rcases hprot with hp | hp <;> rcases hflags with hf | hf | hf <;>
          simp only [hp, hf] <;> decide
      have hzero : ((0#64 : BitVec 64).toNat == 0) = true := rfl
      have hsRaw_eq : sRaw = s_post := by
        unfold Arm64.execMmapRel AsmCore.execMmapRel Arm64.arm64Args at hmmap
        simp only [hx1, hx2, hx3, hx5, hbad, hzero, Bool.false_eq_true, ↓reduceIte] at hmmap
        rw [hmmap]
        rfl
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    have hinstEff :
        .pc pc :: instEffects s s_post (.system false 0#16) = delta := by
      have hpost_run : s_post.status = .Running := hrun
      have hret_eq : s_post.readReg64 Reg.x0 = -EINVAL := by
        simp [s_post, CpuState.advancePC, CpuState.writeReg64, CpuState.readReg64,
          RegFile.write, RegFile.read]
      have hanon : ((rb.x3 &&& 0x20#64) == 0#64) = false := by
        rcases hflags with hf | hf | hf <;> rw [hf] <;> decide
      rw [instEffects_svc0, linuxSvcEffects_running_222 hx8 hpost_run]
      simp only [hx0, hx1, hx2, hx3, hx5, hret_eq, hanon, Bool.false_eq_true, ↓reduceIte, delta]
    refine Iris.BI.exists_intro_trans s_post (pure_sep_intro_l hdet ?_)
    refine (stateInterp_ownFrag_bupd_update (s := s) (s' := s_post)
      (b := fragRegs rb) (b' := fragRegs { rb with x0 := -EINVAL }) (fun bf hrel => by
        refine machineRelProp_update_regs (s := s) (s' := s_post) ?_ rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl rfl hrel rfl rfl
        simp only [s_post, MachineRegs.ofState_advancePC, MachineRegs.ofState_writeReg64, hrb]; rfl)
      (fun h => h)
      (fun h => h)).trans ?_
    apply Iris.BIUpdate.mono
    refine Iris.BI.exists_intro_trans (pc + 4#64) ?_
    refine pure_sep_intro_l ⟨hrun,
      by simp [s_post, CpuState.advancePC, CpuState.writeReg64, hpc],
      rfl, by rw [hinstEff]; exact hpd⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)

/-- General traced `SYS_exit` (`93`) and `SYS_exit_group` (`94`) rule parameterized by any
    `EffExitObsRaw fObs Pobs`, extracting `Pobs eff` for the trace prefix before termination and
    appending `[.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit rb.x0)]`. -/
theorem step_sys_exit_eff_obs {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fObs : EffFrag} {Pobs : List Effect → Prop}
    {outBytes errBytes : List (BitVec 8)} {dq : Iris.DFrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hobs : EffExitObsRaw fObs Pobs)
    (hexit : ∀ (fs : FsState) (eff : List Effect), fs.entries = entries → Pobs eff →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }
        (eff ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit (rb.x0 &&& 0xff#64))])) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
      ownEffFrag fObs ∗
      ownFrag (fragRegs rb) ∗
      ownFrag (fragStdout outBytes) ∗
      ownFrag (fragStderr errBytes) ∗
      ownFrag (fragFsEntries dq entries)) ⊢
      ExecAtEffRaw onExit pc := by
  let fAll : MachineFrag :=
    fragCodeAt pc (leBytes32 svc0WordEff) •
      (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)))
  have hpack :
      iprop(ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
        ownEffFrag fObs ∗
        ownFrag (fragRegs rb) ∗
        ownFrag (fragStdout outBytes) ∗
        ownFrag (fragStderr errBytes) ∗
        ownFrag (fragFsEntries dq entries)) ⊢
      iprop(ownFrag fAll ∗ ownEffFrag fObs) := by
    dsimp only [fAll]
    rw [ownFrag_op, ownFrag_op, ownFrag_op, ownFrag_op]
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    exact Iris.BI.sep_symm
  have hexit_step : ∀ (s : State) (eff0 : List Effect),
      s.status = .Running → s.pc = pc → MachineRelProp s fAll → Pobs eff0 →
      ∀ s', Step Program.pureMem s s' →
        ∃ code, s'.status = .Exited code ∧
          onExit (ProcessOutcome.ofState code s') (eff0 ++ stepEffects Program.pureMem s s') := by
    intro s eff0 hrun hpc hrel hpobs s' hstep
    have hr_code : MachineRelProp s (fragCodeAt pc (leBytes32 svc0Word)) :=
      machineRelProp_mono hrel ⟨_, rfl⟩
    have hrest1 : MachineRelProp s (fragRegs rb • (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries))) :=
      machineRelProp_mono hrel ⟨_, Iris.ORA.comm⟩
    have hrb : MachineRegs.ofState s = rb :=
      (exclOptRel_op_some_frame_none hrest1.1).2
    have hrest2 : MachineRelProp s (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries)) :=
      machineRelProp_mono hrest1 ⟨_, Iris.ORA.comm⟩
    have hout : ProcessOutcome.traceStreamBytes .stdout s.trace = outBytes :=
      (exclOptRel_op_some_frame_none (fragStdout outBytes • (fragStderr errBytes • fragFsEntries dq entries) |> fun _ => hrest2.2.2.2.2.2.2.2.2.2.2.1)).2.2.2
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
    have hfetch : Program.pureMem.fetchState s = some (.system false 0#16) := by
      exact fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign decode_svc0Word (by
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
      dsimp only
      rcases hnr with h | h
      · rw [instEffects_svc0, linuxSvcEffects_exited_93 (hx8.trans h) rfl, hx0, h]
      · rw [instEffects_svc0, linuxSvcEffects_exited_94 (hx8.trans h) rfl, hx0, h]
    obtain ⟨sRaw, sve', hsRaw, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hstep
    have hsRaw_eq : sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := hstd sRaw hsRaw
    have hwrap : wrapSvcState s sRaw = s.setStatus (.Exited (rb.x0 &&& 0xff#64)) := by
      rw [hsRaw_eq]
      exact wrapSvcState_eq_of_preserves_frozen (fun _ _ => rfl) rfl
    rw [hwrap]
    refine ⟨rb.x0 &&& 0xff#64, rfl, ?_⟩
    have hstepeff' : stepEffects Program.pureMem s { s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with sve := sve' } =
        stepEffects Program.pureMem s (s.setStatus (.Exited (rb.x0 &&& 0xff#64))) := by
      unfold stepEffects; rw [hfetch, hpc]; rfl
    rw [hstepeff', hstepeff]
    have htr : ({ s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with sve := sve' } : State).trace = s.trace := rfl
    have hfs : ({ s.setStatus (.Exited (rb.x0 &&& 0xff#64)) with sve := sve' } : State).fs = s.fs := rfl
    simp only [ProcessOutcome.ofState, htr, hfs, hout, herr]
    exact hexit s.fs eff0 hent hpobs
  unfold ExecAtEffRaw ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff0 => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun synced => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    have hcomb :
        iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
            ownEffFrag fObs ∗
            ownFrag (fragRegs rb) ∗
            ownFrag (fragStdout outBytes) ∗
            ownFrag (fragStderr errBytes) ∗
            ownFrag (fragFsEntries dq entries)) ∗
          ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff0 = traceEffectsCore (Arm64.stepEffects Program.pureMem) tr)⌝) ∗
          (StateInterp s ∗ StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon synced)) ⊢
        iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s ∧
            (synced = true → eff0 = traceEffectsCore (Arm64.stepEffects Program.pureMem) tr)⌝ ∗
          ((StateInterp s ∗ ownFrag fAll) ∗
           (StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon synced ∗ ownEffFrag fObs))) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hpack .rfl) .rfl).trans ?_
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
    refine (Iris.BI.sep_mono (stateInterp_ownFrag_rel s fAll)
      (stopTraceEffInterpCore_ownEffFrag_extract arm64LinuxCpuView RegWidth box.val tr eff0 s.dit memCap fObs
        (fun hr => hobs.extract eff0 s.dit memCap synced hr) horizon)).trans ?_
    refine pure_sep_elim_l fun hrel => ?_
    refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
    intro hpobs
    refine SafeRunTraceEffCore.step hrun (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
    obtain ⟨_, hst, hout⟩ := hexit_step s eff0 hrun hpc hrel hpobs s' hstep
    exact SafeRunTraceEffCore.exited hst hout
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun dmBox => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl sep_elim_l_core)).trans ?_
      have hcomb :
          iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
              ownEffFrag fObs ∗
              ownFrag (fragRegs rb) ∗
              ownFrag (fragStdout outBytes) ∗
              ownFrag (fragStderr errBytes) ∗
              ownFrag (fragFsEntries dq entries)) ∗
            ⌜s.status = .Running ∧ s.pc = pc⌝) ∗
            (StateInterpOom true s ∗ StopTraceEffInterpOomCore arm64LinuxCpuView RegWidth oomBox.val true eff0 s.dit memCap dmBox.val)) ⊢
          iprop(⌜s.status = .Running ∧ s.pc = pc⌝ ∗
            ((StateInterpOom true s ∗ ownFrag fAll) ∗
             (StopTraceEffInterpOomCore arm64LinuxCpuView RegWidth oomBox.val true eff0 s.dit memCap dmBox.val ∗ ownEffFrag fObs))) := by
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono hpack .rfl) .rfl).trans ?_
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
      refine (Iris.BI.sep_mono (stateInterpOom_ownFrag_rel_va_sig s fAll)
        (stopTraceEffInterpOomCore_ownEffFrag_extract arm64LinuxCpuView RegWidth oomBox.val eff0 s.dit memCap fObs
          (fun hr => hobs.extract eff0 s.dit memCap false hr) dmBox.val)).trans ?_
      refine pure_sep_elim_l fun ⟨_, _, hrel_oom⟩ => ?_
      refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
      intro hpobs
      have hrel : MachineRelProp s fAll := by
        have h := machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_oom
        rwa [stripOom_of_neutral] at h
      refine SafeRunEffOomInvOrCore.step hrun (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
      obtain ⟨_, hst, hout⟩ := hexit_step s eff0 hrun hpc hrel hpobs s' hstep
      exact SafeRunEffOomInvOrCore.exited hst hout
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      have hcomb :
          iprop(((ownFrag (fragCodeAt pc (leBytes32 svc0WordEff)) ∗
              ownEffFrag fObs ∗
              ownFrag (fragRegs rb) ∗
              ownFrag (fragStdout outBytes) ∗
              ownFrag (fragStderr errBytes) ∗
              ownFrag (fragFsEntries dq entries)) ∗
            ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOom true s ∗ StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon)) ⊢
          iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ ∗
            ((StateInterpOom true s ∗ ownFrag fAll) ∗
             (StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff0 s.dit memCap horizon ∗ ownEffFrag fObs))) := by
        refine (Iris.BI.sep_mono (Iris.BI.sep_mono hpack .rfl) .rfl).trans ?_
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
      refine (Iris.BI.sep_mono (stateInterpOom_ownFrag_rel_va_sig s fAll)
        (stopTraceEffInterpCore_ownEffFrag_extract arm64LinuxCpuView RegWidth box.val tr eff0 s.dit memCap fObs
          (fun hr => hobs.extract eff0 s.dit memCap false hr) horizon)).trans ?_
      refine pure_sep_elim_l fun ⟨_, _, hrel_oom⟩ => ?_
      refine (Iris.BI.pure_mono (PROP := Iris.UPred WorldUR) ?_).trans Iris.BIUpdate.intro
      intro hpobs
      have hrel : MachineRelProp s fAll := by
        have h := machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_oom
        rwa [stripOom_of_neutral] at h
      refine SafeRunTraceEffOomCore.step hrun (step_pureMem_exists_of_running hrun) fun s' hstep => ?_
      obtain ⟨_, hst, hout⟩ := hexit_step s eff0 hrun hpc hrel hpobs s' hstep
      exact SafeRunTraceEffOomCore.exited hst hout

/-! ## 4. Traced Adequacy (`adequacy_safeRunEff_raw_budget`, `adequacy_processRunsTo_eff_raw_budget`) -/

/-- `ElfImage.loadState` initializes `PSTATE.DIT = false` (`0`), matching Linux `start_thread`. -/
theorem loadState_dit {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) : s0.dit = false := by
  unfold ElfImage.loadState at hload
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at hload
  split at hload
  · cases hload
  · split at hload
    · cases hload
    · split at hload
      · cases hload
      · cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          rfl


/-- Initial orthogonal effect-channel fragment for adequacy at optional memory-access cap `memCap`. -/
abbrev initEffFrag (dit : Bool) (memCap : Option Nat) : EffFrag :=
  initEffFragCore dit memCap

/-- Decompose `ownEffFrag (initEffFrag dit memCap)` into individual channel resources. -/
theorem ownEffFrag_initEffFrag (dit : Bool) (memCap : Option Nat) :
    ownEffFrag (initEffFrag dit memCap) =
      iprop(ownEffects [] ∗ ownCtTrace [] ∗ ownSyscallTrace [] ∗
        ownDit (.own 1) dit ∗ ownMemCap memCap ∗
        match memCap with | none => ownMemCreditsUnbounded | some B => ownMemCredits B) :=
  ownEffFragCore_initEffFragCore arm64LinuxCpuView RegWidth dit memCap

/-- Core traced adequacy theorem for `ExecAtEffRaw` with optional memory-access cap `memCap`. -/
theorem adequacy_safeRunEff_raw_budget {onExit : ProcessOutcome → List Effect → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag} (memCap : Option Nat)
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap)) ⊢ ExecAtEffRaw onExit entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl) :
    SafeRunEff onExit [] s0 :=
  adequacy_safeRunEff_raw_budget_core arm64EffArch memCap hrun hpc hva hrel hexec hsig hinv

/-- Process-level traced adequacy corollary with optional memory-access cap `memCap`. -/
theorem adequacy_processRunsTo_eff_raw_budget {onExit : ProcessOutcome → Prop}
    {oom : State → Prop} {tracePost : ProcessOutcome → List Effect → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFrag} (memCap : Option Nat)
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMapped s0.mem)
    (hrel : MachineRelProp s0 f0)
    (hexec : iprop(ownFrag f0 ∗ ownEffFrag (initEffFrag s0.dit memCap)) ⊢
      ExecAtEffRaw (fun out tr => onExit out ∧ tracePost out tr) entryPc)
    (hsig : SigStateInv s0 := by decide)
    (hinv : s0.fpcr = 0#32 := by rfl) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost :=
  processRunsTo_mono_oom
    (SafeRunEff.to_processRunsTo (adequacy_safeRunEff_raw_budget memCap hrun hpc hva hrel hexec hsig hinv))

/-! ## 5. Virtual-IR `ctTraceOwn` Transport under `ExecAtEffRaw` -/

private theorem ctEffect?_idem {e e' : Effect} (h : AsmCore.ctEffect? e = some e') :
    AsmCore.ctEffect? e' = some e' := by
  cases e with
  | varTime => cases h
  | syscall ev =>
    cases ev with
    | write fd bs ret =>
      cases bs with
      | none => injection h with he; subst he; rfl
      | some l =>
        injection h with he; subst he
        simp [AsmCore.ctEffect?]
    | pwrite64 fd bs pos ret =>
      cases bs with
      | none => injection h with he; subst he; rfl
      | some l =>
        injection h with he; subst he
        simp [AsmCore.ctEffect?]
    | sendto fd bs flags dest ret =>
      cases bs with
      | none => injection h with he; subst he; rfl
      | some l =>
        injection h with he; subst he
        simp [AsmCore.ctEffect?]
    | recvfrom fd bs trunc ret =>
      cases bs with
      | none => injection h with he; subst he; rfl
      | some l =>
        injection h with he; subst he
        simp [AsmCore.ctEffect?]
    | _ => injection h with he; subst he; rfl
  | _ => injection h with he; subst he; rfl

private theorem ctTrace?_idem {tr ct : List Effect} (h : AsmCore.ctTrace? tr = some ct) :
    AsmCore.ctTrace? ct = some ct := by
  induction tr generalizing ct with
  | nil => cases h; rfl
  | cons e rest ih =>
    simp only [AsmCore.ctTrace?, List.mapM_cons] at h
    cases he : AsmCore.ctEffect? e with
    | none => simp [he] at h
    | some e' =>
      rw [he] at h
      cases hr : rest.mapM AsmCore.ctEffect? with
      | none => simp [hr] at h
      | some rest' =>
        rw [hr] at h
        injection h with hct; subst hct
        have hih : rest'.mapM AsmCore.ctEffect? = some rest' := ih hr
        simp only [AsmCore.ctTrace?, List.mapM_cons, ctEffect?_idem he, hih]
        rfl

private theorem ctTrace?_append_iff {a b c : List Effect} :
    AsmCore.ctTrace? (a ++ b) = some c ↔
      ∃ a' b', AsmCore.ctTrace? a = some a' ∧ AsmCore.ctTrace? b = some b' ∧ c = a' ++ b' := by
  induction a generalizing c with
  | nil =>
    constructor
    · intro h; exact ⟨[], c, rfl, h, rfl⟩
    · rintro ⟨a', b', ha, hb, rfl⟩; cases ha; exact hb
  | cons e rest ih =>
    simp only [List.cons_append, AsmCore.ctTrace?, List.mapM_cons]
    cases he : AsmCore.ctEffect? e with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨a', b', ha, _, _⟩; cases ha
    | some e' =>
      cases hrest : (rest ++ b).mapM AsmCore.ctEffect? with
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨a', b', ha, hb, _⟩
          cases h1 : rest.mapM AsmCore.ctEffect? with
          | none => simp [h1] at ha
          | some r' =>
            have hsome : (rest ++ b).mapM AsmCore.ctEffect? = some (r' ++ b') :=
              ih.mpr ⟨r', b', h1, hb, rfl⟩
            rw [hrest] at hsome; cases hsome
      | some rb =>
        constructor
        · intro hc
          injection hc with hc'; subst hc'
          obtain ⟨r', b', hr, hb, hrb⟩ := ih.mp hrest
          refine ⟨e' :: r', b', ?_, hb, by rw [hrb]; rfl⟩
          rw [show rest.mapM AsmCore.ctEffect? = some r' from hr]; rfl
        · rintro ⟨a', b', ha, hb, rfl⟩
          cases h1 : rest.mapM AsmCore.ctEffect? with
          | none => simp [h1] at ha
          | some r' =>
            rw [h1] at ha
            injection ha with ha'; subst ha'
            have hsome : (rest ++ b).mapM AsmCore.ctEffect? = some (r' ++ b') :=
              ih.mpr ⟨r', b', h1, hb, rfl⟩
            have hrb : rb = r' ++ b' := Option.some.inj (hrest.symm.trans hsome)
            rw [hrb]; rfl

private theorem ctTrace?_length_eq {a a' : List Effect}
    (ha : AsmCore.ctTrace? a = some a') : a'.length = a.length := by
  induction a generalizing a' with
  | nil => cases ha; rfl
  | cons e rest ih =>
    simp only [AsmCore.ctTrace?, List.mapM_cons] at ha
    cases he : AsmCore.ctEffect? e with
    | none => simp [he] at ha
    | some e' =>
      rw [he] at ha
      cases hr : rest.mapM AsmCore.ctEffect? with
      | none => simp [hr] at ha
      | some r' =>
        rw [hr] at ha
        injection ha with ha'; subst ha'
        simp [ih hr]

private theorem ctTrace?_self_append_left {a b : List Effect}
    (h : AsmCore.ctTrace? (a ++ b) = some (a ++ b)) :
    AsmCore.ctTrace? a = some a := by
  obtain ⟨a', b', ha, _, heq⟩ := ctTrace?_append_iff.mp h
  have hlen : a'.length = a.length := ctTrace?_length_eq ha
  have ha_eq : a = a' := by
    have := congrArg (List.take a.length) heq
    rw [List.take_left, List.take_left' hlen] at this
    exact this
  rwa [← ha_eq] at ha

private theorem memAccessBytes_eq_foldl (tr : List Effect) :
    AsmCore.memAccessBytes tr =
      tr.foldl (fun acc e => match e with | .memRead _ n | .memWrite _ n => acc + n | _ => acc) 0 := by
  unfold AsmCore.memAccessBytes
  congr 1; funext acc e; cases e <;> rfl

private theorem memAccessBytes_foldl_shift (acc : Nat) (tr : List Effect) :
    tr.foldl (fun acc e => match e with | .memRead _ n | .memWrite _ n => acc + n | _ => acc) acc =
      acc + AsmCore.memAccessBytes tr := by
  induction tr generalizing acc with
  | nil => simp [AsmCore.memAccessBytes]
  | cons e rest ih =>
    rw [List.foldl_cons, ih]
    have hrhs : AsmCore.memAccessBytes (e :: rest) =
        (match e with | .memRead _ n | .memWrite _ n => 0 + n | _ => 0) + AsmCore.memAccessBytes rest := by
      rw [memAccessBytes_eq_foldl, List.foldl_cons, ih]
    rw [hrhs]
    cases e <;> simp [Nat.add_assoc]

private theorem memAccessBytes_append_local (a b : List Effect) :
    AsmCore.memAccessBytes (a ++ b) = AsmCore.memAccessBytes a + AsmCore.memAccessBytes b := by
  rw [memAccessBytes_eq_foldl (a ++ b), List.foldl_append, memAccessBytes_foldl_shift,
    ← memAccessBytes_eq_foldl]

private theorem memAccessBytes_of_ctTrace? {tr ct : List Effect}
    (h : AsmCore.ctTrace? tr = some ct) :
    AsmCore.memAccessBytes ct = AsmCore.memAccessBytes tr := by
  induction tr generalizing ct with
  | nil => cases h; rfl
  | cons e rest ih =>
    simp only [AsmCore.ctTrace?, List.mapM_cons] at h
    cases he : AsmCore.ctEffect? e with
    | none => simp [he] at h
    | some e' =>
      rw [he] at h
      cases hr : rest.mapM AsmCore.ctEffect? with
      | none => simp [hr] at h
      | some r' =>
        rw [hr] at h
        injection h with h'; subst h'
        have hcons_r : AsmCore.memAccessBytes (e' :: r') =
            AsmCore.memAccessBytes [e'] + AsmCore.memAccessBytes r' :=
          memAccessBytes_append_local [e'] r'
        have hcons_l : AsmCore.memAccessBytes (e :: rest) =
            AsmCore.memAccessBytes [e] + AsmCore.memAccessBytes rest :=
          memAccessBytes_append_local [e] rest
        rw [hcons_r, hcons_l, ih hr]
        congr 1
        cases e with
        | varTime => cases he
        | syscall ev =>
          cases ev with
          | write fd bs ret =>
            cases bs <;> (injection he with h'; subst h'; rfl)
          | pwrite64 fd bs pos ret =>
            cases bs <;> (injection he with h'; subst h'; rfl)
          | sendto fd bs flags dest ret =>
            cases bs <;> (injection he with h'; subst h'; rfl)
          | recvfrom fd bs trunc ret =>
            cases bs <;> (injection he with h'; subst h'; rfl)
          | _ => injection he with h'; subst h'; rfl
        | _ => injection he with h'; subst h'; rfl

/-- Clear ONLY the `ct` `TrackSlot` of an `EffFrag`. -/
def stripCtEffFrag (f : EffFrag) : EffFrag := { f with ct := .none }

/-- Clear ONLY the `ct` `TrackSlot` of a `StopTraceUR`. -/
def stripCtStopTrace (x : StopTraceUR) : StopTraceUR :=
  Iris.View.mk x.auth (x.frag.1, stripCtEffFrag x.frag.2)

/-- Clear ONLY the `ct` `TrackSlot` of a `WorldUR` element. -/
def stripCtWorld (w : WorldUR) : WorldUR :=
  (w.1, (stripCtStopTrace w.2.1, w.2.2))

private theorem stripCtEffFrag_op (a b : EffFrag) :
    stripCtEffFrag (a • b) = stripCtEffFrag a • stripCtEffFrag b := by
  apply EffFragCore.ext <;> rfl

theorem stripCtWorld_op (w1 w2 : WorldUR) :
    stripCtWorld (w1 • w2) = stripCtWorld w1 • stripCtWorld w2 := by
  apply Prod.ext rfl
  apply Prod.ext _ rfl
  rcases w1 with ⟨_, ⟨⟨a1, f1⟩, _⟩⟩
  rcases w2 with ⟨_, ⟨⟨a2, f2⟩, _⟩⟩
  change Iris.View.mk (a1 • a2) ((f1.1 • f2.1), stripCtEffFrag (f1.2 • f2.2)) =
    Iris.View.mk (a1 • a2) ((f1.1 • f2.1), stripCtEffFrag f1.2 • stripCtEffFrag f2.2)
  rw [stripCtEffFrag_op]

private theorem effFragRelCore_stripCt {a : EffAuthCore RegWidth} {f : EffFrag}
    (h : EffFragRelCore a f) : EffFragRelCore a (stripCtEffFrag f) := by
  refine ⟨h.1, trivial, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    (fun hl => ?_), h.2.2.2.2.2.2.2.2⟩
  have he := h.2.2.2.2.2.2.2.1 hl
  exact ⟨he.1, .inl rfl, he.2.2.1, he.2.2.2.1, he.2.2.2.2⟩

private theorem stopTraceViewRel_stripCt {n : Nat}
    {a : DiscreteVal (((Sum (StopPredCore State) (State → Prop) × Option (Sum Nat (BitVec 64 → Option DataCellUR))) × List State) × (Bool × EffAuthCore RegWidth))}
    {f : StopTraceFragURCore State RegWidth}
    (h : StopTraceViewRelCore State RegWidth n a f) :
    StopTraceViewRelCore State RegWidth n a (f.1, stripCtEffFrag f.2) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  have h4 := h.2.2.2
  cases htr : a.val.2.1
  · simp only [htr, Bool.false_eq_true, ↓reduceIte] at h4 ⊢
    exact ⟨h4.1, .inl rfl, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2⟩
  · simp only [htr, ↓reduceIte] at h4 ⊢
    exact effFragRelCore_stripCt h4

theorem stripCtWorld_validN {n : Nat} {w : WorldUR} (hv : ✓{n} w) : ✓{n} (stripCtWorld w) := by
  refine ⟨hv.1, ?_, hv.2.2⟩
  rcases w with ⟨_, ⟨⟨oa, f⟩, _⟩⟩
  have hv_s : ✓{n} (Iris.View.mk oa f : StopTraceUR) := hv.2.1
  cases oa with
  | none =>
    rcases hv_s with ⟨a, ha⟩
    exact ⟨a, stopTraceViewRel_stripCt ha⟩
  | some p =>
    rcases p with ⟨dq, ag⟩
    rcases hv_s with ⟨hdq, ⟨a, hag, hrel⟩⟩
    exact ⟨hdq, ⟨a, hag, stopTraceViewRel_stripCt hrel⟩⟩

/-- `UPred WorldUR` assertion invariant under stripping the `ct` `TrackSlot`. -/
def StripCtInvRaw (P : Iris.UPred WorldUR) : Prop :=
  ∀ (n : Nat) (w : WorldUR) (hv : ✓{n} w),
    P n ⟨w, hv⟩ → P n ⟨stripCtWorld w, stripCtWorld_validN hv⟩

theorem stripCtInvRaw_ownM_of_eq {a : WorldUR} (ha : stripCtWorld a = a) :
    StripCtInvRaw (UPred.ownM a) := by
  intro n w hv hord
  obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hord
  have hweq : w = a • z := Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
  refine Iris.IncOrd.incN_ordN ⟨stripCtWorld z, Iris.OFE.Dist.of_eq ?_⟩
  change stripCtWorld w = a • stripCtWorld z
  rw [hweq, stripCtWorld_op, ha]

theorem stripCtInvRaw_emp : StripCtInvRaw (iprop(emp) : Iris.UPred WorldUR) :=
  stripCtInvRaw_ownM_of_eq rfl

theorem stripCtInvRaw_pure (φ : Prop) : StripCtInvRaw (iprop(⌜φ⌝) : Iris.UPred WorldUR) :=
  fun _ _ _ h => h

theorem stripCtInvRaw_ownFrag (f : MachineFrag) : StripCtInvRaw (ownFrag f) :=
  stripCtInvRaw_ownM_of_eq rfl

theorem stripCtInvRaw_ownDit (dq : Iris.DFrac) (d : Bool) : StripCtInvRaw (ownDit dq d) :=
  stripCtInvRaw_ownM_of_eq rfl

theorem stripCtInvRaw_ownMemCredits (k : Nat) : StripCtInvRaw (ownMemCredits k) :=
  stripCtInvRaw_ownM_of_eq rfl

theorem stripCtInvRaw_ownMemCreditsUnbounded : StripCtInvRaw ownMemCreditsUnbounded :=
  stripCtInvRaw_ownM_of_eq rfl

theorem stripCtInvRaw_sep {P Q : Iris.UPred WorldUR}
    (hP : StripCtInvRaw P) (hQ : StripCtInvRaw Q) :
    StripCtInvRaw iprop(P ∗ Q) := by
  intro n w hv ⟨w1, w2, hw, hp, hq⟩
  have hv_op : ✓{n} (w1 • w2) := Iris.ORA.validN_of_ordN hw hv
  have hv1 : ✓{n} w1 := Iris.ORA.validN_op_left hv_op
  have hv2 : ✓{n} w2 := Iris.ORA.validN_op_right hv_op
  obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hw
  have hweq : w = (w1 • w2) • z := Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
  refine ⟨stripCtWorld w1, stripCtWorld w2, ?_, hP n w1 hv1 hp, hQ n w2 hv2 hq⟩
  refine Iris.IncOrd.incN_ordN ⟨stripCtWorld z, Iris.OFE.Dist.of_eq ?_⟩
  change stripCtWorld w = (stripCtWorld w1 • stripCtWorld w2) • stripCtWorld z
  rw [hweq, stripCtWorld_op, stripCtWorld_op]

private theorem stopTraceUR_auth_op_none
    {a : DiscreteVal (((Sum (StopPredCore State) (State → Prop) × Option (Sum Nat (BitVec 64 → Option DataCellUR))) × List State) × (Bool × EffAuthCore RegWidth))}
    {x : StopTraceUR}
    (hv : ✓{0} (Iris.ORA.op (●V a : StopTraceUR) x)) : x.auth = none := by
  rcases x with ⟨xa, xf⟩
  cases xa with
  | none => rfl
  | some p =>
    dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op, Iris.optionOp] at hv
    exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l p.1 hv.1)

private theorem trackSlot_op_eq_own {α : Type} {c1 c2 : TrackSlot α} {v : α}
    (h : c1 • c2 = .own v) : (c1 = .own v ∧ c2 = .none) ∨ (c1 = .none ∧ c2 = .own v) := by
  cases c1 <;> cases c2 <;> simp only [Iris.ORA.op, TrackSlot.op] at h
  · cases h
  · injection h with hv; exact .inr ⟨rfl, by subst hv; rfl⟩
  · cases h
  · cases h
  · injection h with hv; exact .inl ⟨by subst hv; rfl, rfl⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h

private theorem stripCtWorld_eq_self {w : WorldUR} (hnone : w.2.1.frag.2.ct = .none) :
    stripCtWorld w = w := by
  rcases w with ⟨m, ⟨⟨oa, ⟨f1, f2⟩⟩, g⟩⟩
  dsimp only at hnone
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change Iris.View.mk oa (f1, { f2 with ct := .none }) = Iris.View.mk oa (f1, f2)
  congr 2; apply EffFragCore.ext <;> first | rfl | exact hnone.symm

private theorem trackSlot_own_op_ne_none {α : Type} (v : α) (x : TrackSlot α) :
    TrackSlot.own v • x ≠ TrackSlot.none := by
  cases x <;> intro h <;> cases h

private theorem uora_unit_right_id {α : Type _} [Iris.UORA α] {x : α} :
    x • Iris.UORA.unit = x :=
  (Iris.ORA.comm (x := x) (y := Iris.UORA.unit)).trans Iris.UORA.unit_left_id

private theorem ora_rcomm {α : Type _} [Iris.ORA α] (a b c : α) :
    (a • b) • c = (a • c) • b := by
  rw [← Iris.ORA.assoc, Iris.ORA.comm (x := b), Iris.ORA.assoc]

private theorem world_le_stripCt_op_fragCt {w : WorldUR} {ct : List Effect}
    (hct : w.2.1.frag.2.ct = .none ∨ w.2.1.frag.2.ct = .own ct) :
    ∃ z : WorldUR, stripCtWorld w • stopTraceWorld (fragCtTrace ct) = w • z := by
  rcases hct with hnone | hown
  · exact ⟨stopTraceWorld (fragCtTrace ct), by rw [stripCtWorld_eq_self hnone]⟩
  · refine ⟨Iris.UORA.unit, ?_⟩
    rw [uora_unit_right_id]
    rcases w with ⟨m, ⟨⟨oa, ⟨f1, f2⟩⟩, g⟩⟩
    dsimp only at hown
    refine Prod.ext uora_unit_right_id (Prod.ext ?_ uora_unit_right_id)
    change Iris.View.mk (oa • (none : Option _))
      ((f1 • Iris.UORA.unit),
       ({ f2 with ct := .none } : EffFrag) • ({ ct := .own ct } : EffFrag)) =
      Iris.View.mk oa (f1, f2)
    congr 1
    · cases oa <;> rfl
    · apply Prod.ext uora_unit_right_id
      apply EffFragCore.ext
      · exact uora_unit_right_id
      · show TrackSlot.own ct = f2.ct
        exact hown.symm
      · exact uora_unit_right_id
      · exact uora_unit_right_id
      · exact uora_unit_right_id
      · exact uora_unit_right_id
      · exact uora_unit_right_id
      · change (f2.erasedLock || false) = f2.erasedLock; simp
      · exact uora_unit_right_id

/-- Combined CT virtual-transport context fragment (`effectsIgnored ∗ syscallTraceIgnored ∗
    ctTraceOwn ct_mach ∗ memCredits deltaMem`). -/
def ctVirtCtxRaw (ct_mach : List Effect) (deltaMem : Nat) : Iris.UPred WorldUR :=
  ownEffFrag { eff := .ignored, sysc := .ignored, ct := .own ct_mach, memCred := .finite deltaMem }

/-- Core validity lemma for virtual-IR `ctTraceOwn` evaluation under an active tracked
    `StopTraceUR` authority (`a.val.2.1 = true`). -/
private theorem ct_virtual_core
    {a : DiscreteVal (((Sum (StopPredCore State) (State → Prop) × Option (Sum Nat (BitVec 64 → Option DataCellUR))) × List State) × (Bool × EffAuthCore RegWidth))}
    (htrack : a.val.2.1 = true)
    (ct0 machPref irPref : List Effect) (deltaMem : Nat)
    (hct_ir : AsmCore.ctTrace? irPref = some irPref)
    (hmem : AsmCore.memAccessBytes irPref = AsmCore.memAccessBytes machPref + deltaMem)
    {n : Nat} {w_auth w_ct w_box : WorldUR}
    (hv : ✓{n} ((w_ct • w_box) • w_auth))
    (hauth : stopTraceWorld (●V a) ≼ₒ{n} w_auth)
    (hct : stopTraceWorld (fragEff
        ({ eff := .ignored, sysc := .ignored, ct := .own (ct0 ++ machPref), memCred := .finite deltaMem } : EffFrag)) ≼ₒ{n} w_ct) :
    ✓{n} (w_box • stopTraceWorld (fragCtTrace (ct0 ++ irPref))) ∧
    w_box.2.1.frag.2.ct = .none := by
  obtain ⟨z_a, hza⟩ := Iris.OrdIncN.ordN_incN hauth
  have hwa : w_auth = stopTraceWorld (●V a) • z_a :=
    Iris.OFE.Discrete.discrete_0 (hza.le (Nat.zero_le n))
  obtain ⟨z_c, hzc⟩ := Iris.OrdIncN.ordN_incN hct
  let f_ct : EffFrag :=
    { eff := .ignored, sysc := .ignored, ct := .own (ct0 ++ machPref), memCred := .finite deltaMem }
  have hwc : w_ct = stopTraceWorld (fragEff f_ct) • z_c :=
    Iris.OFE.Discrete.discrete_0 (hzc.le (Nat.zero_le n))
  have hv_box : ✓{n} w_box :=
    Iris.ORA.validN_op_right (Iris.ORA.validN_op_left hv)
  have hv_st0 : ✓{0} (Iris.ORA.op (●V a : StopTraceUR)
      ((fragEff f_ct • w_box.2.1) • (z_c.2.1 • z_a.2.1))) := by
    have h0 := Iris.ORA.validN_of_le (Nat.zero_le n) hv.2.1
    rw [hwa, hwc] at h0
    change ✓{0} (((fragEff f_ct • z_c.2.1) • w_box.2.1) • ((●V a : StopTraceUR) • z_a.2.1)) at h0
    have hrearr :
        (((fragEff f_ct • z_c.2.1) • w_box.2.1) • ((●V a : StopTraceUR) • z_a.2.1)) =
        ((●V a : StopTraceUR) • ((fragEff f_ct • w_box.2.1) • (z_c.2.1 • z_a.2.1))) := by
      rw [ora_rcomm (fragEff f_ct) z_c.2.1 w_box.2.1]
      rw [Iris.ORA.comm (x := (fragEff f_ct • w_box.2.1) • z_c.2.1)]
      rw [← Iris.ORA.assoc (x := (●V a : StopTraceUR))]
      congr 1
      rw [Iris.ORA.comm (x := z_a.2.1), ← Iris.ORA.assoc]
    rwa [hrearr] at h0
  have hrest_none : ((fragEff f_ct • w_box.2.1) • (z_c.2.1 • z_a.2.1)).auth = none :=
    stopTraceUR_auth_op_none hv_st0
  have hbox_none : w_box.2.1.auth = none := by
    cases hba : w_box.2.1.auth with
    | none => rfl
    | some p =>
      exfalso
      cases hzc_a : z_c.2.1.auth <;> cases hza_a : z_a.2.1.auth <;>
        simp [fragEff, Iris.ORA.op, Iris.View.Op, Iris.optionOp, hba, hzc_a, hza_a] at hrest_none
  have hv_auth_box : ✓{0} (Iris.ORA.op (●V a : StopTraceUR) (fragEff f_ct • w_box.2.1)) := by
    have hassoc : ((●V a : StopTraceUR) • ((fragEff f_ct • w_box.2.1) • (z_c.2.1 • z_a.2.1))) =
        (((●V a : StopTraceUR) • (fragEff f_ct • w_box.2.1)) • (z_c.2.1 • z_a.2.1)) :=
      Iris.ORA.assoc
    exact Iris.ORA.validN_op_left (hassoc ▸ hv_st0)
  have hbox_eq : w_box.2.1 = ◯V w_box.2.1.frag := by
    rcases hb : w_box.2.1 with ⟨ba, bf⟩
    rw [hb] at hbox_none; dsimp only at hbox_none; subst hbox_none; rfl
  have hrel_comb : StopTraceViewRelCore State RegWidth 0 a
      (w_box.2.1.frag.1, f_ct • w_box.2.1.frag.2) := by
    rw [hbox_eq] at hv_auth_box
    have hcomb_eq : (fragEff f_ct • (◯V w_box.2.1.frag : StopTraceUR)) =
        ◯V (w_box.2.1.frag.1, f_ct • w_box.2.1.frag.2) := rfl
    rw [hcomb_eq] at hv_auth_box
    exact (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mp
      hv_auth_box
  have heff_comb : EffFragRelCore a.val.2.2 (f_ct • w_box.2.1.frag.2) := by
    have h4 := hrel_comb.2.2.2
    simp only [htrack, ↓reduceIte] at h4
    exact h4
  obtain ⟨hbox_ct_none, hct_mach_rel⟩ := TrackSlot.op_own_frame_none heff_comb.2.1
  have hct_mach_idem : AsmCore.ctTrace? (ct0 ++ machPref) = some (ct0 ++ machPref) :=
    ctTrace?_idem hct_mach_rel
  have hct0_idem : AsmCore.ctTrace? ct0 = some ct0 := ctTrace?_self_append_left hct_mach_idem
  have hct_ir_full : AsmCore.ctTrace? (ct0 ++ irPref) = some (ct0 ++ irPref) :=
    ctTrace?_append_iff.mpr ⟨ct0, irPref, hct0_idem, hct_ir, rfl⟩
  have hmem_mach : AsmCore.memAccessBytes a.val.2.2.eff = AsmCore.memAccessBytes (ct0 ++ machPref) :=
    (memAccessBytes_of_ctTrace? hct_mach_rel).symm
  have hmem_ir : AsmCore.memAccessBytes (ct0 ++ irPref) =
      AsmCore.memAccessBytes a.val.2.2.eff + deltaMem := by
    rw [memAccessBytes_append_local, hmem, hmem_mach, memAccessBytes_append_local, Nat.add_assoc]
  have hbox_eff := TrackSlot.op_ignored_frame heff_comb.1
  have hbox_sysc := TrackSlot.op_ignored_frame heff_comb.2.2.1
  have hbox_lock : w_box.2.1.frag.2.erasedLock = false := by
    cases hl : w_box.2.1.frag.2.erasedLock with
    | false => rfl
    | true =>
      have his := heff_comb.2.2.2.2.2.2.2.1 (by simp [EffFragCore.op_erasedLock, f_ct, hl])
      have hct_er := his.2.1
      change (TrackSlot.own (ct0 ++ machPref) • w_box.2.1.frag.2.ct) = .none ∨
        (TrackSlot.own (ct0 ++ machPref) • w_box.2.1.frag.2.ct) = .ignored at hct_er
      rw [hbox_ct_none] at hct_er
      rcases hct_er with h1 | h1 <;> cases h1
  refine ⟨⟨?_, ?_, ?_⟩, hbox_ct_none⟩
  · change ✓{n} (w_box.1 • (Iris.UORA.unit : MachineUR))
    rw [uora_unit_right_id]; exact hv_box.1
  · let a_ir : DiscreteVal (((Sum (StopPredCore State) (State → Prop) × Option (Sum Nat (BitVec 64 → Option DataCellUR))) × List State) × (Bool × EffAuthCore RegWidth)) :=
      ⟨(a.val.1, (true, { a.val.2.2 with eff := ct0 ++ irPref }))⟩
    change ✓{n} (w_box.2.1 • fragCtTrace (ct0 ++ irPref))
    rw [hbox_eq]
    have hcomb_ir : ((◯V w_box.2.1.frag : StopTraceUR) • fragCtTrace (ct0 ++ irPref)) =
        ◯V (w_box.2.1.frag.1, w_box.2.1.frag.2 • ({ ct := TrackSlot.own (ct0 ++ irPref) } : EffFrag)) := by
      have hf1 : w_box.2.1.frag.1 • Iris.UORA.unit = w_box.2.1.frag.1 := uora_unit_right_id
      exact congrArg (Iris.View.mk none) (Prod.ext hf1 rfl)
    rw [hcomb_ir]
    refine (Iris.View.frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := n)).mpr ⟨a_ir, ?_⟩
    refine ⟨hrel_comb.1, hrel_comb.2.1, hrel_comb.2.2.1, ?_⟩
    change EffFragRelCore { a.val.2.2 with eff := ct0 ++ irPref }
      (w_box.2.1.frag.2 • { ct := .own (ct0 ++ irPref) })
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show TrackSlot.Rel _ (w_box.2.1.frag.2.eff • TrackSlot.none)
      rcases hbox_eff with he | he <;> (rw [he]; trivial)
    · show TrackSlot.Rel (fun ct => AsmCore.ctTrace? (ct0 ++ irPref) = some ct)
        (w_box.2.1.frag.2.ct • TrackSlot.own (ct0 ++ irPref))
      rw [hbox_ct_none]; exact hct_ir_full
    · show TrackSlot.Rel _ (w_box.2.1.frag.2.sysc • TrackSlot.none)
      rcases hbox_sysc with hs | hs <;> (rw [hs]; trivial)
    · change DfracAgreeOptRel a.val.2.2.dit (w_box.2.1.frag.2.dit • Iris.UORA.unit)
      rw [uora_unit_right_id]
      exact heff_comb.2.2.2.1
    · intro ag hag
      change w_box.2.1.frag.2.memCap • Iris.UORA.unit = some ag at hag
      rw [uora_unit_right_id] at hag
      exact heff_comb.2.2.2.2.1 ag hag
    · have hcr := MemCredit.rel_spend heff_comb.2.2.2.2.2.1
      change MemCredit.Rel (AsmCore.memAccessBytes (ct0 ++ irPref)) a.val.2.2.memCap
        (w_box.2.1.frag.2.memCred • .finite 0)
      rw [hmem_ir, Iris.ORA.comm]
      exact hcr
    · have hsp : (f_ct • w_box.2.1.frag.2).memSpent.val ≤ AsmCore.memAccessBytes a.val.2.2.eff :=
        heff_comb.2.2.2.2.2.2.1
      change w_box.2.1.frag.2.memSpent.val + 0 ≤ AsmCore.memAccessBytes (ct0 ++ irPref)
      change 0 + w_box.2.1.frag.2.memSpent.val ≤ AsmCore.memAccessBytes a.val.2.2.eff at hsp
      rw [hmem_ir]; omega
    · intro hl
      change (w_box.2.1.frag.2.erasedLock || false) = true at hl
      rw [hbox_lock] at hl; cases hl
    · intro ag hag
      change w_box.2.1.frag.2.synced • Iris.UORA.unit = some ag at hag
      rw [uora_unit_right_id] at hag
      exact heff_comb.2.2.2.2.2.2.2.2 ag hag
  · change ✓{n} (w_box.2.2 • (Iris.UORA.unit : GhostUR))
    rw [uora_unit_right_id]; exact hv_box.2.2

private theorem sep_rearr_fwd (P A B C : Iris.UPred WorldUR) :
    iprop((P ∗ A) ∗ (B ∗ C)) ⊢ iprop((P ∗ C) ∗ (A ∗ B)) := by
  refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp))).trans ?_
  exact Iris.BI.sep_assoc.mpr

private theorem sep_rearr_bwd (P A B C : Iris.UPred WorldUR) :
    iprop((P ∗ C) ∗ (A ∗ B)) ⊢ iprop((P ∗ A) ∗ (B ∗ C)) := by
  refine Iris.BI.sep_assoc.mp.trans ?_
  refine (Iris.BI.sep_mono .rfl
    (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp))).trans ?_
  refine Iris.BI.sep_assoc.mpr.trans ?_
  exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm

/-- Factor the 3-way `ExecAtEffRaw` conjunction for any entailment valid under an active
    tracked `StopTraceUR` authority (`a.val.2.1 = true`). -/
private theorem execAtEffRaw_of_trackEff_entails {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {P Q : Iris.UPred WorldUR}
    (hstep : ∀ a : DiscreteVal (((Sum (StopPredCore State) (State → Prop) × Option (Sum Nat (BitVec 64 → Option DataCellUR))) × List State) × (Bool × EffAuthCore RegWidth)),
      a.val.2.1 = true →
      iprop(P ∗ UPred.ownM (stopTraceWorld (●V a))) ⊢
        iprop(Q ∗ UPred.ownM (stopTraceWorld (●V a))))
    (hQ : Q ⊢ ExecAtEffRaw onExit pc) :
    P ⊢ ExecAtEffRaw onExit pc := by
  unfold ExecAtEffRaw ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
      Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
    let a : DiscreteVal (((Sum (StopPredCore State) (State → Prop) × Option (Sum Nat (BitVec 64 → Option DataCellUR))) × List State) × (Bool × EffAuthCore RegWidth)) :=
      DiscreteVal.mk (((Sum.inl box.val, horizon.map Sum.inl), tr), (true, (⟨eff, s.dit, memCap, synced⟩ : EffAuthCore RegWidth)))
    refine (sep_rearr_fwd P _ _ _).trans
      ((Iris.BI.sep_mono (hstep a rfl) .rfl).trans ((sep_rearr_bwd Q _ _ _).trans ?_))
    have hs := hQ.trans Iris.BI.and_elim_l
    unfold ExecAtEffStrictRawCore at hs
    have hs1 := ((((((hs.trans (Iris.BI.forall_elim box)).trans
      (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans
      (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans
      (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
        Iris.BI.forall_intro fun eff =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
      let a : DiscreteVal (((Sum (StopPredCore State) (State → Prop) × Option (Sum Nat (BitVec 64 → Option DataCellUR))) × List State) × (Bool × EffAuthCore RegWidth)) :=
        DiscreteVal.mk (((Sum.inr oomBox.val, some (Sum.inr dmBox.val)), ([] : List State)), (true, (⟨eff, s.dit, memCap, false⟩ : EffAuthCore RegWidth)))
      have hre_in :
          iprop((P ∗ ⌜s.status = .Running ∧ s.pc = pc⌝) ∗
            (StateInterpOom true s ∗
              (UPred.ownM (stopTraceWorld (●V a)) ∗ ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val)))) ⊢
          iprop(((P ∗ ⌜s.status = .Running ∧ s.pc = pc⌝) ∗
            (StateInterpOom true s ∗ UPred.ownM (stopTraceWorld (●V a)))) ∗
            ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val)) :=
        (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
      have hre_out :
          iprop(((Q ∗ ⌜s.status = .Running ∧ s.pc = pc⌝) ∗
            (StateInterpOom true s ∗ UPred.ownM (stopTraceWorld (●V a)))) ∗
            ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val)) ⊢
          iprop((Q ∗ ⌜s.status = .Running ∧ s.pc = pc⌝) ∗
            (StateInterpOom true s ∗
              (UPred.ownM (stopTraceWorld (●V a)) ∗ ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val)))) :=
        Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp)
      refine hre_in.trans ((Iris.BI.sep_mono
        ((sep_rearr_fwd P _ _ _).trans
          ((Iris.BI.sep_mono (hstep a rfl) .rfl).trans (sep_rearr_bwd Q _ _ _))) .rfl).trans (hre_out.trans ?_))
      have hs := hQ.trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l)
      unfold ExecAtEffOomRawCore at hs
      have hs1 := ((((hs.trans (Iris.BI.forall_elim oomBox)).trans
        (Iris.BI.forall_elim dmBox)).trans
        (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
        Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
      let a : DiscreteVal (((Sum (StopPredCore State) (State → Prop) × Option (Sum Nat (BitVec 64 → Option DataCellUR))) × List State) × (Bool × EffAuthCore RegWidth)) :=
        DiscreteVal.mk (((Sum.inl box.val, horizon.map Sum.inl), tr), (true, (⟨eff, s.dit, memCap, false⟩ : EffAuthCore RegWidth)))
      refine (sep_rearr_fwd P _ _ _).trans
        ((Iris.BI.sep_mono (hstep a rfl) .rfl).trans ((sep_rearr_bwd Q _ _ _).trans ?_))
      have hs := hQ.trans (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r)
      unfold ExecAtEffOomPartialRawCore at hs
      have hs1 := (((((hs.trans (Iris.BI.forall_elim box)).trans
        (Iris.BI.forall_elim horizon)).trans (Iris.BI.forall_elim tr)).trans
        (Iris.BI.forall_elim eff)).trans (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      exact (Iris.BI.sep_mono (Iris.BI.wand_elim hs1) .rfl).trans (Iris.BI.wand_elim .rfl)

/-- Generic virtual-CT transformation under `ExecAtEffRaw`: given any `Q1 → Q2` rule that holds
    for every `w_box` with `w_box.2.1.frag.2.ct = .none` and valid `w_box • fragCt (ct0 ++ irPref)`,
    lifts `Q1` to `Q2` inside `ExecAtEffRaw`. -/
private theorem execAtEffRaw_ct_virtual_gen
    {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    (ct0 machPref irPref : List Effect) (deltaMem : Nat)
    (hct_ir : AsmCore.ctTrace? irPref = some irPref)
    (hmem : AsmCore.memAccessBytes irPref = AsmCore.memAccessBytes machPref + deltaMem)
    {Q1 Q2 R : Iris.UPred WorldUR}
    (hBox : ∀ (n : Nat) (w_box : WorldUR) (hv_b : ✓{n} w_box),
      ✓{n} (w_box • stopTraceWorld (fragCtTrace (ct0 ++ irPref))) →
      w_box.2.1.frag.2.ct = .none →
      Q1 n ⟨w_box, hv_b⟩ → Q2 n ⟨w_box, hv_b⟩)
    (hCont : iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ Q2 ∗ R) ⊢ ExecAtEffRaw onExit pc) :
    iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ Q1 ∗ R) ⊢ ExecAtEffRaw onExit pc := by
  refine execAtEffRaw_of_trackEff_entails (fun a htrack => ?_) hCont
  intro n x ⟨w_p, w_a, hord_x, ⟨w_ct, w_qr, hord_p, hct, ⟨w_q, w_r, hord_qr, hq, hr⟩⟩, ha⟩
  have hv_pa : ✓{n} (w_p • w_a) := Iris.ORA.validN_of_ordN hord_x x.property
  have hv_p : ✓{n} w_p := Iris.ORA.validN_op_left hv_pa
  have hv_ctqr : ✓{n} (w_ct • w_qr) := Iris.ORA.validN_of_ordN hord_p hv_p
  have hv_qr : ✓{n} w_qr := Iris.ORA.validN_op_right hv_ctqr
  have hv_q : ✓{n} w_q := Iris.ORA.validN_op_left (Iris.ORA.validN_of_ordN hord_qr hv_qr)
  have hord_cqa : ((w_ct • w_q) • w_a) ≼ₒ{n} x.val := by
    obtain ⟨z1, hz1⟩ := Iris.OrdIncN.ordN_incN hord_qr
    obtain ⟨z2, hz2⟩ := Iris.OrdIncN.ordN_incN hord_p
    obtain ⟨z3, hz3⟩ := Iris.OrdIncN.ordN_incN hord_x
    have e1 : w_qr = (w_q • w_r) • z1 := Iris.OFE.Discrete.discrete_0 (hz1.le (Nat.zero_le n))
    have e2 : w_p = (w_ct • w_qr) • z2 := Iris.OFE.Discrete.discrete_0 (hz2.le (Nat.zero_le n))
    have e3 : x.val = (w_p • w_a) • z3 := Iris.OFE.Discrete.discrete_0 (hz3.le (Nat.zero_le n))
    refine Iris.IncOrd.incN_ordN ⟨((w_r • z1) • z2) • z3, Iris.OFE.Dist.of_eq ?_⟩
    rw [e3, e2, e1]
    have h1 : w_ct • ((w_q • w_r) • z1) = (w_ct • w_q) • (w_r • z1) := by
      rw [Iris.ORA.assoc, Iris.ORA.assoc, ← Iris.ORA.assoc (x := w_ct • w_q)]
    rw [h1, ← Iris.ORA.assoc (x := w_ct • w_q), ora_rcomm (w_ct • w_q) ((w_r • z1) • z2) w_a,
      ← Iris.ORA.assoc (x := (w_ct • w_q) • w_a)]
  have hv_cqa : ✓{n} ((w_ct • w_q) • w_a) := Iris.ORA.validN_of_ordN hord_cqa x.property
  obtain ⟨hv_ir, hct_none⟩ := ct_virtual_core htrack ct0 machPref irPref deltaMem hct_ir hmem
    hv_cqa ha hct
  exact ⟨w_p, w_a, hord_x,
    ⟨w_ct, w_qr, hord_p, hct, ⟨w_q, w_r, hord_qr, hBox n w_q hv_q hv_ir hct_none hq, hr⟩⟩, ha⟩

/-- Peel any `StripCtInvRaw` assertion `A` out of `ownCtTrace (ct0 ++ irPref) -∗ (A ∗ B)`
    under `ExecAtEffRaw`. -/
theorem execAtEffRaw_ct_virtual_peel
    {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    (ct0 machPref irPref : List Effect) (deltaMem : Nat)
    (hct_ir : AsmCore.ctTrace? irPref = some irPref)
    (hmem : AsmCore.memAccessBytes irPref = AsmCore.memAccessBytes machPref + deltaMem)
    {A B R : Iris.UPred WorldUR} (hA : StripCtInvRaw A)
    (hCont : iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗
      (A ∗ (ownCtTrace (ct0 ++ irPref) -∗ B)) ∗ R) ⊢ ExecAtEffRaw onExit pc) :
    iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗
      (ownCtTrace (ct0 ++ irPref) -∗ (A ∗ B)) ∗ R) ⊢ ExecAtEffRaw onExit pc := by
  refine execAtEffRaw_ct_virtual_gen ct0 machPref irPref deltaMem hct_ir hmem (fun n w hv_w hv_ir hct_none hwand => ?_) hCont
  have hab : iprop(A ∗ B) n ⟨w • stopTraceWorld (fragCtTrace (ct0 ++ irPref)), hv_ir⟩ :=
    hwand n (stopTraceWorld (fragCtTrace (ct0 ++ irPref))) (Nat.le_refl n) hv_ir
      (Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _))
  rcases hab with ⟨w1, w2, hord, ha1, hb2⟩
  have hv12 : ✓{n} (w1 • w2) := Iris.ORA.validN_of_ordN hord hv_ir
  have hv1 : ✓{n} w1 := Iris.ORA.validN_op_left hv12
  have hv2 : ✓{n} w2 := Iris.ORA.validN_op_right hv12
  obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hord
  have heq : w • stopTraceWorld (fragCtTrace (ct0 ++ irPref)) = (w1 • w2) • z :=
    Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
  have hct_eq : (w1.2.1.frag.2.ct • w2.2.1.frag.2.ct) • z.2.1.frag.2.ct =
      TrackSlot.own (ct0 ++ irPref) := by
    have := congrArg (fun u : WorldUR => u.2.1.frag.2.ct) heq
    change w.2.1.frag.2.ct • TrackSlot.own (ct0 ++ irPref) =
      (w1.2.1.frag.2.ct • w2.2.1.frag.2.ct) • z.2.1.frag.2.ct at this
    rw [hct_none] at this
    exact this.symm
  have hw2_ct : w2.2.1.frag.2.ct = .none ∨ w2.2.1.frag.2.ct = .own (ct0 ++ irPref) := by
    rcases trackSlot_op_eq_own hct_eq with ⟨h12, _⟩ | ⟨h12, _⟩
    · rcases trackSlot_op_eq_own h12 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact .inl h2
      · exact .inr h2
    · cases h1 : w1.2.1.frag.2.ct <;> cases h2 : w2.2.1.frag.2.ct <;>
        rw [h1, h2] at h12 <;> first | exact .inl rfl | cases h12
  have hstrip_w : stripCtWorld w = w := stripCtWorld_eq_self hct_none
  have hstrip_frag : stripCtWorld (stopTraceWorld (fragCtTrace (ct0 ++ irPref))) = Iris.UORA.unit := rfl
  refine ⟨stripCtWorld w1, stripCtWorld w2, ?_, hA n w1 hv1 ha1, ?_⟩
  · refine Iris.IncOrd.incN_ordN ⟨stripCtWorld z, Iris.OFE.Dist.of_eq ?_⟩
    have h1 := congrArg stripCtWorld heq
    rw [stripCtWorld_op, hstrip_w, hstrip_frag, uora_unit_right_id,
      stripCtWorld_op, stripCtWorld_op] at h1
    exact h1
  · intro m w' hmn hv' hct'
    obtain ⟨zc, hzc⟩ := Iris.OrdIncN.ordN_incN hct'
    have hw'eq : w' = stopTraceWorld (fragCtTrace (ct0 ++ irPref)) • zc :=
      Iris.OFE.Discrete.discrete_0 (hzc.le (Nat.zero_le m))
    obtain ⟨zw, hzw⟩ := world_le_stripCt_op_fragCt hw2_ct
    have hord2 : w2 ≼ₒ{m} (stripCtWorld w2 • w') := by
      refine Iris.IncOrd.incN_ordN ⟨zw • zc, Iris.OFE.Dist.of_eq ?_⟩
      rw [hw'eq, Iris.ORA.assoc, hzw, ← Iris.ORA.assoc]
    exact Iris.UPred.mono B hb2 hord2 hmn

/-- Step a virtual-IR `arm64EmitLeakTraced` continuation (`∃ ct, ctTraceOwn ct ∗
    (ctTraceOwn (ct ++ effs) -∗ K)`) under `ExecAtEffRaw`. -/
theorem execAtEffRaw_ct_virtual_step_ct
    {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    (ct0 machPref irPref effs : List Effect) (deltaMem : Nat)
    (hct_ir : AsmCore.ctTrace? irPref = some irPref)
    (hmem : AsmCore.memAccessBytes irPref = AsmCore.memAccessBytes machPref + deltaMem)
    {K R : Iris.UPred WorldUR}
    (hCont : iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗
      (ownCtTrace (ct0 ++ (irPref ++ effs)) -∗ K) ∗ R) ⊢ ExecAtEffRaw onExit pc) :
    iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗
      (ownCtTrace (ct0 ++ irPref) -∗
        (∃ ct : List Effect, ownCtTrace ct ∗ (ownCtTrace (ct ++ effs) -∗ K))) ∗ R) ⊢
      ExecAtEffRaw onExit pc := by
  refine execAtEffRaw_ct_virtual_gen ct0 machPref irPref deltaMem hct_ir hmem (fun n w hv_w hv_ir hct_none hwand => ?_) hCont
  have hex := hwand n (stopTraceWorld (fragCtTrace (ct0 ++ irPref))) (Nat.le_refl n) hv_ir
    (Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _))
  rcases hex with ⟨_, ⟨ct, rfl⟩, ⟨w1, w2, hord, hct1, hw2⟩⟩
  obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hord
  have heq : w • stopTraceWorld (fragCtTrace (ct0 ++ irPref)) = (w1 • w2) • z :=
    Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
  obtain ⟨z1, hz1⟩ := Iris.OrdIncN.ordN_incN hct1
  have hw1eq : w1 = stopTraceWorld (fragCtTrace ct) • z1 :=
    Iris.OFE.Discrete.discrete_0 (hz1.le (Nat.zero_le n))
  have hct_eq : ((TrackSlot.own ct • z1.2.1.frag.2.ct) • w2.2.1.frag.2.ct) • z.2.1.frag.2.ct =
      TrackSlot.own (ct0 ++ irPref) := by
    have := congrArg (fun u : WorldUR => u.2.1.frag.2.ct) heq
    rw [hw1eq] at this
    change w.2.1.frag.2.ct • TrackSlot.own (ct0 ++ irPref) =
      ((TrackSlot.own ct • z1.2.1.frag.2.ct) • w2.2.1.frag.2.ct) • z.2.1.frag.2.ct at this
    rw [hct_none] at this
    exact this.symm
  rcases trackSlot_op_eq_own hct_eq with ⟨h12, _⟩ | ⟨h12, _⟩
  · rcases trackSlot_op_eq_own h12 with ⟨h1, hw2_ct_none⟩ | ⟨h1, _⟩
    · rcases trackSlot_op_eq_own h1 with ⟨hct_eq', _⟩ | ⟨hbad, _⟩
      · injection hct_eq' with hct_val
        have hstrip_w : stripCtWorld w = w := stripCtWorld_eq_self hct_none
        have hstrip_w2 : stripCtWorld w2 = w2 := stripCtWorld_eq_self hw2_ct_none
        have hord_w2 : w2 ≼ₒ{n} w := by
          refine Iris.IncOrd.incN_ordN ⟨stripCtWorld w1 • stripCtWorld z, Iris.OFE.Dist.of_eq ?_⟩
          have h1 := congrArg stripCtWorld heq
          have hsf : stripCtWorld (stopTraceWorld (fragCtTrace (ct0 ++ irPref))) = Iris.UORA.unit := rfl
          rw [stripCtWorld_op, hstrip_w, hsf, uora_unit_right_id,
            stripCtWorld_op, stripCtWorld_op, hstrip_w2] at h1
          rw [h1, Iris.ORA.comm (x := stripCtWorld w1), ← Iris.ORA.assoc]
        rw [hct_val, List.append_assoc] at hw2
        exact Iris.UPred.mono _ hw2 hord_w2 (Nat.le_refl n)
      · cases hbad
    · exact False.elim (trackSlot_own_op_ne_none _ _ h1)
  · exact False.elim (trackSlot_own_op_ne_none _ _ (by rwa [← Iris.ORA.assoc] at h12))

/-- Extract `Q irPref` (for ANY arbitrary `Q : List Effect → UPred WorldUR`) out of
    `ownCtTrace (ct0 ++ irPref) -∗ (∃ d, ownCtTrace (ct0 ++ d) ∗ Q d)` under `ExecAtEffRaw`. -/
theorem execAtEffRaw_ct_virtual_extract
    {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    (ct0 machPref irPref : List Effect) (deltaMem : Nat)
    (hct_ir : AsmCore.ctTrace? irPref = some irPref)
    (hmem : AsmCore.memAccessBytes irPref = AsmCore.memAccessBytes machPref + deltaMem)
    {Q : List Effect → Iris.UPred WorldUR} {R : Iris.UPred WorldUR}
    (hCont : iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ Q irPref ∗ R) ⊢ ExecAtEffRaw onExit pc) :
    iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗
      (ownCtTrace (ct0 ++ irPref) -∗ (∃ d : List Effect, ownCtTrace (ct0 ++ d) ∗ Q d)) ∗ R) ⊢
      ExecAtEffRaw onExit pc := by
  refine execAtEffRaw_ct_virtual_gen ct0 machPref irPref deltaMem hct_ir hmem (fun n w hv_w hv_ir hct_none hwand => ?_) hCont
  have hex := hwand n (stopTraceWorld (fragCtTrace (ct0 ++ irPref))) (Nat.le_refl n) hv_ir
    (Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _))
  rcases hex with ⟨_, ⟨d, rfl⟩, ⟨w1, w2, hord, hct1, hq2⟩⟩
  obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hord
  have heq : w • stopTraceWorld (fragCtTrace (ct0 ++ irPref)) = (w1 • w2) • z :=
    Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))
  obtain ⟨z1, hz1⟩ := Iris.OrdIncN.ordN_incN hct1
  have hw1eq : w1 = stopTraceWorld (fragCtTrace (ct0 ++ d)) • z1 :=
    Iris.OFE.Discrete.discrete_0 (hz1.le (Nat.zero_le n))
  have hct_eq : ((TrackSlot.own (ct0 ++ d) • z1.2.1.frag.2.ct) • w2.2.1.frag.2.ct) • z.2.1.frag.2.ct =
      TrackSlot.own (ct0 ++ irPref) := by
    have := congrArg (fun u : WorldUR => u.2.1.frag.2.ct) heq
    rw [hw1eq] at this
    change w.2.1.frag.2.ct • TrackSlot.own (ct0 ++ irPref) =
      ((TrackSlot.own (ct0 ++ d) • z1.2.1.frag.2.ct) • w2.2.1.frag.2.ct) • z.2.1.frag.2.ct at this
    rw [hct_none] at this
    exact this.symm
  rcases trackSlot_op_eq_own hct_eq with ⟨h12, _⟩ | ⟨h12, _⟩
  · rcases trackSlot_op_eq_own h12 with ⟨h1, hw2_ct_none⟩ | ⟨h1, _⟩
    · rcases trackSlot_op_eq_own h1 with ⟨hct_eq', _⟩ | ⟨hbad, _⟩
      · injection hct_eq' with hlist
        have hd_eq : d = irPref := List.append_cancel_left hlist
        subst hd_eq
        have hstrip_w : stripCtWorld w = w := stripCtWorld_eq_self hct_none
        have hstrip_w2 : stripCtWorld w2 = w2 := stripCtWorld_eq_self hw2_ct_none
        have hord_w2 : w2 ≼ₒ{n} w := by
          refine Iris.IncOrd.incN_ordN ⟨stripCtWorld w1 • stripCtWorld z, Iris.OFE.Dist.of_eq ?_⟩
          have h1 := congrArg stripCtWorld heq
          have hsf : stripCtWorld (stopTraceWorld (fragCtTrace (ct0 ++ d))) = Iris.UORA.unit := rfl
          rw [stripCtWorld_op, hstrip_w, hsf, uora_unit_right_id,
            stripCtWorld_op, stripCtWorld_op, hstrip_w2] at h1
          rw [h1, Iris.ORA.comm (x := stripCtWorld w1), ← Iris.ORA.assoc]
        exact Iris.UPred.mono (Q d) hq2 hord_w2 (Nat.le_refl n)
      · cases hbad
    · exact False.elim (trackSlot_own_op_ne_none _ _ h1)
  · exact False.elim (trackSlot_own_op_ne_none _ _ (by rwa [← Iris.ORA.assoc] at h12))

/-- Distribute `ownCtTrace (ct0 ++ irPref) -∗ (A ∨ B)` into two branches under `ExecAtEffRaw`. -/
theorem execAtEffRaw_ct_virtual_or
    {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    (ct0 machPref irPref : List Effect) (deltaMem : Nat)
    (hct_ir : AsmCore.ctTrace? irPref = some irPref)
    (hmem : AsmCore.memAccessBytes irPref = AsmCore.memAccessBytes machPref + deltaMem)
    {A B R : Iris.UPred WorldUR}
    (hA : iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ (ownCtTrace (ct0 ++ irPref) -∗ A) ∗ R) ⊢ ExecAtEffRaw onExit pc)
    (hB : iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ (ownCtTrace (ct0 ++ irPref) -∗ B) ∗ R) ⊢ ExecAtEffRaw onExit pc) :
    iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗
      (ownCtTrace (ct0 ++ irPref) -∗ (A ∨ B)) ∗ R) ⊢ ExecAtEffRaw onExit pc := by
  refine execAtEffRaw_ct_virtual_gen ct0 machPref irPref deltaMem hct_ir hmem
    (Q2 := iprop((ownCtTrace (ct0 ++ irPref) -∗ A) ∨ (ownCtTrace (ct0 ++ irPref) -∗ B)))
    (fun n w hv_w hv_ir _ hwand => ?_) ?_
  · have hor := hwand n (stopTraceWorld (fragCtTrace (ct0 ++ irPref))) (Nat.le_refl n) hv_ir
      (Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _))
    rcases hor with ha | hb
    · refine .inl fun m w' hmn hv' hct' => ?_
      obtain ⟨zc, hzc⟩ := Iris.OrdIncN.ordN_incN hct'
      have hw'eq : w' = stopTraceWorld (fragCtTrace (ct0 ++ irPref)) • zc :=
        Iris.OFE.Discrete.discrete_0 (hzc.le (Nat.zero_le m))
      have hord : (w • stopTraceWorld (fragCtTrace (ct0 ++ irPref))) ≼ₒ{m} (w • w') := by
        refine Iris.IncOrd.incN_ordN ⟨zc, Iris.OFE.Dist.of_eq ?_⟩
        rw [hw'eq, Iris.ORA.assoc]
      exact Iris.UPred.mono A ha hord hmn
    · refine .inr fun m w' hmn hv' hct' => ?_
      obtain ⟨zc, hzc⟩ := Iris.OrdIncN.ordN_incN hct'
      have hw'eq : w' = stopTraceWorld (fragCtTrace (ct0 ++ irPref)) • zc :=
        Iris.OFE.Discrete.discrete_0 (hzc.le (Nat.zero_le m))
      have hord : (w • stopTraceWorld (fragCtTrace (ct0 ++ irPref))) ≼ₒ{m} (w • w') := by
        refine Iris.IncOrd.incN_ordN ⟨zc, Iris.OFE.Dist.of_eq ?_⟩
        rw [hw'eq, Iris.ORA.assoc]
      exact Iris.UPred.mono B hb hord hmn
  · have hswap : ∀ (U : Iris.UPred WorldUR),
        iprop(U ∗ (ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ R)) ⊢
          iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ U ∗ R) := fun U =>
      Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm))
    have hswap' : ∀ (U : Iris.UPred WorldUR),
        iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ U ∗ R) ⊢
          iprop(U ∗ (ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ R)) := fun U =>
      (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans (Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_symm)
    exact (hswap' _).trans (Iris.BI.wand_elim
      (Iris.BI.or_elim (Iris.BI.wand_intro ((hswap _).trans hA))
        (Iris.BI.wand_intro ((hswap _).trans hB))))

/-- Pull an existential quantifier out of `ownCtTrace (ct0 ++ irPref) -∗ (∃ x, Φ x)` under `ExecAtEffRaw`. -/
theorem execAtEffRaw_ct_virtual_exists {α : Sort _}
    {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    (ct0 machPref irPref : List Effect) (deltaMem : Nat)
    (hct_ir : AsmCore.ctTrace? irPref = some irPref)
    (hmem : AsmCore.memAccessBytes irPref = AsmCore.memAccessBytes machPref + deltaMem)
    {Φ : α → Iris.UPred WorldUR} {R : Iris.UPred WorldUR}
    (hCont : ∀ x : α,
      iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ (ownCtTrace (ct0 ++ irPref) -∗ Φ x) ∗ R) ⊢
        ExecAtEffRaw onExit pc) :
    iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗
      (ownCtTrace (ct0 ++ irPref) -∗ (Iris.BI.BIBase.exists Φ)) ∗ R) ⊢ ExecAtEffRaw onExit pc := by
  refine execAtEffRaw_ct_virtual_gen ct0 machPref irPref deltaMem hct_ir hmem
    (Q2 := Iris.BI.BIBase.exists (fun x => iprop(ownCtTrace (ct0 ++ irPref) -∗ Φ x)))
    (fun n w hv_w hv_ir _ hwand => ?_) ?_
  · have hex := hwand n (stopTraceWorld (fragCtTrace (ct0 ++ irPref))) (Nat.le_refl n) hv_ir
      (Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _))
    rcases hex with ⟨_, ⟨x, rfl⟩, hx⟩
    refine ⟨_, ⟨x, rfl⟩, fun m w' hmn hv' hct' => ?_⟩
    obtain ⟨zc, hzc⟩ := Iris.OrdIncN.ordN_incN hct'
    have hw'eq : w' = stopTraceWorld (fragCtTrace (ct0 ++ irPref)) • zc :=
      Iris.OFE.Discrete.discrete_0 (hzc.le (Nat.zero_le m))
    have hord : (w • stopTraceWorld (fragCtTrace (ct0 ++ irPref))) ≼ₒ{m} (w • w') := by
      refine Iris.IncOrd.incN_ordN ⟨zc, Iris.OFE.Dist.of_eq ?_⟩
      rw [hw'eq, Iris.ORA.assoc]
    exact Iris.UPred.mono (Φ x) hx hord hmn
  · have hswap : ∀ (U : Iris.UPred WorldUR),
        iprop(U ∗ (ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ R)) ⊢
          iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ U ∗ R) := fun U =>
      Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm))
    have hswap' : ∀ (U : Iris.UPred WorldUR),
        iprop(ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ U ∗ R) ⊢
          iprop(U ∗ (ctVirtCtxRaw (ct0 ++ machPref) deltaMem ∗ R)) := fun U =>
      (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans (Iris.BI.sep_assoc.mpr.trans Iris.BI.sep_symm)
    exact (hswap' _).trans (Iris.BI.wand_elim
      (Iris.BI.exists_elim fun x => Iris.BI.wand_intro ((hswap _).trans (hCont x))))

/-! ## 6. Concrete Semantic CT Model Evaluation (For Negative Non-Vacuity Proofs) -/

def ctModelZeroBytes : List (BitVec 8) := List.replicate 8 0#8

def ctModelFragTwoSlots : MachineFrag :=
  fragPtsTo 0x10000#64 (.own 1) ctModelZeroBytes •
  fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes

def ctModelEffFrag (ct : List Effect) : EffFrag :=
  { ct := .own ct, dit := some (.discard, Iris.toAgree ⟨true⟩), memCred := .unbounded }

def ctModelWorld (f : MachineFrag) (ct : List Effect) : WorldUR :=
  (◯V f, (fragEff (ctModelEffFrag ct), Iris.UORA.unit))

theorem ctModelEffFrag_valid0 {ct : List Effect}
    (hct : AsmCore.ctTrace? ct = some ct) :
    ✓{0} (fragEff (ctModelEffFrag ct) : StopTraceUR) := by
  let a : DiscreteVal (((Sum (StopPredCore State) (State → Prop) × Option (Sum Nat (BitVec 64 → Option DataCellUR))) × List State) × (Bool × EffAuthCore RegWidth)) :=
    ⟨(((Sum.inl (fun _ _ => False), none), []), (true, (⟨ct, true, none, false⟩ : EffAuthCore RegWidth)))⟩
  refine (Iris.View.frag_validN_iff (R := StopTraceViewRelCore State RegWidth) (n := 0)).mpr ⟨a, ?_⟩
  refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h), ?_⟩
  change EffFragRelCore ⟨ct, true, none, false⟩ (ctModelEffFrag ct)
  refine ⟨trivial, hct, trivial, ⟨Iris.DFrac.valid_discard, rfl⟩, (fun _ h => by cases h),
    trivial, Nat.zero_le _, (fun h => by cases h), (fun _ h => by cases h)⟩

theorem ctModelFragEmpty_valid0 : ✓{0} (◯V ({} : MachineFrag) : MachineUR) :=
  Iris.UORA.unit_valid.validN

theorem ctModelFragTwoSlots_valid0 : ✓{0} (◯V ctModelFragTwoSlots : MachineUR) := by
  let m2 : Memory := Mem.ofFn (fun _ => 0#8) (fun a => if a.toNat < 0x20000 then some Perm.rw else none)
  let s2 : State := { arm64LinuxCpuView.initState with mem := m2 }
  have hperm2 : ∀ a : BitVec 64, s2.mem.perm a = if a.toNat < 0x20000 then some Perm.rw else none := by
    intro a
    by_cases hlt : a.toNat < 0x20000 <;> simp [s2, m2, Mem.ofFn, Mem.perm, hlt]
  have hread2 : ∀ a : BitVec 64, s2.mem.read8 a = 0#8 := fun _ => rfl
  have hnlf2 : ∀ a : BitVec 64, s2.mem.isLazyFree a = false := by
    intro a
    by_cases hlt : a.toNat < 0x20000 <;>
      simp [s2, m2, Mem.ofFn, Mem.isLazyFree, VmMeta.defaultMeta, hlt]
  have hva_bound : 0x20000 ≤ arm64LinuxCpuView.vaCfg.vaLimit := by decide
  refine (Iris.View.frag_validN_iff (R := MachineViewRelCore arm64LinuxCpuView) (n := 0)).mpr
    ⟨⟨(s2, false)⟩, ?_, arm64LinuxCpuView.initState_sig, rfl, ?_⟩
  · intro a hm
    change (s2.mem.perm a).mapped = true at hm
    rw [hperm2] at hm
    by_cases hlt : a.toNat < 0x20000
    · omega
    · simp [hlt] at hm
  · change MachineRelPropCore arm64LinuxCpuView s2 ctModelFragTwoSlots
    rw [machineRelPropCore_iff_linux]
    refine ⟨trivial, trivial, (fun _ h => by cases h),
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩, ?_⟩
    refine ⟨?_, (fun _ _ h => by cases h), (fun _ _ h => by cases h), trivial, Nat.zero_le _,
      (fun _ _ h => by cases h), Nat.zero_le _, trivial, trivial, trivial, trivial, vaSlotsRel_unit _,
      trivial, trivial, trivial, trivial, (fun _ h => by cases h)⟩
    intro a c hc
    have h8 : ctModelZeroBytes.length = 8 := rfl
    have hle : 8 ≤ 2 ^ 64 := by decide
    change (fragPtsTo 0x10000#64 (.own 1) ctModelZeroBytes).dataMem a •
      (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes).dataMem a = some c at hc
    by_cases h1 : (a - 0x10000#64).toNat < 8
    · have h2 : ¬ (a - 0x10008#64).toNat < 8 := by bv_omega
      have ha_lt : a.toNat < 0x20000 := by bv_omega
      have hf1 : (fragPtsTo 0x10000#64 (.own 1) ctModelZeroBytes).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk 0#8))) := by
        simp only [fragPtsTo, ctModelZeroBytes, List.length_replicate, hle, h1, ↓reduceIte, ↓reduceDIte, List.getElem_replicate]
      have hf2 : (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes).dataMem a = none := by
        simp only [fragPtsTo, h8, hle, h2, ↓reduceIte, ↓reduceDIte]
      rw [hf1, hf2] at hc; injection hc with hceq; subst hceq
      refine ⟨Iris.DFrac.valid_own_one, 0#8, rfl, hnlf2 a, (hread2 a).symm, ?_⟩
      change s2.mem.perm a = some Perm.rw
      rw [hperm2]; simp [ha_lt]
    · by_cases h2 : (a - 0x10008#64).toNat < 8
      · have ha_lt : a.toNat < 0x20000 := by bv_omega
        have hf1 : (fragPtsTo 0x10000#64 (.own 1) ctModelZeroBytes).dataMem a = none := by
          simp only [fragPtsTo, h8, hle, h1, ↓reduceIte, ↓reduceDIte]
        have hf2 : (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes).dataMem a =
            some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk 0#8))) := by
          simp only [fragPtsTo, ctModelZeroBytes, List.length_replicate, hle, h2, ↓reduceIte, ↓reduceDIte, List.getElem_replicate]
        rw [hf1, hf2] at hc; injection hc with hceq; subst hceq
        refine ⟨Iris.DFrac.valid_own_one, 0#8, rfl, hnlf2 a, (hread2 a).symm, ?_⟩
        change s2.mem.perm a = some Perm.rw
        rw [hperm2]; simp [ha_lt]
      · have hf1 : (fragPtsTo 0x10000#64 (.own 1) ctModelZeroBytes).dataMem a = none := by
          simp only [fragPtsTo, h8, hle, h1, ↓reduceIte, ↓reduceDIte]
        have hf2 : (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes).dataMem a = none := by
          simp only [fragPtsTo, h8, hle, h2, ↓reduceIte, ↓reduceDIte]
        rw [hf1, hf2] at hc; cases hc

/-- Concrete semantic satisfaction at step-index `0` in a clean CT world with either empty
    memory (`useTwoSlots = false`) or two disjoint 8-byte slots at `0x10000#64` and `0x10008#64`
    (`useTwoSlots = true`), owning `ctTraceOwn ct ∗ ditOwn .discarded true ∗ memCreditsUnbounded`. -/
def CtModelHoldsRaw (useTwoSlots : Bool) (ct : List Effect) (P : Iris.UPred WorldUR) : Prop :=
  ∃ hct : AsmCore.ctTrace? ct = some ct,
    let f := if useTwoSlots then ctModelFragTwoSlots else ({} : MachineFrag)
    have hvf : ✓{0} (◯V f : MachineUR) := by
      cases useTwoSlots
      · exact ctModelFragEmpty_valid0
      · exact ctModelFragTwoSlots_valid0
    P 0 ⟨ctModelWorld f ct, ⟨hvf, ctModelEffFrag_valid0 hct, Iris.UORA.unit_valid.validN⟩⟩

theorem ctModelHoldsRaw_mono {u : Bool} {ct : List Effect} {P Q : Iris.UPred WorldUR}
    (himp : P ⊢ Q) (h : CtModelHoldsRaw u ct P) : CtModelHoldsRaw u ct Q := by
  obtain ⟨hct, hp⟩ := h
  exact ⟨hct, himp 0 _ hp⟩

theorem ctModelHoldsRaw_of_entails_empty {ct : List Effect} {P : Iris.UPred WorldUR}
    (hct : AsmCore.ctTrace? ct = some ct)
    (hent : iprop(ownCtTrace ct ∗ ownDit .discard true ∗ ownMemCreditsUnbounded) ⊢ P) :
    CtModelHoldsRaw false ct P := by
  refine ⟨hct, hent 0 _ ?_⟩
  refine ⟨stopTraceWorld (fragCtTrace ct),
    stopTraceWorld (fragDit .discard true • fragMemCreditsUnbounded), ?_,
    Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _),
    ⟨stopTraceWorld (fragDit .discard true), stopTraceWorld fragMemCreditsUnbounded,
      Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _),
      Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _),
      Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _)⟩⟩
  refine Iris.IncOrd.incN_ordN ⟨Iris.UORA.unit, Iris.OFE.Dist.of_eq ?_⟩
  show ctModelWorld ({} : MachineFrag) ct =
    (stopTraceWorld (fragCtTrace ct) • stopTraceWorld (fragDit .discard true • fragMemCreditsUnbounded)) •
    (Iris.UORA.unit : WorldUR)
  rw [uora_unit_right_id]
  rfl

theorem ctModelHoldsRaw_of_entails_twoSlots {ct : List Effect} {P : Iris.UPred WorldUR}
    (hct : AsmCore.ctTrace? ct = some ct)
    (hent : iprop(ownFrag (fragPtsTo 0x10000#64 (.own 1) ctModelZeroBytes) ∗
      ownFrag (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes) ∗
      ownCtTrace ct ∗ ownDit .discard true ∗ ownMemCreditsUnbounded) ⊢ P) :
    CtModelHoldsRaw true ct P := by
  refine ⟨hct, hent 0 _ ?_⟩
  refine ⟨machineFragWorld (fragPtsTo 0x10000#64 (.own 1) ctModelZeroBytes),
    (◯V (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes),
      (fragEff (ctModelEffFrag ct), Iris.UORA.unit)), ?_,
    Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _),
    ⟨machineFragWorld (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes),
      stopTraceWorld (fragEff (ctModelEffFrag ct)), ?_,
      Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _),
      ⟨stopTraceWorld (fragCtTrace ct),
        stopTraceWorld (fragDit .discard true • fragMemCreditsUnbounded), ?_,
        Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _),
        ⟨stopTraceWorld (fragDit .discard true), stopTraceWorld fragMemCreditsUnbounded,
          Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _),
          Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _),
          Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _)⟩⟩⟩⟩
  · refine Iris.IncOrd.incN_ordN ⟨Iris.UORA.unit, Iris.OFE.Dist.of_eq ?_⟩
    show ctModelWorld ctModelFragTwoSlots ct =
      (machineFragWorld (fragPtsTo 0x10000#64 (.own 1) ctModelZeroBytes) •
        (◯V (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes),
          (fragEff (ctModelEffFrag ct), Iris.UORA.unit))) • (Iris.UORA.unit : WorldUR)
    rw [uora_unit_right_id]
    refine Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id.symm rfl)
  · refine Iris.IncOrd.incN_ordN ⟨Iris.UORA.unit, Iris.OFE.Dist.of_eq ?_⟩
    show (◯V (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes),
      (fragEff (ctModelEffFrag ct), Iris.UORA.unit)) =
      (machineFragWorld (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes) •
        stopTraceWorld (fragEff (ctModelEffFrag ct))) • (Iris.UORA.unit : WorldUR)
    rw [uora_unit_right_id]
    refine Prod.ext uora_unit_right_id.symm (Prod.ext Iris.UORA.unit_left_id.symm rfl)
  · refine Iris.IncOrd.incN_ordN ⟨Iris.UORA.unit, Iris.OFE.Dist.of_eq ?_⟩
    show stopTraceWorld (fragEff (ctModelEffFrag ct)) =
      (stopTraceWorld (fragCtTrace ct) • stopTraceWorld (fragDit .discard true • fragMemCreditsUnbounded)) •
      (Iris.UORA.unit : WorldUR)
    rw [uora_unit_right_id]
    rfl

theorem ctModelHoldsRaw_forall_elim {α : Sort _} {u : Bool} {ct : List Effect}
    {Φ : α → Iris.UPred WorldUR}
    (h : CtModelHoldsRaw u ct (Iris.BI.BIBase.forall Φ)) (x : α) :
    CtModelHoldsRaw u ct (Φ x) := by
  obtain ⟨hct, hf⟩ := h
  exact ⟨hct, hf (Φ x) ⟨x, rfl⟩⟩

theorem ctModelHoldsRaw_emit_step {u : Bool} {ct effs : List Effect} {k : Nat}
    {K : Iris.UPred WorldUR}
    (heffs : AsmCore.ctTrace? effs = some effs)
    (h : CtModelHoldsRaw u ct
      iprop(ownDit .discard true ∗ ownMemCredits k ∗
        (∃ ct' : List Effect, ownCtTrace ct' ∗ (ownCtTrace (ct' ++ effs) -∗ K)))) :
    CtModelHoldsRaw u (ct ++ effs) K := by
  obtain ⟨hct, hp⟩ := h
  have hct_next : AsmCore.ctTrace? (ct ++ effs) = some (ct ++ effs) :=
    ctTrace?_append_iff.mpr ⟨ct, effs, hct, heffs, rfl⟩
  refine ⟨hct_next, ?_⟩
  let f := if u then ctModelFragTwoSlots else ({} : MachineFrag)
  rcases hp with ⟨w_dit, w_r1, hord1, _, ⟨w_cr, w_ex, hord2, _, ⟨_, ⟨ct', rfl⟩, ⟨w_ct, w_w, hord3, hct', hw⟩⟩⟩⟩
  obtain ⟨z1, hz1⟩ := Iris.OrdIncN.ordN_incN hord1
  obtain ⟨z2, hz2⟩ := Iris.OrdIncN.ordN_incN hord2
  obtain ⟨z3, hz3⟩ := Iris.OrdIncN.ordN_incN hord3
  obtain ⟨zct, hzct⟩ := Iris.OrdIncN.ordN_incN hct'
  have e1 : ctModelWorld f ct = (w_dit • w_r1) • z1 := Iris.OFE.Discrete.discrete_0 (hz1.le (Nat.zero_le 0))
  have e2 : w_r1 = (w_cr • w_ex) • z2 := Iris.OFE.Discrete.discrete_0 (hz2.le (Nat.zero_le 0))
  have e3 : w_ex = (w_ct • w_w) • z3 := Iris.OFE.Discrete.discrete_0 (hz3.le (Nat.zero_le 0))
  have ect : w_ct = stopTraceWorld (fragCtTrace ct') • zct := Iris.OFE.Discrete.discrete_0 (hzct.le (Nat.zero_le 0))
  let zAll : WorldUR := (w_dit • (w_cr • ((zct • z3) • z2))) • z1
  have hdecomp : ctModelWorld f ct = (stopTraceWorld (fragCtTrace ct') • w_w) • zAll := by
    rw [e1, e2, e3, ect]
    dsimp only [zAll]
    have hsw1 : (stopTraceWorld (fragCtTrace ct') • zct) • w_w =
        (stopTraceWorld (fragCtTrace ct') • w_w) • zct :=
      ora_rcomm (stopTraceWorld (fragCtTrace ct')) zct w_w
    rw [hsw1]
    have hpull : ∀ (a b c : WorldUR), a • (b • c) = b • (a • c) := fun a b c => by
      rw [Iris.ORA.assoc, Iris.ORA.comm (x := a), ← Iris.ORA.assoc]
    rw [← Iris.ORA.assoc (x := stopTraceWorld (fragCtTrace ct') • w_w)]
    rw [hpull w_cr (stopTraceWorld (fragCtTrace ct') • w_w) (zct • z3)]
    rw [← Iris.ORA.assoc (x := stopTraceWorld (fragCtTrace ct') • w_w)]
    rw [hpull w_dit (stopTraceWorld (fragCtTrace ct') • w_w) ((w_cr • (zct • z3)) • z2)]
    rw [← Iris.ORA.assoc (x := stopTraceWorld (fragCtTrace ct') • w_w)]
    congr 1; congr 1; congr 1
    exact (Iris.ORA.assoc).symm
  have hct_eq : (TrackSlot.own ct' • w_w.2.1.frag.2.ct) • zAll.2.1.frag.2.ct = TrackSlot.own ct := by
    have := congrArg (fun u : WorldUR => u.2.1.frag.2.ct) hdecomp
    exact this.symm
  rcases trackSlot_op_eq_own hct_eq with ⟨h12, hz_ct⟩ | ⟨h12, _⟩
  · rcases trackSlot_op_eq_own h12 with ⟨hct_val, hw_ct⟩ | ⟨h1, _⟩
    · injection hct_val with hct_eq_val
      subst hct_eq_val
      have hstrip_next : ctModelWorld f (ct' ++ effs) =
          (w_w • stopTraceWorld (fragCtTrace (ct' ++ effs))) • stripCtWorld zAll := by
        have hstrip := congrArg stripCtWorld hdecomp
        have hsf1 : stripCtWorld (stopTraceWorld (fragCtTrace ct')) = Iris.UORA.unit := rfl
        have hsw : stripCtWorld w_w = w_w := stripCtWorld_eq_self hw_ct
        rw [stripCtWorld_op, stripCtWorld_op, hsf1, Iris.UORA.unit_left_id, hsw] at hstrip
        have hadd : stripCtWorld (ctModelWorld f ct') • stopTraceWorld (fragCtTrace (ct' ++ effs)) =
            ctModelWorld f (ct' ++ effs) := by
          refine Prod.ext uora_unit_right_id (Prod.ext ?_ uora_unit_right_id)
          apply congrArg (Iris.View.mk none)
          apply Prod.ext rfl
          apply EffFragCore.ext <;> rfl
        rw [← hadd, hstrip, ora_rcomm w_w (stripCtWorld zAll) (stopTraceWorld (fragCtTrace (ct' ++ effs)))]
      have hvf : ✓{0} (◯V f : MachineUR) := by
        cases u
        · exact ctModelFragEmpty_valid0
        · exact ctModelFragTwoSlots_valid0
      have hv_next : ✓{0} (ctModelWorld f (ct' ++ effs)) :=
        ⟨hvf, ctModelEffFrag_valid0 hct_next, Iris.UORA.unit_valid.validN⟩
      have hv_apply : ✓{0} (w_w • stopTraceWorld (fragCtTrace (ct' ++ effs))) :=
        Iris.ORA.validN_op_left (hstrip_next ▸ hv_next)
      have hk := hw 0 (stopTraceWorld (fragCtTrace (ct' ++ effs))) (Nat.le_refl 0)
        hv_apply (Iris.IncOrd.incN_ordN (Iris.ORA.incN_refl _))
      exact Iris.UPred.mono K hk (Iris.IncOrd.incN_ordN ⟨stripCtWorld zAll, Iris.OFE.Dist.of_eq hstrip_next⟩)
        (Nat.le_refl 0)
    · cases h1
  · exact False.elim (trackSlot_own_op_ne_none _ _ h12)

theorem ctModelHoldsRaw_load_step_twoSlots {ct : List Effect} {a : BitVec 64}
    {K : List (BitVec 8) → Iris.UPred WorldUR} {R : Iris.UPred WorldUR}
    (ha : a = 0x10000#64 ∨ a = 0x10008#64)
    (h : CtModelHoldsRaw true ct
      iprop((∃ dq : Iris.DFrac, ∃ bs : List (BitVec 8),
              ⌜bs.length = 8⌝ ∗ ownFrag (fragPtsTo a dq bs) ∗
              (ownFrag (fragPtsTo a dq bs) -∗ K bs))
            ∨ (ownFrag (fragPtsToUninit a 8) ∗ R))) :
    ∃ bs : List (BitVec 8), bs.length = 8 ∧ CtModelHoldsRaw true ct (K bs) := by
  obtain ⟨hct, hor⟩ := h
  rcases hor with hex | ⟨w1, w2, hord, huninit, _⟩
  · rcases hex with ⟨_, ⟨dq, rfl⟩, ⟨_, ⟨bs, rfl⟩, ⟨w_p, w_r, hord1, hlen, ⟨w_pts, w_w, hord2, hpts, hw⟩⟩⟩⟩
    refine ⟨bs, hlen, hct, ?_⟩
    have hv_w : ✓{0} (ctModelWorld ctModelFragTwoSlots ct) :=
      ⟨ctModelFragTwoSlots_valid0, ctModelEffFrag_valid0 hct, Iris.UORA.unit_valid.validN⟩
    have hv_r : ✓{0} w_r := Iris.ORA.validN_op_right (Iris.ORA.validN_of_ordN hord1 hv_w)
    have hv_pw : ✓{0} (w_w • w_pts) := by
      rw [Iris.ORA.comm]
      exact Iris.ORA.validN_of_ordN hord2 hv_r
    have hk := hw 0 w_pts (Nat.le_refl 0) hv_pw hpts
    have hord_tot : (w_w • w_pts) ≼ₒ{0} ctModelWorld ctModelFragTwoSlots ct := by
      rw [Iris.ORA.comm]
      exact hord2.trans ((Iris.IncOrd.incN_ordN ⟨w_p, Iris.OFE.Dist.of_eq (Iris.ORA.comm (x := w_p))⟩).trans hord1)
    exact Iris.UPred.mono (K bs) hk hord_tot (Nat.le_refl 0)
  · exfalso
    obtain ⟨z1, hz1⟩ := Iris.OrdIncN.ordN_incN hord
    obtain ⟨z2, hz2⟩ := Iris.OrdIncN.ordN_incN huninit
    have e1 : ctModelWorld ctModelFragTwoSlots ct = (w1 • w2) • z1 :=
      Iris.OFE.Discrete.discrete_0 (hz1.le (Nat.zero_le 0))
    have e2 : w1 = machineFragWorld (fragPtsToUninit a 8) • z2 :=
      Iris.OFE.Discrete.discrete_0 (hz2.le (Nat.zero_le 0))
    have hdm : (((fragPtsToUninit a 8).dataMem a • z2.1.frag.dataMem a) • w2.1.frag.dataMem a) • z1.1.frag.dataMem a =
        ctModelFragTwoSlots.dataMem a := by
      have hm := congrArg (fun u : WorldUR => u.1.frag.dataMem a) e1
      rw [e2] at hm
      exact hm.symm
    rw [← Iris.ORA.assoc, ← Iris.ORA.assoc] at hdm
    have hfu : (fragPtsToUninit a 8).dataMem a = some (.inl (.excl ⟨.uninit⟩)) := by
      have h0 : (a - a).toNat < 8 := by rw [BitVec.sub_self]; decide
      have hle : 8 ≤ 2 ^ 64 := by decide
      simp only [fragPtsToUninit, hle, h0, ↓reduceIte]
    have hft : ctModelFragTwoSlots.dataMem a = some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk 0#8))) := by
      have h8 : ctModelZeroBytes.length = 8 := rfl
      have hle : 8 ≤ 2 ^ 64 := by decide
      rcases ha with rfl | rfl
      · change (fragPtsTo 0x10000#64 (.own 1) ctModelZeroBytes).dataMem 0x10000#64 •
          (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes).dataMem 0x10000#64 = _
        have h1 : (0x10000#64 - 0x10000#64).toNat < 8 := by decide
        have h2 : ¬ (0x10000#64 - 0x10008#64).toNat < 8 := by decide
        simp only [fragPtsTo, h8, hle, h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
      · change (fragPtsTo 0x10000#64 (.own 1) ctModelZeroBytes).dataMem 0x10008#64 •
          (fragPtsTo 0x10008#64 (.own 1) ctModelZeroBytes).dataMem 0x10008#64 = _
        have h1 : ¬ (0x10008#64 - 0x10000#64).toNat < 8 := by decide
        have h2 : (0x10008#64 - 0x10008#64).toNat < 8 := by decide
        simp only [fragPtsTo, h8, hle, h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
    rw [hfu, hft] at hdm
    cases hr : (z2.1.frag.dataMem a • (w2.1.frag.dataMem a • z1.1.frag.dataMem a)) with
    | none => rw [hr] at hdm; cases hdm
    | some cell =>
      rw [hr] at hdm
      cases cell <;> cases hdm

theorem ctModelHoldsRaw_ctTraceOwn_eq {u : Bool} {ct ct' : List Effect} {Q : Iris.UPred WorldUR}
    (h : CtModelHoldsRaw u ct iprop(ownCtTrace ct' ∗ Q)) :
    ct' = ct := by
  obtain ⟨_, ⟨w1, w2, hord, hct', _⟩⟩ := h
  obtain ⟨z1, hz1⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨z2, hz2⟩ := Iris.OrdIncN.ordN_incN hct'
  let f := if u then ctModelFragTwoSlots else ({} : MachineFrag)
  have e1 : ctModelWorld f ct = (w1 • w2) • z1 :=
    Iris.OFE.Discrete.discrete_0 (hz1.le (Nat.zero_le 0))
  have e2 : w1 = stopTraceWorld (fragCtTrace ct') • z2 :=
    Iris.OFE.Discrete.discrete_0 (hz2.le (Nat.zero_le 0))
  have hct_eq : ((TrackSlot.own ct' • z2.2.1.frag.2.ct) • w2.2.1.frag.2.ct) • z1.2.1.frag.2.ct =
      TrackSlot.own ct := by
    have := congrArg (fun x : WorldUR => x.2.1.frag.2.ct) e1
    rw [e2] at this
    exact this.symm
  rcases trackSlot_op_eq_own hct_eq with ⟨h12, _⟩ | ⟨h12, _⟩
  · rcases trackSlot_op_eq_own h12 with ⟨h1, _⟩ | ⟨h1, _⟩
    · rcases trackSlot_op_eq_own h1 with ⟨heq, _⟩ | ⟨hbad, _⟩
      · exact TrackSlot.own.inj heq
      · cases hbad
    · exact False.elim (trackSlot_own_op_ne_none _ _ h1)
  · exact False.elim (trackSlot_own_op_ne_none _ _ (by rwa [← Iris.ORA.assoc] at h12))

theorem ctModelHoldsRaw_not_false {u : Bool} {ct : List Effect} :
    ¬ CtModelHoldsRaw u ct iprop(⌜False⌝) :=
  fun ⟨_, h⟩ => h

/-! ## 12. Pure-Memory-Observed Traced Execution (`ExecAtEffMemRaw`)

Allows multi-load read-only instructions (`LDP`, `LD2`..`LD4`) to observe each `ptsTo ea dq bs`
into a pure memory predicate `Pmem : Memory → Prop` and immediately discharge its continuation wand
across arbitrary `bupd` / `materialize_uninit` (`uninitBupd`) ghost updates without requiring
earlier `ptsTo` tokens to remain alive simultaneously. -/

/-- Pure memory observation extracted from `ptsTo ea dq bs` in `StateInterp`. -/
def MemReadOk (m : Memory) (ea : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  m.canRead ea bs.length = true ∧
  m.readBytes ea bs.length = bs ∧
  ∀ (i : Nat) (hi : i < bs.length), m.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi

def ExecAtEffMemStrictRaw (onExit : ProcessOutcome → List Effect → Prop)
    (pc : BitVec 64) (Pmem : Memory → Prop) : Iris.UPred WorldUR :=
  iprop(∀ (box : DiscreteVal (StopPredCore State)) (horizon : Option Nat) (tr : List State)
      (eff : List Effect) (memCap : Option Nat) (synced : Bool) (s : State),
    ⌜Pmem s.mem⌝ -∗
    ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s ∧
      (synced = true → eff = traceEffectsCore arm64EffArch.stepEffects tr)⌝ -∗
    (StateInterp s ∗
      StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon synced) -∗
    |==> ⌜SafeRunTraceEffCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
      arm64EffArch.stepRel arm64EffArch.stepEffects
      onExit (addHorizonCore box.val horizon) tr eff s⌝)

def ExecAtEffMemOomRaw (onExit : ProcessOutcome → List Effect → Prop)
    (pc : BitVec 64) (Pmem : Memory → Prop) : Iris.UPred WorldUR :=
  iprop(∀ (oomBox : DiscreteVal (State → Prop))
      (dmBox : DiscreteVal (BitVec 64 → Option DataCellUR)) (eff : List Effect)
      (memCap : Option Nat) (s : State),
    ⌜Pmem s.mem⌝ -∗
    ⌜s.status = .Running ∧ s.pc = pc⌝ -∗
    (StateInterpOom true s ∗
      (StopTraceEffInterpOomCore arm64LinuxCpuView RegWidth oomBox.val true eff s.dit memCap dmBox.val ∗
        ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val))) -∗
    |==> ⌜SafeRunEffOomInvOrCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
      arm64EffArch.stepRel arm64EffArch.stepEffects onExit oomBox.val
      (fun s_pre => DataMemRel s_pre.mem dmBox.val) eff s⌝)

def ExecAtEffMemOomPartialRaw (onExit : ProcessOutcome → List Effect → Prop)
    (pc : BitVec 64) (Pmem : Memory → Prop) : Iris.UPred WorldUR :=
  iprop(∀ (box : DiscreteVal (StopPredCore State)) (horizon : Option Nat) (tr : List State)
      (eff : List Effect) (memCap : Option Nat) (s : State),
    ⌜Pmem s.mem⌝ -∗
    ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ -∗
    (StateInterpOom true s ∗
      StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon) -∗
    |==> ⌜SafeRunTraceEffOomCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
      arm64EffArch.stepRel arm64EffArch.stepEffects
      onExit
      (oomRelaxStopEffCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
        arm64EffArch.stepRel arm64EffArch.stepEffects onExit (addHorizonCore box.val horizon))
      tr eff s⌝)

def ExecAtEffMemRaw (onExit : ProcessOutcome → List Effect → Prop)
    (pc : BitVec 64) (Pmem : Memory → Prop) : Iris.UPred WorldUR :=
  iprop(ExecAtEffMemStrictRaw onExit pc Pmem ∧
    (ExecAtEffMemOomRaw onExit pc Pmem ∧ ExecAtEffMemOomPartialRaw onExit pc Pmem))

theorem execAtEffMemRaw_to_execAtEffRaw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} :
    ExecAtEffMemRaw onExit pc (fun _ => True) ⊢ ExecAtEffRaw onExit pc := by
  unfold ExecAtEffMemRaw ExecAtEffRaw ExecAtEffRawCore
  apply Iris.BI.and_intro
  · refine Iris.BI.and_elim_l.trans ?_
    unfold ExecAtEffMemStrictRaw ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
      Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
      Iris.BI.forall_intro fun s => ?_
    refine (((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
      (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
      (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim synced)).trans
      (Iris.BI.forall_elim s)).trans ?_
    exact ((pure_sep_intro_l trivial .rfl).trans Iris.BI.sep_symm).trans (Iris.BI.wand_elim .rfl)
  · apply Iris.BI.and_intro
    · refine (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l).trans ?_
      unfold ExecAtEffMemOomRaw ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
        Iris.BI.forall_intro fun eff =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      refine (((((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim dmBox)).trans
        (Iris.BI.forall_elim eff)).trans
        (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)).trans ?_
      exact ((pure_sep_intro_l trivial .rfl).trans Iris.BI.sep_symm).trans (Iris.BI.wand_elim .rfl)
    · refine (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r).trans ?_
      unfold ExecAtEffMemOomPartialRaw ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
        Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      refine ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
        (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)).trans ?_
      exact ((pure_sep_intro_l trivial .rfl).trans Iris.BI.sep_symm).trans (Iris.BI.wand_elim .rfl)

theorem bupd_execAtEffMemRaw {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {Pmem : Memory → Prop} :
    (|==> ExecAtEffMemRaw onExit pc Pmem) ⊢ ExecAtEffMemRaw onExit pc Pmem := by
  let Body := ExecAtEffMemRaw onExit pc Pmem
  change (|==> Body) ⊢ ExecAtEffMemRaw onExit pc Pmem
  unfold ExecAtEffMemRaw
  apply Iris.BI.and_intro
  · unfold ExecAtEffMemStrictRaw
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
      Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro; apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
    have h1 :
        iprop((((|==> Body) ∗ ⌜Pmem s.mem⌝) ∗
            ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s ∧
              (synced = true → eff = traceEffectsCore arm64EffArch.stepEffects tr)⌝) ∗
          (StateInterp s ∗
            StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon synced)) ⊢
        iprop(|==> (((Body ∗ ⌜Pmem s.mem⌝) ∗
            ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s ∧
              (synced = true → eff = traceEffectsCore arm64EffArch.stepEffects tr)⌝) ∗
          (StateInterp s ∗
            StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon synced))) :=
      (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl) .rfl).trans
        ((Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right)
    refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
    have hb : Body ⊢ iprop(⌜Pmem s.mem⌝ -∗
        ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s ∧
          (synced = true → eff = traceEffectsCore arm64EffArch.stepEffects tr)⌝ -∗
        (StateInterp s ∗
          StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon synced) -∗
        |==> ⌜SafeRunTraceEffCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
          arm64EffArch.stepRel arm64EffArch.stepEffects onExit (addHorizonCore box.val horizon) tr eff s⌝) := by
      dsimp only [Body]; refine Iris.BI.and_elim_l.trans ?_
      unfold ExecAtEffMemStrictRaw
      exact ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
        (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s)
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl) .rfl).trans ?_
    exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans
      ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
  · apply Iris.BI.and_intro
    · unfold ExecAtEffMemOomRaw
      refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
        Iris.BI.forall_intro fun eff =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro; apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
      let SInterp : Iris.UPred WorldUR :=
        iprop(StateInterpOom true s ∗
          (StopTraceEffInterpOomCore arm64LinuxCpuView RegWidth oomBox.val true eff s.dit memCap dmBox.val ∗
            ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val)))
      have h1 :
          iprop((((|==> Body) ∗ ⌜Pmem s.mem⌝) ∗ ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ SInterp) ⊢
          iprop(|==> (((Body ∗ ⌜Pmem s.mem⌝) ∗ ⌜s.status = .Running ∧ s.pc = pc⌝) ∗ SInterp)) :=
        (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl) .rfl).trans
          ((Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right)
      refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
      have hb : Body ⊢ iprop(⌜Pmem s.mem⌝ -∗ ⌜s.status = .Running ∧ s.pc = pc⌝ -∗ SInterp -∗
          |==> ⌜SafeRunEffOomInvOrCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
            arm64EffArch.stepRel arm64EffArch.stepEffects onExit oomBox.val
            (fun s_pre => DataMemRel s_pre.mem dmBox.val) eff s⌝) := by
        dsimp only [Body]; refine (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l).trans ?_
        unfold ExecAtEffMemOomRaw
        exact ((((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim dmBox)).trans
          (Iris.BI.forall_elim eff)).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))
    · unfold ExecAtEffMemOomPartialRaw
      refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
        Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro; apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
      have h1 :
          iprop((((|==> Body) ∗ ⌜Pmem s.mem⌝) ∗ ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOom true s ∗
              StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon)) ⊢
          iprop(|==> (((Body ∗ ⌜Pmem s.mem⌝) ∗ ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝) ∗
            (StateInterpOom true s ∗
              StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon))) :=
        (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl) .rfl).trans
          ((Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right)
      refine h1.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)
      have hb : Body ⊢ iprop(⌜Pmem s.mem⌝ -∗ ⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝ -∗
          (StateInterpOom true s ∗
            StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon) -∗
          |==> ⌜SafeRunTraceEffOomCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
            arm64EffArch.stepRel arm64EffArch.stepEffects onExit
            (oomRelaxStopEffCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
              arm64EffArch.stepRel arm64EffArch.stepEffects onExit (addHorizonCore box.val horizon))
            tr eff s⌝) := by
        dsimp only [Body]; refine (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r).trans ?_
        unfold ExecAtEffMemOomPartialRaw
        exact (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hb .rfl) .rfl) .rfl).trans ?_
      exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))

private theorem stateInterpOom_materialize_uninit_arm64 (allowOom : Bool) (s : State)
    (addr : BitVec 64) (len : Nat) :
    iprop(StateInterpOom allowOom s ∗ ownFrag (fragPtsToUninit addr len)) ⊢
      |==> iprop(StateInterpOom allowOom s ∗
        ownFrag (fragPtsTo addr (.own 1)
          (List.ofFn fun i : Fin len => s.mem.read8 (addr + BitVec.ofNat 64 i.val)))) := by
  let bs : List (BitVec 8) :=
    List.ofFn fun i : Fin len => s.mem.read8 (addr + BitVec.ofNat 64 i.val)
  have hbs_len : bs.length = len := List.length_ofFn
  refine stateInterpOomCore_ownFragCore_bupd_update arm64LinuxCpuView RegWidth (allowOom := allowOom) fun bf hrel => ?_
  by_cases hlen : len ≤ 2 ^ 64
  · have hbs64 : bs.length ≤ 2 ^ 64 := by omega
    rcases hrel with ⟨hr_r, hr_tp, hr_d, hr_c, hr_a, hr_b, hr_p, hr_f, hr_fc,
                      hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom⟩
    refine ⟨hr_r, hr_tp, ?_, hr_c, hr_a, hr_b, hr_p, hr_f, hr_fc,
            hr_si, hr_so, hr_se, hr_fs, hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom⟩
    intro a c hc
    change (fragPtsToCore (Regs := MachineRegs) addr (.own 1) bs).dataMem a • bf.dataMem a = some c at hc
    by_cases hidx : (a - addr).toNat < bs.length
    · have hidx_len : (a - addr).toNat < len := by omega
      have hfu : (fragPtsToUninitCore (Regs := MachineRegs) addr len).dataMem a = some (.inl (.excl ⟨.uninit⟩)) := by
        simp only [fragPtsToUninitCore, hlen, hidx_len, ↓reduceIte]
      have hframe := dataCellRel_op_uninit_frame_none (m := s.mem) (a := a) (fc := bf.dataMem a)
        fun c0 hc0 => hr_d a c0 (by
          change (fragPtsToUninitCore addr len).dataMem a • bf.dataMem a = some c0
          rw [hfu]; exact hc0)
      obtain ⟨hbf_none, hperm_rw, hnlf⟩ := hframe
      have hfp : (fragPtsToCore (Regs := MachineRegs) addr (.own 1) bs).dataMem a =
          some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk (bs[(a - addr).toNat]'hidx)))) := by
        simp only [fragPtsToCore, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hfp, hbf_none] at hc
      injection hc with hc_eq; subst hc_eq
      have ha_eq : addr + BitVec.ofNat 64 (a - addr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hget : bs[(a - addr).toNat]'hidx = s.mem.read8 a := by
        dsimp only [bs]; rw [List.getElem_ofFn]; dsimp only; rw [ha_eq]
      exact ⟨Iris.DFrac.valid_own_one, bs[(a - addr).toNat]'hidx, rfl, hnlf, hget.symm, hperm_rw⟩
    · have hidx_len : ¬ (a - addr).toNat < len := by omega
      have hfu : (fragPtsToUninitCore (Regs := MachineRegs) addr len).dataMem a = none := by
        simp only [fragPtsToUninitCore, hlen, hidx_len, ↓reduceIte]
      have hfp : (fragPtsToCore (Regs := MachineRegs) addr (.own 1) bs).dataMem a = none := by
        simp only [fragPtsToCore, hbs64, hidx, ↓reduceIte, ↓reduceDIte]
      rw [hfp] at hc
      apply hr_d a c
      change (fragPtsToUninitCore addr len).dataMem a • bf.dataMem a = some c
      rw [hfu]; exact hc
  · exfalso
    have hr1 : MachineRelPropOomCore arm64LinuxCpuView allowOom s (fragPtsToUninitCore addr len) :=
      machineRelPropOomCore_mono arm64LinuxCpuView hrel ⟨bf, rfl⟩
    have hd0 : (fragPtsToUninitCore (Regs := MachineRegs) addr len).dataMem 0#64 = some .invalid := by
      simp [fragPtsToUninitCore, hlen]
    exact hr1.2.2.1 0#64 .invalid hd0

private theorem materialize_rearr_fwd {A B C D E : Iris.UPred WorldUR} :
    iprop((((A ∗ B) ∗ C) ∗ D) ∗ E) ⊢ iprop((E ∗ A) ∗ ((B ∗ C) ∗ D)) := by
  have h1 : iprop(((A ∗ B) ∗ C) ∗ D) ⊢ iprop(A ∗ ((B ∗ C) ∗ D)) :=
    (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp
  exact (Iris.BI.sep_mono h1 .rfl).trans (Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr)

private theorem materialize_rearr_bwd {A B C D E : Iris.UPred WorldUR} :
    iprop((E ∗ A) ∗ ((B ∗ C) ∗ D)) ⊢ iprop((((A ∗ B) ∗ C) ∗ D) ∗ E) := by
  have h1 : iprop(A ∗ ((B ∗ C) ∗ D)) ⊢ iprop(((A ∗ B) ∗ C) ∗ D) :=
    Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl)
  exact Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_symm.trans (Iris.BI.sep_mono h1 .rfl))

theorem execAtEffMemRaw_materialize_uninit {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {Pmem : Memory → Prop} {P : Iris.UPred WorldUR} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      iprop(ownFrag (fragPtsTo addr (.own 1) bs) ∗ P) ⊢ ExecAtEffMemRaw onExit pc Pmem) :
    iprop(ownFrag (fragPtsToUninit addr len) ∗ P) ⊢ ExecAtEffMemRaw onExit pc Pmem := by
  unfold ExecAtEffMemRaw
  apply Iris.BI.and_intro
  · unfold ExecAtEffMemStrictRaw
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
      Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro; apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
    let bs : List (BitVec 8) := List.ofFn fun i : Fin len => s.mem.read8 (addr + BitVec.ofNat 64 i.val)
    have hbs_len : bs.length = len := List.length_ofFn
    let SI : Iris.UPred WorldUR := iprop(StateInterp s ∗
      StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon synced)
    let Pr1 : Iris.UPred WorldUR := iprop(⌜Pmem s.mem⌝)
    let Pr2 : Iris.UPred WorldUR := iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s ∧
      (synced = true → eff = traceEffectsCore arm64EffArch.stepEffects tr)⌝)
    have hupd : iprop(SI ∗ ownFrag (fragPtsToUninit addr len)) ⊢
        |==> iprop(SI ∗ ownFrag (fragPtsTo addr (.own 1) bs)) := by
      have h1 : iprop(SI ∗ ownFrag (fragPtsToUninit addr len)) ⊢
          iprop((StateInterp s ∗ ownFrag (fragPtsToUninit addr len)) ∗
            StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon synced) :=
        Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      refine h1.trans ((Iris.BI.sep_mono (stateInterpOom_materialize_uninit_arm64 false s addr len) .rfl).trans ?_)
      refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
    refine materialize_rearr_fwd.trans ((Iris.BI.sep_mono hupd .rfl).trans (Iris.BIUpdate.frame_right.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)))
    refine materialize_rearr_bwd.trans ?_
    have hinst : iprop(ownFrag (fragPtsTo addr (.own 1) bs) ∗ P) ⊢ iprop(Pr1 -∗ Pr2 -∗ SI -∗
        |==> ⌜SafeRunTraceEffCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
          arm64EffArch.stepRel arm64EffArch.stepEffects onExit (addHorizonCore box.val horizon) tr eff s⌝) := by
      refine (h bs hbs_len).trans (Iris.BI.and_elim_l.trans ?_)
      exact ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
        (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s)
    exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hinst .rfl) .rfl) .rfl).trans
      ((Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)))
  · apply Iris.BI.and_intro
    · unfold ExecAtEffMemOomRaw
      refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
        Iris.BI.forall_intro fun eff =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro; apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
      let bs : List (BitVec 8) := List.ofFn fun i : Fin len => s.mem.read8 (addr + BitVec.ofNat 64 i.val)
      have hbs_len : bs.length = len := List.length_ofFn
      let STDm : Iris.UPred WorldUR := iprop(
        StopTraceEffInterpOomCore arm64LinuxCpuView RegWidth oomBox.val true eff s.dit memCap dmBox.val ∗
        ownFragCore arm64LinuxCpuView RegWidth (fragDataMemCore dmBox.val))
      let SI : Iris.UPred WorldUR := iprop(StateInterpOom true s ∗ STDm)
      let Pr1 : Iris.UPred WorldUR := iprop(⌜Pmem s.mem⌝)
      let Pr2 : Iris.UPred WorldUR := iprop(⌜s.status = .Running ∧ s.pc = pc⌝)
      have hupd : iprop(SI ∗ ownFrag (fragPtsToUninit addr len)) ⊢
          |==> iprop(SI ∗ ownFrag (fragPtsTo addr (.own 1) bs)) := by
        have h1 : iprop(SI ∗ ownFrag (fragPtsToUninit addr len)) ⊢
            iprop((StateInterpOom true s ∗ ownFrag (fragPtsToUninit addr len)) ∗ STDm) :=
          Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
        refine h1.trans ((Iris.BI.sep_mono (stateInterpOom_materialize_uninit_arm64 true s addr len) .rfl).trans ?_)
        refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
        exact Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      refine materialize_rearr_fwd.trans ((Iris.BI.sep_mono hupd .rfl).trans (Iris.BIUpdate.frame_right.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)))
      refine materialize_rearr_bwd.trans ?_
      have hinst : iprop(ownFrag (fragPtsTo addr (.own 1) bs) ∗ P) ⊢ iprop(Pr1 -∗ Pr2 -∗ SI -∗
          |==> ⌜SafeRunEffOomInvOrCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
            arm64EffArch.stepRel arm64EffArch.stepEffects onExit oomBox.val
            (fun s_pre => DataMemRel s_pre.mem dmBox.val) eff s⌝) := by
        refine (h bs hbs_len).trans ((Iris.BI.and_elim_r.trans Iris.BI.and_elim_l).trans ?_)
        exact ((((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim dmBox)).trans
          (Iris.BI.forall_elim eff)).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hinst .rfl) .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans
          ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)))
    · unfold ExecAtEffMemOomPartialRaw
      refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
        Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro; apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
      let bs : List (BitVec 8) := List.ofFn fun i : Fin len => s.mem.read8 (addr + BitVec.ofNat 64 i.val)
      have hbs_len : bs.length = len := List.length_ofFn
      let SI : Iris.UPred WorldUR := iprop(StateInterpOom true s ∗
        StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon)
      let Pr1 : Iris.UPred WorldUR := iprop(⌜Pmem s.mem⌝)
      let Pr2 : Iris.UPred WorldUR := iprop(⌜s.status = .Running ∧ s.pc = pc ∧ tr.getLast? = some s⌝)
      have hupd : iprop(SI ∗ ownFrag (fragPtsToUninit addr len)) ⊢
          |==> iprop(SI ∗ ownFrag (fragPtsTo addr (.own 1) bs)) := by
        have h1 : iprop(SI ∗ ownFrag (fragPtsToUninit addr len)) ⊢
            iprop((StateInterpOom true s ∗ ownFrag (fragPtsToUninit addr len)) ∗
              StopTraceEffInterpCore arm64LinuxCpuView RegWidth box.val tr true eff s.dit memCap horizon) :=
          Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
        refine h1.trans ((Iris.BI.sep_mono (stateInterpOom_materialize_uninit_arm64 true s addr len) .rfl).trans ?_)
        refine Iris.BIUpdate.frame_right.trans (Iris.BIUpdate.mono ?_)
        exact Iris.BI.sep_assoc.mp.trans ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      refine materialize_rearr_fwd.trans ((Iris.BI.sep_mono hupd .rfl).trans (Iris.BIUpdate.frame_right.trans ((Iris.BIUpdate.mono ?_).trans Iris.BIUpdate.trans)))
      refine materialize_rearr_bwd.trans ?_
      have hinst : iprop(ownFrag (fragPtsTo addr (.own 1) bs) ∗ P) ⊢ iprop(Pr1 -∗ Pr2 -∗ SI -∗
          |==> ⌜SafeRunTraceEffOomCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
            arm64EffArch.stepRel arm64EffArch.stepEffects onExit
            (oomRelaxStopEffCore arm64LinuxCpuView.stateStatus arm64LinuxCpuView.stateOs
              arm64EffArch.stepRel arm64EffArch.stepEffects onExit (addHorizonCore box.val horizon))
            tr eff s⌝) := by
        refine (h bs hbs_len).trans ((Iris.BI.and_elim_r.trans Iris.BI.and_elim_r).trans ?_)
        exact (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
          (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
      exact (Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono hinst .rfl) .rfl) .rfl).trans
        ((Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl) .rfl).trans
          ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)))

private theorem stateInterpOom_observe_ptsTo_arm64 (allowOom : Bool) (s : State)
    (ea : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) :
    iprop(StateInterpOom allowOom s ∗ ownFrag (fragPtsTo ea dq bs)) ⊢
      iprop(⌜MemReadOk s.mem ea bs⌝ ∗ (StateInterpOom allowOom s ∗ ownFrag (fragPtsTo ea dq bs))) := by
  refine assert_pure_l ?_
  refine (stateInterpOom_ownFrag_rel_va_sig (allowOom := allowOom) s (fragPtsTo ea dq bs)).trans ?_
  refine Iris.BI.pure_elim' fun ⟨_, _, hrel⟩ => ?_
  apply Iris.BI.pure_intro
  have hrel0 : MachineRelProp s (fragPtsTo ea dq bs • Iris.UORA.unit) := by
    rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
    exact machineRelPropOomCore_stripOom arm64LinuxCpuView hrel
  obtain ⟨_, hcan, hrbytes, hr8⟩ := canRead_and_readBytes_of_fragPtsTo hrel0
  exact ⟨hcan, hrbytes, hr8⟩

private theorem observe_ptsTo_at (allowOom : Bool) (s : State)
    (ea : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8))
    {Pmem : Memory → Prop} {Pr2 Stop Goal : Iris.UPred WorldUR} {Q : Iris.UPred WorldUR}
    (hQ : Q ⊢ iprop(⌜Pmem s.mem ∧ MemReadOk s.mem ea bs⌝ -∗ Pr2 -∗ (StateInterpOom allowOom s ∗ Stop) -∗ Goal)) :
    iprop((((ownFrag (fragPtsTo ea dq bs) ∗ (ownFrag (fragPtsTo ea dq bs) -∗ Q)) ∗ ⌜Pmem s.mem⌝) ∗ Pr2) ∗
      (StateInterpOom allowOom s ∗ Stop)) ⊢ Goal := by
  let P : Iris.UPred WorldUR := ownFrag (fragPtsTo ea dq bs)
  let K : Iris.UPred WorldUR := iprop(P -∗ Q)
  let S : Iris.UPred WorldUR := StateInterpOom allowOom s
  have h1 :
      iprop((((P ∗ K) ∗ ⌜Pmem s.mem⌝) ∗ Pr2) ∗ (S ∗ Stop)) ⊢
      iprop(⌜Pmem s.mem⌝ ∗ (((S ∗ P) ∗ K) ∗ (Pr2 ∗ Stop))) := by
    -- Extract `⌜Pmem s.mem⌝` to the front first
    have hPmFront :
        iprop((((P ∗ K) ∗ ⌜Pmem s.mem⌝) ∗ Pr2) ∗ (S ∗ Stop)) ⊢
        iprop(⌜Pmem s.mem⌝ ∗ (((P ∗ K) ∗ Pr2) ∗ (S ∗ Stop))) :=
      (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_symm .rfl) .rfl).trans
        ((Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans Iris.BI.sep_assoc.mp)
    refine hPmFront.trans (Iris.BI.sep_mono .rfl ?_)
    -- Now rearrange `((P ∗ K) ∗ Pr2) ∗ (S ∗ Stop)` into `((S ∗ P) ∗ K) ∗ (Pr2 ∗ Stop)`
    have hSwap1 : iprop(((P ∗ K) ∗ Pr2) ∗ (S ∗ Stop)) ⊢ iprop((P ∗ K) ∗ (Pr2 ∗ (S ∗ Stop))) :=
      Iris.BI.sep_assoc.mp
    have hSwap2 : iprop(Pr2 ∗ (S ∗ Stop)) ⊢ iprop(S ∗ (Pr2 ∗ Stop)) :=
      Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp)
    have hSwap3 : iprop((P ∗ K) ∗ (S ∗ (Pr2 ∗ Stop))) ⊢ iprop(((P ∗ K) ∗ S) ∗ (Pr2 ∗ Stop)) :=
      Iris.BI.sep_assoc.mpr
    have hSwap4 : iprop((P ∗ K) ∗ S) ⊢ iprop((S ∗ P) ∗ K) :=
      Iris.BI.sep_symm.trans Iris.BI.sep_assoc.mpr
    exact hSwap1.trans ((Iris.BI.sep_mono .rfl hSwap2).trans (hSwap3.trans (Iris.BI.sep_mono hSwap4 .rfl)))
  refine h1.trans (pure_sep_elim_l fun hPm => ?_)
  refine (Iris.BI.sep_mono (Iris.BI.sep_mono (stateInterpOom_observe_ptsTo_arm64 allowOom s ea dq bs) .rfl) .rfl).trans ?_
  refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans (Iris.BI.sep_assoc.mp.trans ?_)
  refine pure_sep_elim_l fun hObs => ?_
  have h2 :
      iprop(((S ∗ P) ∗ K) ∗ (Pr2 ∗ Stop)) ⊢
      iprop((Q ∗ Pr2) ∗ (S ∗ Stop)) := by
    have hMP : iprop((S ∗ P) ∗ K) ⊢ iprop(S ∗ Q) :=
      Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl)))
    refine (Iris.BI.sep_mono hMP .rfl).trans ?_
    have hA : iprop((S ∗ Q) ∗ (Pr2 ∗ Stop)) ⊢ iprop(Q ∗ (S ∗ (Pr2 ∗ Stop))) :=
      (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp
    have hB : iprop(S ∗ (Pr2 ∗ Stop)) ⊢ iprop(Pr2 ∗ (S ∗ Stop)) :=
      Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp)
    exact hA.trans ((Iris.BI.sep_mono .rfl hB).trans Iris.BI.sep_assoc.mpr)
  refine h2.trans ?_
  have hQ' : Q ⊢ iprop(Pr2 -∗ (S ∗ Stop) -∗ Goal) :=
    hQ.trans (((pure_sep_intro_l ⟨hPm, hObs⟩ .rfl).trans Iris.BI.sep_symm).trans (Iris.BI.wand_elim .rfl))
  exact (Iris.BI.sep_mono (Iris.BI.sep_mono hQ' .rfl) .rfl).trans
    ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl))

theorem execAtEffMemRaw_observe_ptsTo {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {Pmem : Memory → Prop} {ea : BitVec 64} {dq : Iris.DFrac} {bs : List (BitVec 8)} :
    iprop(ownFrag (fragPtsTo ea dq bs) ∗
      (ownFrag (fragPtsTo ea dq bs) -∗
        ExecAtEffMemRaw onExit pc (fun m => Pmem m ∧ MemReadOk m ea bs))) ⊢
      ExecAtEffMemRaw onExit pc Pmem := by
  unfold ExecAtEffMemRaw
  apply Iris.BI.and_intro
  · unfold ExecAtEffMemStrictRaw
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
      Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro; apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
    refine observe_ptsTo_at false s ea dq bs ?_
    refine Iris.BI.and_elim_l.trans ?_
    exact ((((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
      (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
      (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim synced)).trans (Iris.BI.forall_elim s)
  · apply Iris.BI.and_intro
    · unfold ExecAtEffMemOomRaw
      refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
        Iris.BI.forall_intro fun eff =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro; apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
      refine observe_ptsTo_at true s ea dq bs ?_
      refine (Iris.BI.and_elim_r.trans Iris.BI.and_elim_l).trans ?_
      exact ((((Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim dmBox)).trans
        (Iris.BI.forall_elim eff)).trans
        (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)
    · unfold ExecAtEffMemOomPartialRaw
      refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
        Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro; apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
      refine observe_ptsTo_at true s ea dq bs ?_
      refine (Iris.BI.and_elim_r.trans Iris.BI.and_elim_r).trans ?_
      exact (((((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
        (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim eff)).trans
        (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s)

/-- Step any read-only instruction (`s'.mem = s.mem`) using pure memory observations accumulated in
    `Pmem : Memory → Prop` under `ExecAtEffMemRaw`, exposing `UserVaMapped s.mem` and
    `s.fpcr = 0#32` to `heval`. -/
theorem execAtEffMemRaw_step_read_only_frag_va {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {Pmem : Memory → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit → Pmem s.mem → UserVaMapped s.mem → s.fpcr = 0#32 →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
      s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗ ownFrag (fragRegs rb) ∗
      ((ownEffFrag fPost ∗ ownFrag (fragRegs rb')) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffMemRaw onExit pc Pmem := by
  let Q : BitVec 64 → Iris.UPred WorldUR := fun pc' => iprop(⌜pc' = nextPc⌝ ∗ ownFrag (fragRegs rb'))
  have hcont :
      iprop((ownEffFrag fPost ∗ ownFrag (fragRegs rb')) -∗ ExecAtEffRaw onExit nextPc) ⊢
      iprop(∀ pc' : BitVec 64, (ownEffFrag fPost ∗ Q pc') -∗ ExecAtEffRaw onExit pc') :=
    cont_fixed_pc_eff
  refine (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl hcont))).trans ?_
  have hstep : ∀ (allowOom : Bool) (s : State),
      Pmem s.mem → s.status = .Running → s.pc = pc → Pdit s.dit →
      ∀ s' : State, Arm64.Step Program.pureMem s s' →
        iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
          |==> (⌜allowOom = true ∧ s'.status = .OutOfMemory ∧ s'.mem = s.mem⌝ ∨
            ∃ pc' : BitVec 64,
              iprop(⌜s'.status = .Running ∧ s'.pc = pc' ∧ s'.dit = s.dit ∧
                     Pdelta (Arm64.stepEffects Program.pureMem s s')⌝ ∗
                    StateInterpOom allowOom s' ∗ Q pc')) := by
    intro allowOom s hPm hrun hpc hdit s' hmstep
    have hfetch_pre :
        iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(⌜Program.pureMem.fetchState s = some inst⌝ ∗
          (StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb))) := by
      refine assert_pure_l ?_
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine (Iris.BI.sep_mono (stateInterpOom_ownFrag_rel_va_sig (allowOom := allowOom) s
        (fragCodeAt pc (leBytes32 word))) .rfl).trans ?_
      refine pure_sep_elim_l fun ⟨_, _, hrel_code⟩ => ?_
      apply Iris.BI.pure_intro
      exact fetchState_of_fragCodeAt_word (bf := Iris.UORA.unit) hpc halign hdec (by
        rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
        exact machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_code)
    refine hfetch_pre.trans (pure_sep_elim_l fun hfetch => ?_)
    have hdelta_eq : Arm64.stepEffects Program.pureMem s s' = .pc pc :: instEffects s s' inst := by
      unfold Arm64.stepEffects; rw [hfetch, hpc]
    rw [hdelta_eq, step_pureMem_non_svc_eq hfetch h_not_svc hmstep]
    have hdrop :
        iprop(StateInterpOom allowOom s ∗ ownFrag (fragCodeAt pc (leBytes32 word)) ∗ ownFrag (fragRegs rb)) ⊢
        iprop(StateInterpOom allowOom s ∗ ownFrag (fragRegs rb)) :=
      Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right
    refine hdrop.trans ?_
    refine (assert_pure_l (stateInterpOom_ownFrag_rel_va_sig (allowOom := allowOom) s (fragRegs rb))).trans ?_
    refine pure_sep_elim_l fun ⟨hva, _, hrel_rb⟩ => ?_
    refine (assert_pure_l (stateInterpOom_ownFrag_inv (allowOom := allowOom) s (fragRegs rb))).trans ?_
    refine pure_sep_elim_l fun hfpcr => ?_
    have hrel0 : MachineRelProp s (fragRegs rb • Iris.UORA.unit) := by
      rw [Iris.ORA.comm, Iris.UORA.unit_left_id]
      exact machineRelPropOomCore_stripOom arm64LinuxCpuView hrel_rb
    have hrb : MachineRegs.ofState s = rb := (exclOptRel_op_some_frame_none hrel0.1).2
    obtain ⟨hst', hpc', hrb', hie', hmem', htpidr', hbrks', hbrk', hphys', hfs', htrace',
      hsa', hsas', hsm', hsp', hexcl', hdit'⟩ := heval s hrun hpc hrb hdit hPm hva hfpcr
    refine (stateInterpOom_ownFrag_bupd_update (allowOom := allowOom)
      (s := s) (s' := execInstPure inst s) (b := fragRegs rb) (b' := fragRegs rb') (fun bf hrel => by
        change arm64LinuxCpuView.stateMem (execInstPure inst s) = arm64LinuxCpuView.stateMem s at hmem'
        change arm64LinuxCpuView.stateTpidr (execInstPure inst s) = arm64LinuxCpuView.stateTpidr s at htpidr'
        change (arm64LinuxCpuView.stateOs (execInstPure inst s)).brkStart = (arm64LinuxCpuView.stateOs s).brkStart at hbrks'
        change (arm64LinuxCpuView.stateOs (execInstPure inst s)).brk = (arm64LinuxCpuView.stateOs s).brk at hbrk'
        change (arm64LinuxCpuView.stateOs (execInstPure inst s)).physMemAvail = (arm64LinuxCpuView.stateOs s).physMemAvail at hphys'
        change (arm64LinuxCpuView.stateOs (execInstPure inst s)).fs = (arm64LinuxCpuView.stateOs s).fs at hfs'
        change (arm64LinuxCpuView.stateOs (execInstPure inst s)).trace = (arm64LinuxCpuView.stateOs s).trace at htrace'
        change (arm64LinuxCpuView.stateOs (execInstPure inst s)).sigActions = (arm64LinuxCpuView.stateOs s).sigActions at hsa'
        change (arm64LinuxCpuView.stateOs (execInstPure inst s)).sigAltStack = (arm64LinuxCpuView.stateOs s).sigAltStack at hsas'
        change (arm64LinuxCpuView.stateOs (execInstPure inst s)).sigMask = (arm64LinuxCpuView.stateOs s).sigMask at hsm'
        change (arm64LinuxCpuView.stateOs (execInstPure inst s)).sigPending = (arm64LinuxCpuView.stateOs s).sigPending at hsp'
        change arm64LinuxCpuView.stateExclFails (execInstPure inst s) = arm64LinuxCpuView.stateExclFails s at hexcl'
        rcases hrel with ⟨hr_regs, hr_tpidr, hr_data, hr_code, hr_anon, hr_brk, hr_phys,
                          hr_fds, hr_fdc, hr_stdin, hr_stdout, hr_stderr, hr_fs,
                          hr_vas, hr_sa, hr_sas, hr_excl, hr_sm, hr_sp, hr_oom, hr_ic⟩
        obtain ⟨hbf_regs, _⟩ := exclOptRel_op_some_frame_none hr_regs
        refine ⟨?_, htpidr' ▸ hr_tpidr, hmem' ▸ hr_data, hmem' ▸ hr_code, hmem' ▸ hr_anon,
                ?_, hphys' ▸ hr_phys, hfs' ▸ hr_fds, hfs' ▸ hr_fdc,
                ?_, ?_, ?_, ?_,
                hmem' ▸ hr_vas, hsa' ▸ hr_sa, hsas' ▸ hr_sas, hexcl' ▸ hr_excl,
                hsm' ▸ hr_sm, hsp' ▸ hr_sp, hr_oom,
                ⟨fun a ag hag => Nat.le_trans (hr_ic.1 a ag hag) (execInstPure_icache_rank_mono inst s a),
                 fun a r hr => by
                   obtain ⟨b, hag, hp, hnlf, hr8, hrank⟩ := hr_ic.2 a r hr
                   refine ⟨b, hag, ?_, ?_, ?_, Nat.le_trans hrank (execInstPure_icache_rank_mono inst s a)⟩
                   · exact hmem' ▸ hp
                   · exact hmem' ▸ hnlf
                   · exact hmem' ▸ hr8⟩⟩
        · show ExclOptRel (fun r => arm64LinuxCpuView.stateRegs (execInstPure inst s) = r)
            ((fragRegsCore rb').regs • bf.regs)
          rw [hbf_regs]; exact hrb'
        · show ExclOptRel (fun p : BitVec 64 × BitVec 64 =>
              (arm64LinuxCpuView.stateOs (execInstPure inst s)).brkStart = p.1 ∧
              (arm64LinuxCpuView.stateOs (execInstPure inst s)).brk = p.2)
            ((fragRegsCore rb').brk • bf.brk)
          rw [hbrks', hbrk']; exact hr_brk
        · have hfs0 : (execInstPure inst s).os.fs = s.os.fs := hfs'
          show ExclOptRel (StdinViewRel (execInstPure inst s).os bf.stdout) bf.stdin
          change ExclOptRel (StdinViewRel s.os bf.stdout) bf.stdin at hr_stdin
          cases h : bf.stdin with
          | none => trivial
          | some e => rw [h] at hr_stdin; cases e with
            | invalid => exact False.elim hr_stdin
            | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdinViewRel, hfs0] using hr_stdin
        · have hfs0 : (execInstPure inst s).os.fs = s.os.fs := hfs'
          have htr0 : (execInstPure inst s).os.trace = s.os.trace := htrace'
          show ExclOptRel (StdoutViewRel (execInstPure inst s).os bf.stderr) bf.stdout
          change ExclOptRel (StdoutViewRel s.os bf.stderr) bf.stdout at hr_stdout
          cases h : bf.stdout with
          | none => trivial
          | some e => rw [h] at hr_stdout; cases e with
            | invalid => exact False.elim hr_stdout
            | excl v => rcases v with ⟨v⟩; cases v <;> simpa [ExclOptRel, StdoutViewRel, hfs0, htr0] using hr_stdout
        · have hfs0 : (execInstPure inst s).os.fs = s.os.fs := hfs'
          have htr0 : (execInstPure inst s).os.trace = s.os.trace := htrace'
          show ExclOptRel (StderrViewRel (execInstPure inst s).os) bf.stderr
          change ExclOptRel (StderrViewRel s.os) bf.stderr at hr_stderr
          cases h : bf.stderr with
          | none => trivial
          | some e => rw [h] at hr_stderr; cases e with
            | invalid => exact False.elim hr_stderr
            | excl v => rcases v with ⟨v⟩; cases v with
              | inChannel => trivial
              | batch _ => simpa [ExclOptRel, StderrViewRel, hfs0, htr0] using hr_stderr
        · have hfs0 : (execInstPure inst s).os.fs = s.os.fs := hfs'
          change DfracAgreePredOptRel (FsViewRel (execInstPure inst s).os) bf.fsEntries
          change DfracAgreePredOptRel (FsViewRel s.os) bf.fsEntries at hr_fs
          cases h : bf.fsEntries with
          | none => trivial
          | some p =>
            rw [h] at hr_fs
            obtain ⟨hdq, v, hag, hv⟩ := hr_fs
            refine ⟨hdq, v, hag, ?_⟩
            cases v <;> simpa [FsViewRel, hfs0] using hv)
      (fun h => hmem' ▸ h)
      (execInstPure_sigStateInv _ hst')
      (fun h => (execInstPure_fpcr_eq inst h_not_msr_fpcr).trans h)).trans ?_
    apply Iris.BIUpdate.mono
    refine (Iris.BI.exists_intro_trans nextPc ?_).trans Iris.BI.or_intro_r
    refine pure_sep_intro_l ⟨hst', hpc', hdit', hie'⟩ ?_
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l rfl .rfl)
  unfold ExecAtEffMemRaw
  apply Iris.BI.and_intro
  · unfold ExecAtEffMemStrictRaw
    refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
      Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff0 =>
      Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun synced =>
      Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro; refine Iris.BI.sep_symm.trans (pure_sep_elim_l fun hPm => ?_)
    apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
    refine step_exec_eff_frag_raw_core_at arm64EffArch box horizon tr eff0 memCap synced s
      step_pureMem_exists_of_running heff fun hrun hpc hdit s' hmstep => ?_
    refine (hstep false s hPm hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
    exact Iris.BI.or_elim (Iris.BI.pure_elim' fun ⟨hf, _⟩ => by cases hf) .rfl
  · apply Iris.BI.and_intro
    · unfold ExecAtEffMemOomRaw
      refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun dmBox =>
        Iris.BI.forall_intro fun eff0 =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro; refine Iris.BI.sep_symm.trans (pure_sep_elim_l fun hPm => ?_)
      apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
      refine step_exec_eff_frag_oom_core_at arm64EffArch oomBox dmBox eff0 memCap s
        step_pureMem_exists_of_running heff fun hrun hpc hdit s' hmstep => ?_
      refine (hstep true s hPm hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.or_elim ((Iris.BI.pure_mono And.right).trans Iris.BI.or_intro_l) Iris.BI.or_intro_r
    · unfold ExecAtEffMemOomPartialRaw
      refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
        Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun eff0 =>
        Iris.BI.forall_intro fun memCap => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro; refine Iris.BI.sep_symm.trans (pure_sep_elim_l fun hPm => ?_)
      apply Iris.BI.wand_intro; apply Iris.BI.wand_intro
      refine step_exec_eff_frag_oom_partial_core_at arm64EffArch box horizon tr eff0 memCap s
        step_pureMem_exists_of_running heff fun hrun hpc hdit s' hmstep => ?_
      refine (hstep true s hPm hrun hpc hdit s' hmstep).trans (Iris.BIUpdate.mono ?_)
      exact Iris.BI.or_elim ((Iris.BI.pure_mono (fun ⟨_, hst, _⟩ => hst)).trans Iris.BI.or_intro_l) Iris.BI.or_intro_r

/-- Step any read-only instruction (`s'.mem = s.mem`) using pure memory observations accumulated in
    `Pmem : Memory → Prop` under `ExecAtEffMemRaw`, requiring zero live `ptsTo` fragments. -/
theorem execAtEffMemRaw_step_read_only_frag {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {Pmem : Memory → Prop}
    {fPre fPost : EffFrag}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffFragStep Pdelta Pdit id fPre fPost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit → Pmem s.mem →
      let s' := execInstPure inst s
      s'.status = .Running ∧ s'.pc = nextPc ∧ MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧ s'.physMemAvail = s.physMemAvail ∧ s'.fs = s.fs ∧
      s'.trace = s.trace ∧ s'.sigActions = s.sigActions ∧ s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧ s'.sigPending = s.sigPending ∧ s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h)
    (h_not_msr_fpcr : ∀ rt, inst ≠ .sysReg false 0x5a20#15 rt := by intro rt h; cases h) :
    iprop(ownFrag (fragCodeAt pc (leBytes32 word)) ∗
      ownEffFrag fPre ∗ ownFrag (fragRegs rb) ∗
      ((ownEffFrag fPost ∗ ownFrag (fragRegs rb')) -∗ ExecAtEffRaw onExit nextPc)) ⊢
      ExecAtEffMemRaw onExit pc Pmem :=
  execAtEffMemRaw_step_read_only_frag_va halign hdec heff
    (fun s hr hp hrb hd hpm _ _ => heval s hr hp hrb hd hpm) h_not_svc h_not_msr_fpcr

end AtomSep

end
