/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import X86.Trusted.Linux.Program
public import X86.Trusted.Linux.Effects
public import X86.Trusted.Process.Loader
public import X86.Trusted.Process.MtSemantics

/-!
# Unified Multi-Threaded Whole-Binary x86-64 ELF Process Semantics (`X86.Trusted.Process.Semantics`)

Instantiates `AsmCore.Process.Machine` **once** for x86-64 Linux (`x86MachineFor cpu` / `x86Machine`
over unified `MtState`, `MtStepU`, `MtSteps`, `MtStepReaches`, `MtStepsTrace`, and demonic
`MtStepReachesTrace` with `X86.Effect`) and exports whole-binary specification abbreviations
(`ElfRunsTo`, `ElfPartialRunsTo`, `ElfCorrect`, `ElfSafe`, and process-level relations
`ProcessTerminatedOutcome`, `ProcessExitsWith`, `ProcessExitsWithTrace`, `ProcessPartialRunsTo`,
demonic `ProcessRunsTo`) with optional effect-trace postcondition `tracePost` (defaulting to `True`).

Single-threaded programs and multi-threaded programs execute on the exact same `x86MachineFor`
(`MtState` / `MtStep`). Single-threaded runs simply execute thread `mainTid` without invoking
`SYS_clone`.
-/

@[expose] public section

namespace X86.Process

/-- Unified multi-threaded `AsmCore.Process.Machine` instance for the trusted x86-64 Linux
    user-space model configured with CPU feature profile `cpu`. -/
def x86MachineFor (cpu : CpuProfile) : AsmCore.Process.Machine where
  State            := MtState
  Program          := X86.Program
  defaultProg      := X86.Program.pureMem
  Step             := MtStepU
  Steps            := MtSteps
  StepReaches      := MtStepReaches
  Effect           := X86.Effect
  StepsTrace       := MtStepsTrace
  StepReachesTrace := MtStepReachesTrace
  statusOf         := MtState.procStatus
  osOf             := MtState.toLinuxOsState
  parseElf         := X86.Process.parseElf
  loadState        := fun img inputs => (X86.Process.loadState img inputs cpu).map MtState.ofSingle
  inputsValid      := X86.Process.ProcessInputs.Valid

/-- Baseline unified multi-threaded x86-64 `AsmCore.Process.Machine` instance
    (`CpuProfile.baseline`). -/
def x86Machine : AsmCore.Process.Machine := x86MachineFor .baseline

/-- State `msf` has terminated normally (`.Exited`) or by fatal signal (`.Signaled`) with
    outcome `out`. -/
abbrev ProcessTerminatedOutcome (msf : MtState) (out : AsmCore.Process.ProcessOutcome) : Prop :=
  AsmCore.Process.ProcessTerminatedOutcome x86Machine msf out

/-- Execution of `prog` from `ms0` reaches a terminated state `msf` (`.Exited` or `.Signaled`)
    whose observable outcome (`exitCode`, `signal`, `stdout`, `stderr`, `fs`) is `out`. -/
def ProcessExitsWith (prog : Program) (ms0 : MtState) (out : AsmCore.Process.ProcessOutcome) : Prop :=
  ∃ msf,
    MtSteps prog ms0 msf ∧
    ProcessTerminatedOutcome msf out

/-- Trace-recording variant of `ProcessExitsWith`: execution of `prog` from `ms0` reaches a
    terminated state `msf` whose observable outcome is `out` and whose emitted effect trace is
    `tr`. -/
abbrev ProcessExitsWithTrace (prog : Program) (ms0 : MtState)
    (out : AsmCore.Process.ProcessOutcome) (tr : List X86.Effect) : Prop :=
  AsmCore.Process.ProcessExitsWith x86Machine prog ms0 out tr

/-- Step-safety / partial correctness of `prog` from `ms0`. -/
abbrev ProcessPartialRunsTo (prog : Program) (ms0 : MtState)
    (post : AsmCore.Process.ProcessOutcome → Prop)
    (oom : MtState → Prop := fun _ => False)
    (tracePost : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop := fun _ _ => True)
    (always : MtState → List X86.Effect → Prop := fun _ _ => True) : Prop :=
  AsmCore.Process.ProcessPartialRunsTo x86Machine prog ms0 post oom tracePost always

/-- Total correctness (demonic reachability, `MtStepReachesTrace`) of `prog` from `ms0`. -/
abbrev ProcessRunsTo (prog : Program) (ms0 : MtState)
    (post : AsmCore.Process.ProcessOutcome → Prop)
    (oom : MtState → Prop := fun _ => False)
    (tracePost : AsmCore.Process.ProcessOutcome → List X86.Effect → Prop := fun _ _ => True) : Prop :=
  AsmCore.Process.ProcessRunsTo x86Machine prog ms0 post oom tracePost

/-- Whole-binary total-correctness specification over raw static x86-64 ELF64 `ET_EXEC` bytes,
    universally quantified over every CPU feature profile `cpu` satisfying `cpuPre` (default
    `CpuProfile.Valid`). Parsing `elfBytes` holds unconditionally outside the quantifiers. -/
def ElfRunsTo (elfBytes : List (BitVec 8))
    (pre : AsmCore.Process.ProcessInputs → Prop)
    (post : AsmCore.Process.ProcessInputs → AsmCore.Process.ProcessOutcome → Prop)
    (oom : AsmCore.Process.ProcessInputs → MtState → Prop := fun _ _ => False)
    (prog : Program := Program.pureMem)
    (tracePost : AsmCore.Process.ProcessInputs → AsmCore.Process.ProcessOutcome → List X86.Effect → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ img,
    parseElf elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        ∃ s0, loadState img inputs cpu = .ok s0 ∧
          ProcessRunsTo prog (MtState.ofSingle s0) (post inputs) (oom inputs) (tracePost inputs)

/-- Whole-binary partial-correctness specification over raw static x86-64 ELF64 `ET_EXEC` bytes,
    universally quantified over every CPU feature profile `cpu` satisfying `cpuPre` (default
    `CpuProfile.Valid`). -/
def ElfPartialRunsTo (elfBytes : List (BitVec 8))
    (pre : AsmCore.Process.ProcessInputs → Prop)
    (post : AsmCore.Process.ProcessInputs → AsmCore.Process.ProcessOutcome → Prop)
    (oom : AsmCore.Process.ProcessInputs → MtState → Prop := fun _ _ => False)
    (prog : Program := Program.pureMem)
    (tracePost : AsmCore.Process.ProcessInputs → AsmCore.Process.ProcessOutcome → List X86.Effect → Prop := fun _ _ _ => True)
    (always : AsmCore.Process.ProcessInputs → MtState → List X86.Effect → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ img,
    parseElf elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        ∃ s0, loadState img inputs cpu = .ok s0 ∧
          ProcessPartialRunsTo prog (MtState.ofSingle s0) (post inputs) (oom inputs)
            (tracePost inputs) (always inputs)

/-- Whole-binary functional correctness: exits cleanly with status `0` and satisfies `post` across
    all CPU feature profiles satisfying `cpuPre` (default `CpuProfile.Valid`). -/
abbrev ElfCorrect (elfBytes : List (BitVec 8))
    (pre : AsmCore.Process.ProcessInputs → Prop)
    (post : AsmCore.Process.ProcessInputs → AsmCore.Process.ProcessOutcome → Prop)
    (prog : Program := Program.pureMem)
    (minPhysMem : AsmCore.Process.ProcessInputs → Nat := fun _ => 2 ^ 30)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ElfRunsTo elfBytes
    (fun inputs => inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs)
    (fun inputs out => out.exitCode = 0#64 ∧ out.signal = none ∧ post inputs out)
    (oom := fun _ _ => False) (prog := prog) (cpuPre := cpuPre)

/-- Whole-binary safety and clean exit (`ElfCorrect` with a trivial postcondition). -/
abbrev ElfSafe (elfBytes : List (BitVec 8))
    (pre : AsmCore.Process.ProcessInputs → Prop := ProcessInputs.Valid)
    (prog : Program := Program.pureMem)
    (minPhysMem : AsmCore.Process.ProcessInputs → Nat := fun _ => 2 ^ 30)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ElfCorrect elfBytes pre (fun _ _ => True) (prog := prog) (minPhysMem := minPhysMem)
    (cpuPre := cpuPre)

end X86.Process
