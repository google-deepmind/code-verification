/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
import Arm64.Trusted.Syscalls.Kernel.Exit
import Arm64.Trusted.Syscalls.Kernel.Sys

/-!
# Single-Thread Compatibility Bridge (`ProofLib.Process.MtCompat`)

- **Layer / Role**: Untrusted verification bridge (`ProofLib:Proof`, 0 TCB edits).
- **Purpose & Key Exports**: Bridges single-threaded `Arm64.State` / `Arm64.Step` /
  `Arm64.StepsTrace` / `Arm64.StepReachesTrace` proofs into the unified multi-threaded
  `arm64Machine` (`MtState`, `MtStep`, `MtStepsTrace`, `MtStepReachesTrace`) without changing
  existing single-threaded proofs:
  1. `singleArm64Machine` and `SingleProcess*` / `SingleElf*`: untrusted single-threaded process
     abbreviations over `Arm64.State` matching the unified `arm64Machine` specifications.
  2. `single_to_mt_stepEffects`: exact per-step `List Effect` equality (`mtStepEffects = stepEffects`).
  3. `single_to_mt_stepReachesTrace` & `single_to_mt_stepReachesTrace_prog`: trace-preserving
     demonic reachability lifting (`Arm64.StepReachesTrace → MtStepReachesTrace`) for
     `Program.pureMem` and for any `prog` with `prog.threading = .singleThread`.
  4. `mt_to_single_stepsTrace` & `mt_to_single_stepsTrace_prog`: backward multi-step trace
     simulation (`MtStepsTrace → ∃ sf, IsSingleThreadOf msf sf ∧ Arm64.StepsTrace`) for
     `ProcessPartialRunsTo`, `ProcessExitsWithTrace`, and `ElfSyscallEquiv`.
  5. `single_to_mt_processRunsTo`, `single_to_mt_processPartialRunsTo`,
     `mt_to_single_processExitsWithTrace`, `single_to_mt_elfRunsTo`, and
     `single_to_mt_elfPartialRunsTo` (plus `_prog` variants for `prog.threading = .singleThread`).
  6. Unconditional monitored lifting (`arm64ExclMonReady`, `arm64ExclMonNext`,
     `IsSingleThreadMonOf`, `mt_to_single_step_mon_{pureMem,prog}`,
     `single_to_mt_step_mon_{pureMem,prog}`, `MonStepReachesTrace`,
     `mon_to_mt_stepReachesTrace_{pureMem,prog}`, and `mon_to_mt_stepsTrace_inv_{pureMem,prog}`)
     that tracks the local exclusive monitor occupancy bit `mon : Bool` (`ts.exclMon.isSome`)
     with zero external `ExclMonReady` side-condition.

Single-threaded `Arm64.execInstPure` does not track a local exclusive reservation monitor
(`ExclMonitor`), whereas multi-threaded semantics invalidates reservations across threads.
Accordingly, legacy lifting requires `ExclMonReady` (discharged trivially via
`exclMonReady_of_noLlscStore` for binaries without `STXR`/`STXP`), while the monitored lifting
theorems track `ts.exclMon.isSome` directly via `arm64ExclMonReady` / `arm64ExclMonNext`.
-/

set_option autoImplicit false

public section

namespace Arm64.Process

open Arm64

/-! ## 1. Single-Thread Machine Helpers, Embedding Invariant, & `ExclMonitor` Side-Condition -/

/-- Untrusted single-threaded `AsmCore.Process.Machine` over `Arm64.State` (`Arm64.Step`,
    `Arm64.StepsTrace`, `Arm64.StepReachesTrace`), used to lift existing single-threaded
    proofs to the unified multi-threaded `arm64Machine`. -/
abbrev singleArm64Machine : AsmCore.Process.Machine where
  State := Arm64.State
  Program := Arm64.Program
  defaultProg := Program.pureMem
  Step := Arm64.Step
  Steps := Arm64.Steps
  StepReaches := Arm64.StepReaches
  Effect := Arm64.Effect
  StepsTrace := Arm64.StepsTrace
  StepReachesTrace := Arm64.StepReachesTrace
  statusOf := fun s => s.status
  osOf := fun s => s.os
  parseElf := ElfImage.parse
  loadState := fun img inputs => img.loadState inputs
  inputsValid := ProcessInputs.Valid

/-- Single-threaded `ProcessTerminatedOutcome` over `Arm64.State`. -/
abbrev SingleProcessTerminatedOutcome (sf : Arm64.State) (out : ProcessOutcome) : Prop :=
  AsmCore.Process.ProcessTerminatedOutcome singleArm64Machine sf out

/-- Single-threaded `ProcessExitsWithTrace` over `Arm64.State` / `Arm64.StepsTrace`. -/
abbrev SingleProcessExitsWithTrace (prog : Program) (s0 : Arm64.State)
    (out : ProcessOutcome) (tr : List Effect) : Prop :=
  AsmCore.Process.ProcessExitsWith singleArm64Machine prog s0 out tr

/-- Single-threaded `ProcessRunsTo` over `Arm64.State` / `Arm64.StepReachesTrace`. -/
abbrev SingleProcessRunsTo (prog : Program) (s0 : Arm64.State)
    (post : ProcessOutcome → Prop)
    (oom : Arm64.State → Prop := fun _ => False)
    (tracePost : ProcessOutcome → List Effect → Prop := fun _ _ => True) : Prop :=
  AsmCore.Process.ProcessRunsTo singleArm64Machine prog s0 post oom tracePost

/-- Single-threaded `ProcessPartialRunsTo` over `Arm64.State` / `Arm64.StepsTrace`. -/
abbrev SingleProcessPartialRunsTo (prog : Program) (s0 : Arm64.State)
    (post : ProcessOutcome → Prop)
    (oom : Arm64.State → Prop := fun _ => False)
    (tracePost : ProcessOutcome → List Effect → Prop := fun _ _ => True) : Prop :=
  AsmCore.Process.ProcessPartialRunsTo singleArm64Machine prog s0 post oom tracePost

/-- Single-threaded `ElfRunsTo` over `Arm64.State`, universally quantified over `cpu : CpuProfile`
    satisfying `cpuPre` (default `CpuProfile.Valid`) and consistent `AT_HWCAP`/`AT_HWCAP2`. -/
@[expose] def SingleElfRunsTo (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → Arm64.State → Prop := fun _ _ => False)
    (prog : Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0, img.loadState inputs cpu = .ok s0 ∧
            SingleProcessRunsTo prog s0 (post inputs) (oom inputs) (tracePost inputs)

/-- Single-threaded `ElfPartialRunsTo` over `Arm64.State`, universally quantified over
    `cpu : CpuProfile` satisfying `cpuPre` (default `CpuProfile.Valid`). -/
@[expose] def SingleElfPartialRunsTo (elfBytes : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (post : ProcessInputs → ProcessOutcome → Prop)
    (oom : ProcessInputs → Arm64.State → Prop := fun _ _ => False)
    (prog : Program := Program.pureMem)
    (tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop := fun _ _ _ => True)
    (cpuPre : CpuProfile → Prop := CpuProfile.Valid) : Prop :=
  ∃ img,
    ElfImage.parse elfBytes = .ok img ∧
    ∀ cpu, cpuPre cpu →
      ∀ inputs, pre inputs →
        cpu.AuxvConsistent inputs.init.auxv →
          ∃ s0, img.loadState inputs cpu = .ok s0 ∧
            SingleProcessPartialRunsTo prog s0 (post inputs) (oom inputs) (tracePost inputs)

/-- Exact 1-thread correspondence between a multi-threaded state `ms` and a single-threaded
    `Arm64.State` `s`: only `mainTid = 1` exists, it is not blocked on `futex`, its shared
    process state matches `SharedState.ofSingle s`, and projecting it yields `s`. -/
@[expose] def IsSingleThreadOf (ms : MtState) (s : Arm64.State) : Prop :=
  ∃ ts,
    ms.threads mainTid = some ts ∧
    (∀ t, t ≠ mainTid → ms.threads t = none) ∧
    ms.shared = SharedState.ofSingle s ∧
    ms.toThreadSingle ts = s ∧
    ts.futexWait = none ∧
    ts.sigTrampolineDepth = 0

/-- Architectural well-formedness predicate for LL/SC store-exclusives (`STXR*`/`STXP*`):
    whenever thread `ts` is about to execute `stxr`/`stxp`, its local exclusive monitor
    already holds the matching `(ea, size)` reservation (i.e., it was preceded by a matching
    `LDXR`/`LDXP` with no intervening `CLREX`). Trivially satisfied by any binary that uses
    LSE atomics (`CAS`, `LDADD`, `SWP`) or no LL/SC instructions at all. -/
@[expose] def ExclMonReady (ms : MtState) (s : Arm64.State) : Prop :=
  ∀ ts, ms.threads mainTid = some ts →
    match Program.pureMem.fetchState s with
    | some (.stxr sz _ _ rn _) => ts.exclMon = some ⟨s.readReg64 rn, sz.bytes⟩
    | some (.stxp sz _ _ rn _ _) => ts.exclMon = some ⟨s.readReg64 rn, 2 * sz.bytes⟩
    | _ => True

/-- Predicate that a binary's single-threaded execution never executes an `stxr`/`stxp`
    instruction (automatically satisfied by LSE-only and non-atomic binaries). -/
@[expose] def NoLlscStore (s : Arm64.State) : Prop :=
  match Program.pureMem.fetchState s with
  | some (.stxr ..) => False
  | some (.stxp ..) => False
  | _ => True

theorem exclMonReady_of_noLlscStore {ms : MtState} {s : Arm64.State}
    (h : NoLlscStore s) : ExclMonReady ms s := by
  intro ts _
  unfold NoLlscStore at h
  cases hfetch : Program.pureMem.fetchState s with
  | none => trivial
  | some inst =>
    rw [hfetch] at h
    cases inst <;> first | exact False.elim h | trivial

theorem isSingleThreadOf_ofSingle (s : Arm64.State) :
    IsSingleThreadOf (MtState.ofSingle s) s := by
  refine ⟨ThreadState.ofSingle s, ?_, ?_, rfl, ?_, rfl, rfl⟩
  · simp [MtState.ofSingle]
  · intro t ht
    simp [MtState.ofSingle, ht]
  · cases s with
    | mk regs vregs sp pc pstate mem tpidrEl0 fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os =>
      cases os
      rfl

/-- Single-thread signal invariant preserved across every `Arm64.Step Program.pureMem` from
    `ElfImage.loadState`: every pending signal bit is currently masked, and only `SIGABRT_MASK`
    can ever be queued in `s.os.sigPending`. Under `IsSingleThreadOf ms s`, this guarantees zero
    deliverable standard POSIX signals (`deliverableStdSigs ms ts = 0#64`). -/
@[expose] def SingleSigInv (s : Arm64.State) : Prop :=
  (s.os.sigPending &&& ~~~s.os.sigMask) = 0#64 ∧
  (s.os.sigPending &&& ~~~SIGABRT_MASK) = 0#64

theorem singleSigInv_of_sigPending_zero {s : Arm64.State} (h : s.os.sigPending = 0#64) :
    SingleSigInv s := by
  refine ⟨?_, ?_⟩ <;> rw [h, BitVec.zero_and]

private theorem sigabrt_getLsbD_false_of_ne5 {i : Nat} (hi : i < 64) (hne : i ≠ 5) :
    SIGABRT_MASK.getLsbD i = false := by
  unfold SIGABRT_MASK; revert i hi hne; decide

private theorem singleSigInv_bv_deliverable {p m : BitVec 64}
    (h1 : (p &&& ~~~m) = 0#64) (h2 : (p &&& ~~~SIGABRT_MASK) = 0#64) :
    ((p ||| 0#64) &&& ~~~(m &&& ~~~SIG_UNBLOCKABLE_MASK)) &&& POSIX_STD_SIG_MASK = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1i := congrArg (fun x => x.getLsbD i) h1
  have h2i := congrArg (fun x => x.getLsbD i) h2
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
    hi, decide_true, Bool.true_and, Bool.or_false] at h1i h2i ⊢
  by_cases hp : p.getLsbD i = true
  · rw [hp] at h1i h2i ⊢
    simp only [Bool.true_and] at h1i h2i ⊢
    have hm : m.getLsbD i = true := by cases hm' : m.getLsbD i <;> simp [hm'] at h1i ⊢
    have habrt : SIGABRT_MASK.getLsbD i = true := by
      cases ha : SIGABRT_MASK.getLsbD i <;> simp [ha] at h2i ⊢
    have hi5 : i = 5 :=
      Classical.byContradiction fun hne => by
        rw [sigabrt_getLsbD_false_of_ne5 hi hne] at habrt; cases habrt
    subst hi5
    have hunb : SIG_UNBLOCKABLE_MASK.getLsbD 5 = false := by decide
    rw [hm, hunb]; rfl
  · simp [hp]

theorem deliverableStdSigs_eq_zero_of_isSingle {ms : MtState} {s : Arm64.State} {ts : ThreadState}
    (hsh : ms.shared = SharedState.ofSingle s)
    (hproj : ms.toThreadSingle ts = s)
    (hsig : SingleSigInv s) :
    deliverableStdSigs ms ts = 0#64 := by
  have hsp_sh : ms.shared.sharedSigPending = 0#64 := by rw [hsh]; rfl
  have hos : (ms.toThreadSingle ts).os = s.os := congrArg CpuState.os hproj
  have hsp : ts.sigPending = s.os.sigPending := by rw [← hos]; rfl
  have hsm : ts.sigMask = s.os.sigMask := by rw [← hos]; rfl
  unfold deliverableStdSigs effectiveSigMask
  rw [hsp_sh, hsp, hsm]
  exact singleSigInv_bv_deliverable hsig.1 hsig.2

theorem hasDeliverableSig_false_of_isSingle {ms : MtState} {s : Arm64.State} {ts : ThreadState}
    (hsh : ms.shared = SharedState.ofSingle s)
    (hproj : ms.toThreadSingle ts = s)
    (hsig : SingleSigInv s) :
    hasDeliverableSig ms ts = false := by
  unfold hasDeliverableSig
  rw [deliverableStdSigs_eq_zero_of_isSingle hsh hproj hsig]
  rfl

theorem isDeliverableSig_false_of_isSingle {ms : MtState} {s : Arm64.State} {ts : ThreadState}
    (sig : BitVec 32)
    (hsh : ms.shared = SharedState.ofSingle s)
    (hproj : ms.toThreadSingle ts = s)
    (hsig : SingleSigInv s) :
    isDeliverableSig ms ts sig = false := by
  unfold isDeliverableSig
  rw [deliverableStdSigs_eq_zero_of_isSingle hsh hproj hsig, BitVec.zero_and]
  simp

/-- Local exclusive-monitor readiness side-condition tracked by a single boolean `mon : Bool`
    (`ts.exclMon.isSome`): `STXR`/`STXP` require an active local reservation (`mon = true`). -/
@[expose] def arm64ExclMonReady (prog : Program) (s : Arm64.State) (mon : Bool) : Prop :=
  match prog.fetchState s with
  | some (.stxr ..) => mon = true
  | some (.stxp ..) => mon = true
  | _ => True

/-- Exact single-thread transition function for the local exclusive monitor occupancy bit
    `ts.exclMon.isSome` matching `execThreadPure`, `MtSvcStep`, and `MtStep.halt_unmapped`. -/
@[expose] def arm64ExclMonNext (prog : Program) (s s' : Arm64.State) (mon : Bool) : Bool :=
  match prog.fetchState s with
  | some (.ldxr ..) | some (.ldxp ..) => s'.status == .Running
  | some (.stxr ..) | some (.stxp ..) => false
  | some (.barrier _ op2) => if op2 == 2#3 then false else mon
  | some (.system isHvc imm) => if !isHvc && imm == 0#16 then false else mon
  | none => false
  | some _ => mon

/-- Compatibility wrapper for 1-thread correspondence (retained with its `_mon : Bool`
    parameter for downstream signatures; `Arm64.State` now tracks `exclMon` natively so
    `IsSingleThreadOf ms s` already enforces `ts.exclMon = s.exclMon`). -/
@[expose] def IsSingleThreadMonOf (ms : MtState) (s : Arm64.State) (_mon : Bool) : Prop :=
  IsSingleThreadOf ms s ∧ True

theorem isSingleThreadMonOf_ofSingle (s : Arm64.State) :
    IsSingleThreadMonOf (MtState.ofSingle s) s false :=
  ⟨isSingleThreadOf_ofSingle s, trivial⟩

theorem arm64ExclMonReady_true (prog : Program) (s : Arm64.State) :
    arm64ExclMonReady prog s true := by
  unfold arm64ExclMonReady
  cases prog.fetchState s with
  | none => trivial | some inst => cases inst <;> trivial

@[simp] theorem arm64ExclMonReady_of_fetch_none {prog : Program} {s : Arm64.State} {mon : Bool}
    (h : prog.fetchState s = none) : arm64ExclMonReady prog s mon := by
  simp [arm64ExclMonReady, h]

theorem arm64ExclMonReady_of_not_stx {prog : Program} {s : Arm64.State} {inst : Instr} {mon : Bool}
    (hfetch : prog.fetchMem s.mem s.pc = some inst)
    (hstxr : ∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt)
    (hstxp : ∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2) :
    arm64ExclMonReady prog s mon := by
  unfold arm64ExclMonReady CpuProgram.fetchState
  by_cases hs : (!s.allIcacheSynced s.pc 4) = true
  · simp [hs]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, hfetch]
    cases inst with
    | stxr sz rel rs rn rt => exact False.elim (hstxr sz rel rs rn rt rfl)
    | stxp sz rel rs rn rt rt2 => exact False.elim (hstxp sz rel rs rn rt rt2 rfl)
    | _ => trivial

theorem arm64ExclMonReady_of_noLlscStore {prog : Program} {s : Arm64.State} {mon : Bool}
    (h : NoLlscStore s) : arm64ExclMonReady prog s mon := by
  unfold NoLlscStore at h; unfold arm64ExclMonReady
  cases hfetch : prog.fetchState s with
  | none => trivial
  | some inst =>
    have hf : Program.pureMem.fetchState s = some inst := hfetch
    rw [hf] at h; cases inst <;> first | exact False.elim h | trivial

@[simp] theorem arm64ExclMonNext_ldxr {prog : Program} {s s' : Arm64.State} {mon : Bool}
    {sz acq rn rt} (h : prog.fetchState s = some (.ldxr sz acq rn rt)) :
    arm64ExclMonNext prog s s' mon = (s'.status == .Running) := by simp [arm64ExclMonNext, h]
@[simp] theorem arm64ExclMonNext_ldxp {prog : Program} {s s' : Arm64.State} {mon : Bool}
    {sz acq rn rt rt2} (h : prog.fetchState s = some (.ldxp sz acq rn rt rt2)) :
    arm64ExclMonNext prog s s' mon = (s'.status == .Running) := by simp [arm64ExclMonNext, h]
@[simp] theorem arm64ExclMonNext_stxr {prog : Program} {s s' : Arm64.State} {mon : Bool}
    {sz rel rs rn rt} (h : prog.fetchState s = some (.stxr sz rel rs rn rt)) :
    arm64ExclMonNext prog s s' mon = false := by simp [arm64ExclMonNext, h]
@[simp] theorem arm64ExclMonNext_stxp {prog : Program} {s s' : Arm64.State} {mon : Bool}
    {sz rel rs rn rt rt2} (h : prog.fetchState s = some (.stxp sz rel rs rn rt rt2)) :
    arm64ExclMonNext prog s s' mon = false := by simp [arm64ExclMonNext, h]
@[simp] theorem arm64ExclMonNext_barrier {prog : Program} {s s' : Arm64.State} {mon : Bool}
    {crm op2} (h : prog.fetchState s = some (.barrier crm op2)) :
    arm64ExclMonNext prog s s' mon = (if op2 == 2#3 then false else mon) := by simp [arm64ExclMonNext, h]
@[simp] theorem arm64ExclMonNext_svc {prog : Program} {s s' : Arm64.State} {mon : Bool}
    (h : prog.fetchState s = some (.system false 0#16)) :
    arm64ExclMonNext prog s s' mon = false := by simp [arm64ExclMonNext, h]
@[simp] theorem arm64ExclMonNext_none {prog : Program} {s s' : Arm64.State} {mon : Bool}
    (h : prog.fetchState s = none) :
    arm64ExclMonNext prog s s' mon = false := by simp [arm64ExclMonNext, h]

theorem arm64ExclMonNext_of_preserve {prog : Program} {s s' : Arm64.State} {inst : Instr}
    {mon : Bool} (hfetch : prog.fetchState s = some inst)
    (hldxr : ∀ sz acq rn rt, inst ≠ .ldxr sz acq rn rt)
    (hldxp : ∀ sz acq rn rt rt2, inst ≠ .ldxp sz acq rn rt rt2)
    (hstxr : ∀ sz rel rs rn rt, inst ≠ .stxr sz rel rs rn rt)
    (hstxp : ∀ sz rel rs rn rt rt2, inst ≠ .stxp sz rel rs rn rt rt2)
    (hclrex : ∀ crm, inst ≠ .barrier crm 2#3)
    (hsvc : inst ≠ .system false 0#16) :
    arm64ExclMonNext prog s s' mon = mon := by
  unfold arm64ExclMonNext; rw [hfetch]
  cases inst with
  | ldxr sz acq rn rt => exact False.elim (hldxr sz acq rn rt rfl)
  | ldxp sz acq rn rt rt2 => exact False.elim (hldxp sz acq rn rt rt2 rfl)
  | stxr sz rel rs rn rt => exact False.elim (hstxr sz rel rs rn rt rfl)
  | stxp sz rel rs rn rt rt2 => exact False.elim (hstxp sz rel rs rn rt rt2 rfl)
  | barrier crm op2 =>
    have hop : (op2 == 2#3) = false := by
      cases h : (op2 == 2#3) with | false => rfl | true => exact False.elim (hclrex crm (by rw [beq_iff_eq.mp h]))
    simp [hop]
  | system isHvc imm =>
    cases isHvc with
    | true => rfl
    | false =>
      have himm : (imm == 0#16) = false := by
        cases h : (imm == 0#16) with | false => rfl | true => exact False.elim (hsvc (by rw [beq_iff_eq.mp h]))
      simp [himm]
  | _ => rfl

theorem procStatus_of_isSingle {ms : MtState} {s : Arm64.State}
    (h : IsSingleThreadOf ms s) :
    ms.procStatus = s.status := by
  rcases h with ⟨_, _, _, hsh, _, _, _⟩
  unfold MtState.procStatus
  rw [hsh]
  unfold SharedState.ofSingle
  cases s.status <;> rfl

theorem toLinuxOsState_of_isSingle {ms : MtState} {s : Arm64.State}
    (h : IsSingleThreadOf ms s) :
    ms.toLinuxOsState = s.os := by
  rcases h with ⟨ts, hmain, _, hsh, hproj, _, _⟩
  unfold MtState.toLinuxOsState AsmCore.Process.toLinuxOsState SharedLinuxState.toLinuxOsState
  rw [hmain, hsh]
  have hos : (ms.toThreadSingle ts).os = s.os := congrArg CpuState.os hproj
  have h1 : ts.sigAltStack = s.os.sigAltStack := by rw [← hos]; rfl
  have h2 : ts.sigMask = s.os.sigMask := by rw [← hos]; rfl
  have h3 : ts.sigPending = s.os.sigPending := by rw [← hos]; rfl
  cases s with
  | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ os =>
    cases os
    simp only [Option.getD_some, SharedState.ofSingle]
    dsimp only at h1 h2 h3
    rw [h1, h2, h3]

theorem terminatedOutcome_of_isSingle {ms : MtState} {s : Arm64.State} {out : ProcessOutcome}
    (h : IsSingleThreadOf ms s) :
    ProcessTerminatedOutcome ms out ↔ SingleProcessTerminatedOutcome s out := by
  unfold ProcessTerminatedOutcome SingleProcessTerminatedOutcome AsmCore.Process.ProcessTerminatedOutcome
  dsimp only [arm64Machine, singleArm64Machine]
  rw [procStatus_of_isSingle h, toLinuxOsState_of_isSingle h]

private theorem single_to_mt_stepEffects_raw {prog : Program} {ms ms' : MtState} {s s' : Arm64.State}
    (his : IsSingleThreadOf ms s) (his' : IsSingleThreadOf ms' s')
    (hsig : prog.threading = .multiThread → SingleSigInv s) :
    mtStepEffects prog ms mainTid ms' = stepEffects prog s s' := by
  rcases his with ⟨ts, hmain, _, hsh, hproj, hawake, hdepth⟩
  rcases his' with ⟨ts', hmain', _, hsh', hproj', _, _⟩
  unfold mtStepEffects
  rw [hmain]
  dsimp only
  rw [hawake, hdepth]
  simp only [Option.isSome_none, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_and,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte, hmain']
  have hnoDeliv : ((prog.threading == .multiThread) && hasDeliverableSig ms ts &&
      isDeliverSigTransition ms ts ts' ms') = false := by
    cases hth : prog.threading with
    | singleThread => rfl
    | multiThread =>
      rw [hasDeliverableSig_false_of_isSingle hsh hproj (hsig hth)]
      rfl
  rw [hnoDeliv]
  simp only [Bool.false_eq_true, ↓reduceIte, hproj, hproj']
  split
  · split
    · rename_i code hge hs'
      have hge' : ms'.shared.groupExit = some (.Exited code) := by
        rw [hsh']; simp [SharedState.ofSingle, hs']
      rw [hge'] at hge; cases hge
    · rfl
  · rfl

/-- Exact per-step effect-trace preservation under `IsSingleThreadMonOf` and `arm64ExclMonReady`. -/
theorem single_to_mt_stepEffects_mon {prog : Program} {ms ms' : MtState} {s s' : Arm64.State}
    {mon : Bool}
    (his : IsSingleThreadMonOf ms s mon) (his' : IsSingleThreadOf ms' s')
    (_hready : arm64ExclMonReady prog s mon)
    (hsig : prog.threading = .multiThread → SingleSigInv s :=
      by intro h; first | cases h | exact ⟨by decide, by decide⟩) :
    mtStepEffects prog ms mainTid ms' = stepEffects prog s s' :=
  single_to_mt_stepEffects_raw his.1 his' hsig

/-- Exact per-step effect-trace preservation under `IsSingleThreadOf` and `ExclMonReady`. -/
theorem single_to_mt_stepEffects {prog : Program} {ms ms' : MtState} {s s' : Arm64.State}
    (his : IsSingleThreadOf ms s) (his' : IsSingleThreadOf ms' s')
    (_hmon : ExclMonReady ms s)
    (hsig : prog.threading = .multiThread → SingleSigInv s :=
      by intro h; first | cases h | exact ⟨by decide, by decide⟩) :
    mtStepEffects prog ms mainTid ms' = stepEffects prog s s' :=
  single_to_mt_stepEffects_raw his his' hsig

/-- Unconditional per-step effect-trace preservation under `IsSingleThreadOf` for any `prog` with
    `prog.threading = .singleThread`. -/
theorem single_to_mt_stepEffects_prog {prog : Program} (hallow : prog.threading = .singleThread)
    {ms ms' : MtState} {s s' : Arm64.State}
    (his : IsSingleThreadOf ms s) (his' : IsSingleThreadOf ms' s') :
    mtStepEffects prog ms mainTid ms' = stepEffects prog s s' :=
  single_to_mt_stepEffects_raw his his' (fun h => by rw [hallow] at h; cases h)

/-! ## 2. Exact Single-Step Lockstep Lemmas -/

private theorem applyThreadSingle_isSingle {ms : MtState} {s s' : Arm64.State} {ts : ThreadState}
    (honly : ∀ t, t ≠ mainTid → ms.threads t = none)
    (hsh : ms.shared = SharedState.ofSingle s)
    (hrun_proc : ms.shared.groupExit = none)
    (newMon : Option ExclMonitor) (hmon : newMon = s'.exclMon) (invOthers : Bool)
    (hdepth : ts.sigTrampolineDepth = 0 := by assumption) :
    IsSingleThreadOf (ms.applyThreadSingle mainTid ts s' newMon invOthers) s' := by
  subst hmon
  let ts' : ThreadState := {
    regs               := s'.regs
    vregs              := s'.vregs
    sp                 := s'.sp
    pc                 := s'.pc
    pstate             := s'.pstate
    tpidrEl0           := s'.tpidrEl0
    fpsr               := s'.fpsr
    fpcr               := s'.fpcr
    tbi0               := s'.tbi0
    dit                := s'.dit
    exclFails          := s'.exclFails
    sve                := s'.sve
    exclMon            := s'.exclMon
    status             := s'.status
    sigAltStack        := s'.os.sigAltStack
    sigMask            := s'.os.sigMask
    sigPending         := s'.os.sigPending
    clearChildTid      := ts.clearChildTid
    futexWait          := none
    sigTrampolineDepth := ts.sigTrampolineDepth
  }
  have hmain' : (ms.applyThreadSingle mainTid ts s' s'.exclMon invOthers).threads mainTid = some ts' := by
    unfold MtState.applyThreadSingle MtState.invalidateOtherMonitors
    cases invOthers <;> simp [ts']
  refine ⟨ts', hmain', ?_, ?_, ?_, rfl, hdepth⟩
  · intro t ht
    unfold MtState.applyThreadSingle MtState.invalidateOtherMonitors
    cases invOthers <;> simp [ht, honly t ht]
  · unfold MtState.applyThreadSingle SharedState.ofSingle
    have hsp0 : ms.shared.toSharedLinuxState.sharedSigPending = 0#64 := by rw [hsh]; rfl
    have hmn0 : ms.shared.toSharedLinuxState.monoNs = none := by rw [hsh]; rfl
    have hio0 : ms.shared.toSharedLinuxState.ioTrace = [] := by rw [hsh]; rfl
    cases hs' : s'.status <;>
      simp [hrun_proc, AsmCore.Process.SharedLinuxState.updateFromLinuxOs, hsp0, hmn0, hio0]
  · unfold MtState.applyThreadSingle MtState.toThreadSingle
    cases s' with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ os =>
      cases os
      rfl

private theorem setThread_isSingle {ms : MtState} {s s' : Arm64.State} {ts' : ThreadState}
    (honly : ∀ t, t ≠ mainTid → ms.threads t = none)
    (hsh : ms.shared = SharedState.ofSingle s)
    (hmem : s'.mem = s.mem)
    (hos : s'.os = s.os)
    (hst : s'.status = s.status)
    (hproj : (ms.setThread mainTid ts').toThreadSingle ts' = s')
    (hawake : ts'.futexWait = none)
    (hdepth : ts'.sigTrampolineDepth = 0 := by assumption) :
    IsSingleThreadOf (ms.setThread mainTid ts') s' := by
  refine ⟨ts', by simp [MtState.setThread], fun t ht => by simp [MtState.setThread, ht, honly t ht],
    ?_, hproj, hawake, hdepth⟩
  have hic : s'.icache = s.icache := by
    have h1 := congrArg CpuState.icache hproj
    rw [← h1]
    change ms.shared.icache = s.icache
    rw [hsh]; rfl
  have hcpu : s'.cpu = s.cpu := by
    have h1 := congrArg CpuState.cpu hproj
    rw [← h1]
    change ms.shared.cpu = s.cpu
    rw [hsh]; rfl
  simp only [MtState.setThread]
  rw [hsh]
  unfold SharedState.ofSingle
  rw [hmem, hic, hcpu, hos, hst]

private theorem exit_isSingle {ms : MtState} {s : Arm64.State} {ts : ThreadState}
    (hmain : ms.threads mainTid = some ts)
    (honly : ∀ t, t ≠ mainTid → ms.threads t = none)
    (hsh : ms.shared = SharedState.ofSingle s)
    (hproj : ms.toThreadSingle ts = s)
    (hawake : ts.futexWait = none)
    (hdepth : ts.sigTrampolineDepth = 0)
    (sve' : SveState) :
    let code := s.readReg64 Reg.x0 &&& 0xff#64
    let ts' : ThreadState := { ts with status := .Exited code, exclMon := none, futexWait := none, sve := sve' }
    let ms' : MtState := {
      ms with
      shared := {
        ms.shared with
        groupExit := some (.Exited code)
      }
      threads := fun t => if t == mainTid then some ts' else ms.threads t
    }
    IsSingleThreadOf ms' { execExit s with exclMon := none, sve := sve' } := by
  have his : IsSingleThreadOf ms s := ⟨ts, hmain, honly, hsh, hproj, hawake, hdepth⟩
  have hto : ms.toLinuxOsState = s.os := toLinuxOsState_of_isSingle his
  have hmem : ms.shared.mem = s.mem := by rw [← hproj]; rfl
  subst hproj
  dsimp only
  let ts' : ThreadState :=
    { ts with
      status := .Exited ((ms.toThreadSingle ts).readReg64 Reg.x0 &&& 0xff#64)
      exclMon := none
      futexWait := none
      sve := sve' }
  have hsp0 : ms.shared.sharedSigPending = 0#64 := by rw [hsh]; rfl
  have hmn0 : ms.shared.monoNs = none := by rw [hsh]; rfl
  have hio0 : ms.shared.ioTrace = [] := by rw [hsh]; rfl
  refine ⟨ts', by simp [ts'], fun t ht => by simp [ht, honly t ht], ?_, rfl, rfl, hdepth⟩
  cases ms with
  | mk sh th =>
    cases sh with
    | mk sl ic cp =>
      cases sl
      simp only [SharedState.ofSingle, SharedLinuxState.ofSingle, SharedLinuxState.ofLinuxOs,
        MtState.toThreadSingle, execExit, AsmCore.execExit, AsmCore.SyscallResult.halt,
        applySyscallResult, CpuState.readReg64, 
        SharedLinuxState.toLinuxOsState] at hsp0 hmn0 hio0 ⊢
      subst hsp0; subst hmn0; subst hio0
      rfl

private theorem applyThreadExec_isSingle {ms : MtState} {s s' : Arm64.State}
    {ts : ThreadState} {inst : Instr}
    (honly : ∀ t, t ≠ mainTid → ms.threads t = none)
    (hsh : ms.shared = SharedState.ofSingle s)
    (hrun_proc : ms.shared.groupExit = none)
    (hdepth : ts.sigTrampolineDepth = 0 := by assumption) :
    IsSingleThreadOf (applyThreadExec ms mainTid ts inst s') s' :=
  applyThreadSingle_isSingle honly hsh hrun_proc s'.exclMon rfl _ hdepth

private theorem evalSvcRel_exclMon {svc : Syscall.SyscallRel} {s s' : Arm64.State}
    (h : evalSvcRel svc s s') : s'.exclMon = none := by
  rcases h with ⟨_, _, _, _, _, hs'⟩
  rw [hs']; rfl

private theorem setThread_isSingle_of_sh {ms : MtState} {s' : Arm64.State} {ts' : ThreadState}
    (honly : ∀ t, t ≠ mainTid → ms.threads t = none)
    (hsh' : ms.shared = SharedState.ofSingle s')
    (hproj : (ms.setThread mainTid ts').toThreadSingle ts' = s')
    (hawake : ts'.futexWait = none)
    (hdepth : ts'.sigTrampolineDepth = 0 := by assumption) :
    IsSingleThreadOf (ms.setThread mainTid ts') s' :=
  ⟨ts', by simp [MtState.setThread], fun t ht => by simp [MtState.setThread, ht, honly t ht],
    hsh', hproj, hawake, hdepth⟩

private theorem standardTable_find_clone :
    Syscall.standardTable.find? (·.1 == SYS_CLONE) = none := rfl

private theorem standardTable_find_exit :
    Syscall.standardTable.find? (·.1 == SYS_EXIT) = some (SYS_EXIT, SvcRel.ofFn execExit) := rfl

private theorem standardTable_find_exit_group :
    Syscall.standardTable.find? (·.1 == SYS_EXIT_GROUP) = some (SYS_EXIT_GROUP, SvcRel.ofFn execExit) := rfl

private theorem standardTable_find_gettid :
    Syscall.standardTable.find? (·.1 == SYS_GETTID) = some (SYS_GETTID, SvcRel.ofFn execGetpid) := rfl

private theorem standardTable_find_set_tid_address :
    Syscall.standardTable.find? (·.1 == SYS_SET_TID_ADDRESS) =
      some (SYS_SET_TID_ADDRESS, SvcRel.ofFn execSetTidAddress) := rfl

private theorem standardTable_find_futex :
    Syscall.standardTable.find? (·.1 == SYS_FUTEX) = some (SYS_FUTEX, SvcRel.ofFn execFutex) := rfl

private theorem standardTable_find_tgkill :
    Syscall.standardTable.find? (·.1 == SYS_TGKILL) = some (SYS_TGKILL, SvcRel.ofFn execTgkill) := rfl

private theorem standardTable_find_rt_sigprocmask :
    Syscall.standardTable.find? (·.1 == SYS_RT_SIGPROCMASK) =
      some (SYS_RT_SIGPROCMASK, SvcRel.ofFn execRtSigprocmask) := rfl

private theorem standardTable_find_rt_sigaction :
    Syscall.standardTable.find? (·.1 == SYS_RT_SIGACTION) =
      some (SYS_RT_SIGACTION, SvcRel.ofFn execRtSigaction) := rfl

private theorem standardTable_find_rt_sigreturn :
    Syscall.standardTable.find? (·.1 == SYS_RT_SIGRETURN) = none := rfl

private theorem wrapSvcState_same_mem_tpidr (s sRaw : Arm64.State) (sve' : SveState)
    (hmem : sRaw.mem = s.mem) (htp : sRaw.tpidrEl0 = s.tpidrEl0)
    (hic : sRaw.icache = s.icache := by rfl)
    (hcpu : sRaw.cpu = s.cpu := by rfl) :
    { wrapSvcState s sRaw with sve := sve' } = { sRaw with exclMon := none, sve := sve' } := by
  unfold wrapSvcState
  cases sRaw with
  | mk regs vregs sp pc pstate mem tpidrEl0 fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os =>
    dsimp only at hmem htp hic hcpu
    subst hmem; subst htp; subst hic; subst hcpu
    dsimp only
    congr 1
    · cases s.mem with
      | mk cells =>
        congr 1; funext a; split <;> rfl
    · funext a
      by_cases h : ((s.mem.perm a).frozen && (s.icache a == .synced)) = true
      · simp only [h, ↓reduceIte]
        have h2 := (Bool.and_eq_true _ _).mp h
        exact (beq_iff_eq.mp h2.2).symm
      · simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem wrapSvcState_same_mem_tpidr_sve (s sRaw : Arm64.State)
    (hmem : sRaw.mem = s.mem) (htp : sRaw.tpidrEl0 = s.tpidrEl0) (hsve : sRaw.sve = s.sve)
    (hic : sRaw.icache = s.icache := by rfl)
    (hcpu : sRaw.cpu = s.cpu := by rfl) :
    { wrapSvcState s sRaw with sve := s.sve } = { sRaw with exclMon := none } := by
  rw [wrapSvcState_same_mem_tpidr s sRaw s.sve hmem htp hic hcpu]
  cases sRaw; dsimp only at hsve; subst hsve; rfl

private theorem writeBytes_frozen_cell_eq (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hcw : m.canWrite addr bs.length = true) (a : BitVec 64) (hfr : (m.perm a).frozen = true) :
    (m.writeBytes addr bs).cells a = m.cells a := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw
    have hne : a ≠ addr := by
      rintro rfl
      cases hp : m.perm a with
      | none => simp [hp] at hfr
      | some p =>
        simp only [hp, Option.frozen, Perm.frozen, Option.w, Bool.and_eq_true, Bool.not_eq_true'] at hfr hcw
        rw [hcw.1.1] at hfr
        cases hfr.2
    have hcell : (m.write8 addr b).cells a = m.cells a := by
      simp [Mem.write8, hne]
    have hperm : ∀ x, (m.write8 addr b).perm x = m.perm x := fun x => by
      by_cases hx : x = addr
      · subst hx
        unfold Mem.write8 Mem.perm
        dsimp only
        simp only [↓reduceIte]
        cases m.cells x with
        | none => rfl
        | some c =>
          cases c with
          | mk pv byte =>
            cases pv with
            | none => rfl
            | some p => rfl
      · simp [Mem.write8, Mem.perm, hx]
    have hcw' : (m.write8 addr b).canWrite (addr + 1#64) rest.length = true := by
      have hall : ∀ (k : Nat) (base : BitVec 64),
          m.allPerm (fun p => p.w && !p.x) base k = true →
          (m.write8 addr b).allPerm (fun p => p.w && !p.x) base k = true := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k' ihk =>
          intro base hk
          simp only [Mem.allPerm, Bool.and_eq_true] at hk ⊢
          exact ⟨by rw [hperm]; exact hk.1, ihk _ hk.2⟩
      exact hall rest.length (addr + 1#64) hcw.2
    have hfr' : ((m.write8 addr b).perm a).frozen = true := by rw [hperm]; exact hfr
    rw [Mem.writeBytes, ih (m.write8 addr b) (addr + 1#64) hcw' hfr', hcell]

private theorem wrapSvcState_writeBytes_canWrite (s sRaw : Arm64.State) (sve' : SveState)
    (addr : BitVec 64) (bs : List (BitVec 8))
    (hcw : s.mem.canWrite addr bs.length = true)
    (hmem : sRaw.mem = s.mem.writeBytes addr bs)
    (htp : sRaw.tpidrEl0 = s.tpidrEl0)
    (hic : sRaw.icache = s.icache := by rfl)
    (hcpu : sRaw.cpu = s.cpu := by rfl) :
    { wrapSvcState s sRaw with sve := sve' } = { sRaw with exclMon := none, sve := sve' } := by
  unfold wrapSvcState
  cases sRaw with
  | mk regs vregs sp pc pstate mem tpidrEl0 fpsr fpcr tbi0 dit exclFails exclMon cpu sve icache status os =>
    dsimp only at hmem htp hic hcpu
    subst hmem; subst htp; subst hic; subst hcpu
    dsimp only
    congr 1
    · cases hm : s.mem.writeBytes addr bs with
      | mk cells =>
        congr 1; funext a
        by_cases hfr : (s.mem.perm a).frozen = true
        · simp only [hfr, ↓reduceIte]
          have hceq := writeBytes_frozen_cell_eq s.mem addr bs hcw a hfr
          rw [hm] at hceq
          exact hceq.symm
        · simp only [hfr, Bool.false_eq_true, ↓reduceIte]
    · funext a
      by_cases h : ((s.mem.perm a).frozen && (s.icache a == .synced)) = true
      · simp only [h, ↓reduceIte]
        have h2 := (Bool.and_eq_true _ _).mp h
        exact (beq_iff_eq.mp h2.2).symm
      · simp only [h, Bool.false_eq_true, ↓reduceIte]

private theorem mtStep_tid_eq_main {prog : Program} {ms ms' : MtState} {tid : Tid}
    (honly : ∀ t, t ≠ mainTid → ms.threads t = none)
    (hmt : MtStep prog ms tid ms') : tid = mainTid := by
  by_cases h : tid = mainTid
  · exact h
  · exfalso
    cases hmt with
    | exec _ htid _ _ _ _ _ => rw [honly tid h] at htid; cases htid
    | exec_svc _ htid _ _ _ _ _ => rw [honly tid h] at htid; cases htid
    | exec_svc_movprfx _ htid _ _ _ _ => rw [honly tid h] at htid; cases htid
    | halt_unmapped _ htid _ _ _ _ => rw [honly tid h] at htid; cases htid
    | deliver_sig _ _ htid _ _ _ _ _ => rw [honly tid h] at htid; cases htid
    | exec_rt_sigreturn_trampoline _ _ htid _ _ _ _ _ => rw [honly tid h] at htid; cases htid
    | futex_signal_wake _ _ htid _ _ _ _ => rw [honly tid h] at htid; cases htid
    | futex_spurious_wake _ htid _ _ _ _ => rw [honly tid h] at htid; cases htid
    | futex_deadlock_stutter _ htid _ _ _ _ => rw [honly tid h] at htid; cases htid

private theorem single_step_rt_sigreturn_traps {s : Arm64.State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hno_mp : s.sve.pendingMovprfx = none)
    (hnr : s.readReg64 Reg.x8 = SYS_RT_SIGRETURN) :
    Arm64.Step Program.pureMem s { s.setStatus (.Exception "unmodeled syscall (svc)") with exclMon := none } := by
  refine Arm64.Step.exec_svc hrun hfetch hno_mp ?_
  refine ⟨s.setStatus (.Exception "unmodeled syscall (svc)"), s.sve, ?_, rfl, hno_mp, ?_⟩
  · show Syscall.dispatch Syscall.standardTable s _
    unfold Syscall.dispatch
    rw [hnr, standardTable_find_rt_sigreturn]
  · exact (wrapSvcState_same_mem_tpidr_sve s (s.setStatus (.Exception "unmodeled syscall (svc)")) rfl rfl rfl).symm

/-- Helper: when `nr = SYS_CLONE`, `Arm64.Step Program.pureMem` deterministically traps with
    `.Exception "unmodeled syscall (svc)"` (clearing `exclMon`). -/
private theorem single_step_clone_traps {s : Arm64.State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hno_mp : s.sve.pendingMovprfx = none)
    (hnr : s.readReg64 Reg.x8 = SYS_CLONE) :
    Arm64.Step Program.pureMem s { s.setStatus (.Exception "unmodeled syscall (svc)") with exclMon := none } := by
  refine Arm64.Step.exec_svc hrun hfetch hno_mp ?_
  refine ⟨s.setStatus (.Exception "unmodeled syscall (svc)"), s.sve, ?_, rfl, hno_mp, ?_⟩
  · show Syscall.dispatch Syscall.standardTable s _
    unfold Syscall.dispatch
    rw [hnr, standardTable_find_clone]
  · exact (wrapSvcState_same_mem_tpidr_sve s (s.setStatus (.Exception "unmodeled syscall (svc)")) rfl rfl rfl).symm

/-- Helper: when `nr = SYS_FUTEX` with `FUTEX_WAIT`, `Arm64.Step Program.pureMem`
    deterministically traps with `.Exception "unmodeled futex op"` (clearing `exclMon`). -/
private theorem single_step_futex_wait_traps {s : Arm64.State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16))
    (hno_mp : s.sve.pendingMovprfx = none)
    (hnr : s.readReg64 Reg.x8 = SYS_FUTEX)
    (hnotwake : ((s.readReg64 Reg.x1).truncate 32 &&& 0xffffff7f#32) ≠ AsmCore.FUTEX_WAKE) :
    Arm64.Step Program.pureMem s { s.setStatus (.Exception "unmodeled futex op") with exclMon := none } := by
  refine Arm64.Step.exec_svc hrun hfetch hno_mp ?_
  refine ⟨s.setStatus (.Exception "unmodeled futex op"), s.sve, ?_, rfl, hno_mp, ?_⟩
  · show Syscall.dispatch Syscall.standardTable s _
    unfold Syscall.dispatch
    rw [hnr, standardTable_find_futex]
    show s.setStatus (.Exception "unmodeled futex op") = execFutex s
    unfold execFutex liftHandler AsmCore.execFutex
    have hne : (((s.readReg64 Reg.x1).truncate 32 &&& 0xffffff7f#32) != AsmCore.FUTEX_WAKE) = true :=
      bne_iff_ne.mpr hnotwake
    simp only [hne, ↓reduceIte, AsmCore.SyscallResult.trap, applySyscallResult, CpuState.setStatus]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (wrapSvcState_same_mem_tpidr_sve s (s.setStatus (.Exception "unmodeled futex op")) rfl rfl rfl).symm

/-- Exact single-step monitored backward simulation for any `prog : Program` with
    `prog.threading = .singleThread`: preserves `IsSingleThreadMonOf`. -/
theorem mt_to_single_step_mon_prog {prog : Program} (hallow : prog.threading = .singleThread)
    {ms ms' : MtState} {tid : Tid} {s : Arm64.State} {mon : Bool}
    (his : IsSingleThreadMonOf ms s mon)
    (_hready : arm64ExclMonReady prog s mon)
    (hstep : MtStep prog ms tid ms') :
    tid = mainTid ∧ ∃ s', Arm64.Step prog s s' ∧
      IsSingleThreadMonOf ms' s' (arm64ExclMonNext prog s s' mon) := by
  rcases his with ⟨⟨ts, hmain, honly, hsh, hproj, hawake, hdepth⟩, _⟩
  have htid_eq := mtStep_tid_eq_main honly hstep
  subst htid_eq
  refine ⟨rfl, ?_⟩
  have hs_run : ∀ (h_ts_run : ts.status = .Running), s.status = .Running := by
    intro h; rw [← hproj]; exact h
  cases hstep with
  | deliver_sig hth _ _ _ _ _ _ _ => exact absurd hth (by rw [hallow]; decide)
  | exec_rt_sigreturn_trampoline hth _ _ _ _ _ _ _ => exact absurd hth (by rw [hallow]; decide)
  | futex_signal_wake hth _ _ _ _ _ _ => exact absurd hth (by rw [hallow]; decide)
  | futex_spurious_wake _ htid _ hwait _ _ =>
    rw [hmain] at htid; injection htid with hts; subst hts
    rw [hawake] at hwait; cases hwait
  | futex_deadlock_stutter _ htid _ hwait _ _ =>
    rw [hmain] at htid; injection htid with hts; subst hts
    rw [hawake] at hwait; cases hwait
  | halt_unmapped hproc htid hrun _ _ hfetch =>
    rw [hmain] at htid; injection htid with hts; subst hts
    have hf : prog.fetchState s = none := by rw [← hproj]; exact hfetch
    refine ⟨{ s with status := .Halted }, Arm64.Step.halt_unmapped (hs_run hrun) hf, ?_, trivial⟩
    rw [hproj]
    exact applyThreadSingle_isSingle honly hsh hproc ts.exclMon (by rw [← hproj]; rfl) false hdepth
  | exec hproc htid hrun _ hfetch hnot_svc hexec =>
    rw [hmain] at htid; injection htid with hts; subst hts
    rw [hproj] at hfetch hexec
    exact ⟨_, Arm64.Step.exec (hs_run hrun) hfetch hnot_svc hexec,
      applyThreadExec_isSingle honly hsh hproc hdepth, trivial⟩
  | exec_svc hproc htid hrun _ hfetch hno_mp hsvc =>
    rw [hmain] at htid; injection htid with hts; subst hts
    have hf : prog.fetchState s = some (.system false 0#16) := by
      rw [← hproj]; exact hfetch
    have hno_mp_s : s.sve.pendingMovprfx = none := by rw [← hproj]; exact hno_mp
    unfold MtSvcStep at hsvc
    simp only [hallow, hproj] at hsvc
    rcases hsvc with ⟨s', heval, hms'⟩
    refine ⟨s', Arm64.Step.exec_svc (hs_run hrun) hf hno_mp_s heval, ?_, trivial⟩
    rw [hms']
    exact applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon heval).symm true hdepth
  | exec_svc_movprfx hproc htid hrun _ hfetch hmp =>
    rw [hmain] at htid; injection htid with hts; subst hts
    have hf : prog.fetchState s = some (.system false 0#16) := by
      rw [← hproj]; exact hfetch
    have hmp_s : s.sve.pendingMovprfx.isSome = true := by rw [← hproj]; exact hmp
    refine ⟨s.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX"),
      Arm64.Step.exec_svc_movprfx (hs_run hrun) hf hmp_s, ?_, trivial⟩
    rw [hproj]
    exact applyThreadSingle_isSingle honly hsh hproc ts.exclMon (by rw [← hproj]; rfl) false hdepth

/-- Exact single-step backward simulation for any `prog : Program` with `prog.threading = .singleThread`:
    every `MtStep prog ms tid ms'` from a single-thread state `ms`
    steps `tid = mainTid` and matches an `Arm64.Step prog s s'` preserving `IsSingleThreadOf ms' s'`. -/
theorem mtStep_backward_sim_prog {prog : Program} (hallow : prog.threading = .singleThread)
    {ms ms' : MtState} {tid : Tid} {s : Arm64.State}
    (his : IsSingleThreadOf ms s)
    (_hmon : ExclMonReady ms s)
    (hstep : MtStep prog ms tid ms') :
    tid = mainTid ∧ ∃ s', Arm64.Step prog s s' ∧ IsSingleThreadOf ms' s' := by
  obtain ⟨htid, s', hs', his'⟩ :=
    mt_to_single_step_mon_prog hallow ⟨his, trivial⟩ (arm64ExclMonReady_true prog s) hstep
  exact ⟨htid, s', hs', his'.1⟩

private theorem pureMem_svc_eq {s s' : Arm64.State} {nr : BitVec 64} {f : Arm64.State → Arm64.State}
    (hsvc : evalSvcRel Program.pureMem.svc s s')
    (hnr : s.readReg64 Reg.x8 = nr)
    (hfind : Syscall.standardTable.find? (·.1 == nr) = some (nr, SvcRel.ofFn f))
    (hmem : (f s).mem = s.mem) (htp : (f s).tpidrEl0 = s.tpidrEl0)
    (hic : (f s).icache = s.icache := by rfl)
    (hcpu : (f s).cpu = s.cpu := by rfl) :
    ∃ sve', sve'.vlLen = s.sve.vlLen ∧ sve'.pendingMovprfx = none ∧
      s' = { f s with exclMon := none, sve := sve' } := by
  rcases hsvc with ⟨sRaw, sve', hdisp, hvl, hmp, hs'⟩
  change Syscall.dispatch Syscall.standardTable s sRaw at hdisp
  unfold Syscall.dispatch at hdisp; rw [hnr, hfind] at hdisp
  change sRaw = f s at hdisp; subst hdisp
  exact ⟨sve', hvl, hmp, by rw [hs', wrapSvcState_same_mem_tpidr s (f s) sve' hmem htp hic hcpu]⟩

private theorem execTgkill_mem_eq (s : Arm64.State) : (execTgkill s).mem = s.mem := by
  unfold execTgkill AsmCore.execTgkill; dsimp only; repeat (first | rfl | split)

private theorem execTgkill_tpidr_eq (s : Arm64.State) : (execTgkill s).tpidrEl0 = s.tpidrEl0 := by
  unfold execTgkill AsmCore.execTgkill; dsimp only; repeat (first | rfl | split)

private theorem execTgkill_icache_eq (s : Arm64.State) : (execTgkill s).icache = s.icache := by
  unfold execTgkill AsmCore.execTgkill; dsimp only; repeat (first | rfl | split)

private theorem execTgkill_cpu_eq (s : Arm64.State) : (execTgkill s).cpu = s.cpu := by
  unfold execTgkill AsmCore.execTgkill; dsimp only; repeat (first | rfl | split)

private theorem mtTgkillStep_to_single {ms ms' : MtState} {s : Arm64.State} {ts : ThreadState}
    (hmain : ms.threads mainTid = some ts)
    (honly : ∀ t, t ≠ mainTid → ms.threads t = none)
    (hsh : ms.shared = SharedState.ofSingle s)
    (hproj : ms.toThreadSingle ts = s)
    (hawake : ts.futexWait = none)
    (hdepth : ts.sigTrampolineDepth = 0)
    (hproc : ms.shared.groupExit = none)
    (hrun : ts.status = .Running)
    (hsr : s.status = .Running)
    (hf : Program.pureMem.fetchState s = some (.system false 0#16))
    (hno_mp_s : s.sve.pendingMovprfx = none)
    (htgkill : s.readReg64 Reg.x8 = SYS_TGKILL)
    (hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hsvc : MtTgkillStep Program.pureMem ms mainTid ts ms') :
    ∃ s', Arm64.Step Program.pureMem s s' ∧ IsSingleThreadOf ms' s' := by
  have hs'step_of : ∀ (sveOut : SveState), sveOut.vlLen = s.sve.vlLen →
      sveOut.pendingMovprfx = none →
      Arm64.Step Program.pureMem s { execTgkill s with exclMon := none, sve := sveOut } := by
    intro sveOut hvl hmp_out
    refine Arm64.Step.exec_svc hsr hf hno_mp_s ⟨execTgkill s, sveOut, ?_, hvl, hmp_out, ?_⟩
    · show Syscall.dispatch Syscall.standardTable s (execTgkill s)
      unfold Syscall.dispatch; rw [htgkill, standardTable_find_tgkill]; rfl
    · exact (wrapSvcState_same_mem_tpidr s (execTgkill s) sveOut
        (execTgkill_mem_eq s) (execTgkill_tpidr_eq s) (execTgkill_icache_eq s) (execTgkill_cpu_eq s)).symm
  have hno_tgkill_trap : ∀ msg, execTgkill s = s.setStatus (.Exception msg) → False := by
    intro msg htr
    exact hno_trap { execTgkill s with exclMon := none, sve := s.sve } msg
      (by dsimp only; rw [htr]; rfl) (hs'step_of s.sve rfl hno_mp_s)
  have hret_ok : ∀ (v : BitVec 64),
      execTgkill s = applySyscallResult s (.retVal s.mem s.os v) →
      mtRetVal ms mainTid ts v ms' →
      ∃ s', Arm64.Step Program.pureMem s s' ∧ IsSingleThreadOf ms' s' := by
    intro v hdet hmt
    rcases hmt with ⟨sve', hvl, hmp_out, hms'⟩
    have hvl_s : sve'.vlLen = s.sve.vlLen := by rw [← hproj]; exact hvl
    refine ⟨{ execTgkill s with exclMon := none, sve := sve' }, hs'step_of sve' hvl_s hmp_out, ?_⟩
    rw [hms']
    refine setThread_isSingle honly hsh (by rw [hdet]; rfl) (by rw [hdet]; rfl) (by rw [hdet]; rfl) ?_ hawake hdepth
    rw [hdet, ← hproj]; rfl
  have hx0 : ts.regs.read 0#5 = s.readReg64 Reg.x0 := by rw [← hproj]; rfl
  have hx1 : ts.regs.read 1#5 = s.readReg64 Reg.x1 := by rw [← hproj]; rfl
  have hx2 : ts.regs.read 2#5 = s.readReg64 Reg.x2 := by rw [← hproj]; rfl
  have hdet : execTgkill s = applySyscallResult s (AsmCore.execTgkill arm64Abi (arm64Args s) s.mem s.os) := rfl
  unfold AsmCore.execTgkill at hdet
  unfold MtTgkillStep at hsvc
  rw [hproj, hx0, hx1, hx2] at hsvc
  dsimp only [arm64Args] at hdet
  dsimp only at hsvc
  by_cases c1 : (((s.readReg64 Reg.x1).truncate 32).sle 0#32 || ((s.readReg64 Reg.x0).truncate 32).sle 0#32) = true
  · simp only [c1, ↓reduceIte] at hsvc hdet
    exact hret_ok (-EINVAL) hdet hsvc
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at hsvc hdet
    by_cases htid1 : ((s.readReg64 Reg.x1).truncate 32 == 1#32) = true
    · have htid1_eq : (s.readReg64 Reg.x1).truncate 32 = 1#32 := beq_iff_eq.mp htid1
      have htid_bne : ((s.readReg64 Reg.x1).truncate 32 != 1#32) = false := by simp [htid1_eq]
      have hth1 : ms.threads ((s.readReg64 Reg.x1).truncate 32).toNat = some ts := by
        rw [htid1_eq]; exact hmain
      simp only [htid_bne, Bool.false_eq_true, ↓reduceIte] at hdet
      by_cases htg1 : ((s.readReg64 Reg.x0).truncate 32 != BitVec.ofNat 32 mainTid) = true
      · have htg1' : ((s.readReg64 Reg.x0).truncate 32 != 1#32) = true := htg1
        simp only [htg1, htg1', ↓reduceIte, hth1, hrun] at hsvc hdet
        exact hret_ok (-ESRCH) hdet hsvc
      · have htg1' : ((s.readReg64 Reg.x0).truncate 32 != 1#32) = false := Bool.eq_false_iff.mpr htg1
        simp only [htg1, htg1', Bool.false_eq_true, ↓reduceIte, hth1, hrun] at hsvc hdet
        by_cases csig : (((s.readReg64 Reg.x2).truncate 32).slt 0#32 || ((s.readReg64 Reg.x2).truncate 32).toNat > 64) = true
        · simp only [csig, ↓reduceIte] at hsvc hdet
          exact hret_ok (-EINVAL) hdet hsvc
        · simp only [csig, Bool.false_eq_true, ↓reduceIte] at hsvc hdet
          by_cases c0 : ((s.readReg64 Reg.x2).truncate 32 == 0#32) = true
          · simp only [c0, ↓reduceIte] at hsvc hdet
            exact hret_ok 0#64 hdet hsvc
          · simp only [c0, Bool.false_eq_true, ↓reduceIte] at hsvc hdet
            by_cases cabrt : ((s.readReg64 Reg.x2).truncate 32 == LINUX_SIGABRT) = true
            · have habrt_eq : (s.readReg64 Reg.x2).truncate 32 = LINUX_SIGABRT := beq_iff_eq.mp cabrt
              have hsa_eq : ms.shared.sigActions LINUX_SIGABRT = s.os.getSigAction LINUX_SIGABRT := by
                rw [hsh]; rfl
              by_cases hdisp : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
                  (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) = true
              · simp only [cabrt, htid1_eq, hdisp, beq_self_eq_true, Bool.and_self] at hsvc
                have hnoOther : ms.noOtherLiveThreads mainTid := fun t _ ht hget => by rw [honly t ht] at hget; cases hget
                rcases hsvc with ⟨_, s', heval, hms'⟩ | ⟨hneg, _⟩
                · exact ⟨s', Arm64.Step.exec_svc hsr hf hno_mp_s heval,
                    by rw [hms']; exact applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon heval).symm true hdepth⟩
                · exact False.elim (hneg hnoOther)
              · have hdisp_f : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
                    (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) = false :=
                  Bool.eq_false_iff.mpr hdisp
                have hstd_abrt : isStdSig LINUX_SIGABRT = true := by decide
                have hnotign_abrt : isSigIgnoredByAction LINUX_SIGABRT (ms.shared.sigActions LINUX_SIGABRT) = false := by
                  unfold isSigIgnoredByAction
                  have hne_dfl : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL) = false := by
                    cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL) <;> simp [h1] at hdisp_f ⊢
                  have hne_ign : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) = false := by
                    cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) <;> simp [h1] at hdisp_f ⊢
                  simp [hne_dfl, hne_ign]
                simp only [habrt_eq, htid1_eq, hdisp_f, hstd_abrt, hnotign_abrt,
                  beq_self_eq_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsvc hdet
                by_cases hmasked : ((s.os.sigMask &&& SIGABRT_MASK) != 0#64) = true
                · simp only [hmasked, ↓reduceIte] at hdet
                  rcases hsvc with ⟨sve', hvl, hmp_out, hms'⟩
                  have hvl_s : sve'.vlLen = s.sve.vlLen := by rw [← hproj]; exact hvl
                  have hbit : sigMaskBit LINUX_SIGABRT = SIGABRT_MASK := by decide
                  have htid_nat : (1#32).toNat = mainTid := rfl
                  simp only [htid_nat, beq_self_eq_true, ↓reduceIte, hbit] at hms'
                  refine ⟨{ execTgkill s with exclMon := none, sve := sve' }, hs'step_of sve' hvl_s hmp_out, ?_⟩
                  rw [hms']
                  refine setThread_isSingle_of_sh honly ?_ ?_ hawake hdepth
                  · rw [hsh, hdet]; rfl
                  · rw [hdet, ← hproj]
                    dsimp only [MtState.setThread, MtState.toThreadSingle, applySyscallResult,
                      AsmCore.SyscallResult.retVal, LinuxOsState.setSigPending]
                    simp only [hrun, ↓reduceIte]
                · have hne_dfl : ((s.os.getSigAction LINUX_SIGABRT).handler == SIG_DFL) = false := by
                    rw [← hsa_eq]; cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL) <;> simp [h1] at hdisp_f ⊢
                  have hne_ign : ((s.os.getSigAction LINUX_SIGABRT).handler == SIG_IGN) = false := by
                    rw [← hsa_eq]; cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) <;> simp [h1] at hdisp_f ⊢
                  simp only [hmasked, hne_dfl, hne_ign, Bool.false_eq_true, ↓reduceIte,
                    AsmCore.SyscallResult.trap, applySyscallResult] at hdet
                  exact False.elim (hno_tgkill_trap "unmodeled tgkill" hdet)
            · simp only [cabrt, Bool.false_eq_true, ↓reduceIte, AsmCore.SyscallResult.trap, applySyscallResult] at hdet
              exact False.elim (hno_tgkill_trap "unmodeled tgkill" hdet)
    · have htid_ne_nat : ((s.readReg64 Reg.x1).truncate 32).toNat ≠ mainTid := by
        intro hEq
        apply htid1
        apply beq_iff_eq.mpr
        apply BitVec.eq_of_toNat_eq
        simpa [mainTid] using hEq
      have htid_bne : ((s.readReg64 Reg.x1).truncate 32 != 1#32) = true := by
        simp [bne, Bool.eq_false_iff.mpr htid1]
      have hth_none : ms.threads ((s.readReg64 Reg.x1).truncate 32).toNat = none := honly _ htid_ne_nat
      simp only [htid_bne, ↓reduceIte] at hdet
      by_cases hpid : ((s.readReg64 Reg.x1).truncate 32).toNat > AsmCore.PID_MAX_LIMIT
      · simp only [hpid, ↓reduceIte] at hdet
        by_cases htg1 : ((s.readReg64 Reg.x0).truncate 32 != BitVec.ofNat 32 mainTid) = true
        · simp only [htg1, ↓reduceIte, hth_none, hpid] at hsvc
          exact hret_ok (-ESRCH) hdet hsvc
        · simp only [htg1, Bool.false_eq_true, ↓reduceIte, hth_none] at hsvc
          exact hret_ok (-ESRCH) hdet hsvc
      · simp only [hpid, ↓reduceIte, AsmCore.SyscallResult.trap, applySyscallResult] at hdet
        exact False.elim (hno_tgkill_trap "unmodeled tgkill" hdet)

private theorem single_to_mtTgkillStep {ms : MtState} {s s' : Arm64.State} {ts : ThreadState}
    (hmain : ms.threads mainTid = some ts)
    (honly : ∀ t, t ≠ mainTid → ms.threads t = none)
    (hsh : ms.shared = SharedState.ofSingle s)
    (hproj : ms.toThreadSingle ts = s)
    (hawake : ts.futexWait = none)
    (hdepth : ts.sigTrampolineDepth = 0)
    (hproc : ms.shared.groupExit = none)
    (hrun : ts.status = .Running)
    (hsr : s.status = .Running)
    (hf : Program.pureMem.fetchState s = some (.system false 0#16))
    (hno_mp_s : s.sve.pendingMovprfx = none)
    (htgkill : s.readReg64 Reg.x8 = SYS_TGKILL)
    (hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hsvc : evalSvcRel Program.pureMem.svc s s') :
    ∃ ms', MtTgkillStep Program.pureMem ms mainTid ts ms' ∧ IsSingleThreadOf ms' s' := by
  have hnoOther : ms.noOtherLiveThreads mainTid := fun t _ ht hget => by rw [honly t ht] at hget; cases hget
  obtain ⟨sve', hsve_vl, hsve_mp, hs'_eq⟩ := pureMem_svc_eq hsvc htgkill standardTable_find_tgkill
    (execTgkill_mem_eq s) (execTgkill_tpidr_eq s) (execTgkill_icache_eq s) (execTgkill_cpu_eq s)
  have hsve_ts : sve'.vlLen = ts.sve.vlLen := by rw [← hproj] at hsve_vl; exact hsve_vl
  have hno_tgkill_trap : ∀ msg, execTgkill s = s.setStatus (.Exception msg) → False := by
    intro msg htr
    refine hno_trap { execTgkill s with exclMon := none, sve := s.sve } msg
      (by dsimp only; rw [htr]; rfl)
      (Arm64.Step.exec_svc hsr hf hno_mp_s ⟨execTgkill s, s.sve, ?_, rfl, hno_mp_s, ?_⟩)
    · show Syscall.dispatch Syscall.standardTable s (execTgkill s)
      unfold Syscall.dispatch; rw [htgkill, standardTable_find_tgkill]; rfl
    · rw [wrapSvcState_same_mem_tpidr s (execTgkill s) s.sve
        (execTgkill_mem_eq s) (execTgkill_tpidr_eq s) (execTgkill_icache_eq s) (execTgkill_cpu_eq s)]
  have hret_mk : ∀ (v : BitVec 64),
      execTgkill s = applySyscallResult s (.retVal s.mem s.os v) →
      ∃ ms', mtRetVal ms mainTid ts v ms' ∧ IsSingleThreadOf ms' s' := by
    intro v hdet
    refine ⟨_, ⟨sve', hsve_ts, hsve_mp, rfl⟩, ?_⟩
    rw [hs'_eq]
    refine setThread_isSingle honly hsh (by rw [hdet]; rfl) (by rw [hdet]; rfl) (by rw [hdet]; rfl) ?_ hawake hdepth
    rw [hdet, ← hproj]; rfl
  have hx0 : ts.regs.read 0#5 = s.readReg64 Reg.x0 := by rw [← hproj]; rfl
  have hx1 : ts.regs.read 1#5 = s.readReg64 Reg.x1 := by rw [← hproj]; rfl
  have hx2 : ts.regs.read 2#5 = s.readReg64 Reg.x2 := by rw [← hproj]; rfl
  have hdet : execTgkill s = applySyscallResult s (AsmCore.execTgkill arm64Abi (arm64Args s) s.mem s.os) := rfl
  unfold AsmCore.execTgkill at hdet
  unfold MtTgkillStep
  rw [hproj, hx0, hx1, hx2]
  dsimp only [arm64Args] at hdet
  dsimp only
  by_cases c1 : (((s.readReg64 Reg.x1).truncate 32).sle 0#32 || ((s.readReg64 Reg.x0).truncate 32).sle 0#32) = true
  · simp only [c1, ↓reduceIte] at hdet ⊢
    exact hret_mk (-EINVAL) hdet
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
    by_cases htid1 : ((s.readReg64 Reg.x1).truncate 32 == 1#32) = true
    · have htid1_eq : (s.readReg64 Reg.x1).truncate 32 = 1#32 := beq_iff_eq.mp htid1
      have htid_bne : ((s.readReg64 Reg.x1).truncate 32 != 1#32) = false := by simp [htid1_eq]
      have hth1 : ms.threads ((s.readReg64 Reg.x1).truncate 32).toNat = some ts := by
        rw [htid1_eq]; exact hmain
      simp only [htid_bne, Bool.false_eq_true, ↓reduceIte] at hdet
      by_cases htg1 : ((s.readReg64 Reg.x0).truncate 32 != BitVec.ofNat 32 mainTid) = true
      · have htg1' : ((s.readReg64 Reg.x0).truncate 32 != 1#32) = true := htg1
        simp only [htg1, htg1', ↓reduceIte, hth1, hrun] at hdet ⊢
        exact hret_mk (-ESRCH) hdet
      · have htg1' : ((s.readReg64 Reg.x0).truncate 32 != 1#32) = false := Bool.eq_false_iff.mpr htg1
        simp only [htg1, htg1', Bool.false_eq_true, ↓reduceIte, hth1, hrun] at hdet ⊢
        by_cases csig : (((s.readReg64 Reg.x2).truncate 32).slt 0#32 || ((s.readReg64 Reg.x2).truncate 32).toNat > 64) = true
        · simp only [csig, ↓reduceIte] at hdet ⊢
          exact hret_mk (-EINVAL) hdet
        · simp only [csig, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
          by_cases c0 : ((s.readReg64 Reg.x2).truncate 32 == 0#32) = true
          · simp only [c0, ↓reduceIte] at hdet ⊢
            exact hret_mk 0#64 hdet
          · simp only [c0, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
            by_cases cabrt : ((s.readReg64 Reg.x2).truncate 32 == LINUX_SIGABRT) = true
            · have habrt_eq : (s.readReg64 Reg.x2).truncate 32 = LINUX_SIGABRT := beq_iff_eq.mp cabrt
              have hsa_eq : ms.shared.sigActions LINUX_SIGABRT = s.os.getSigAction LINUX_SIGABRT := by
                rw [hsh]; rfl
              by_cases hdisp : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
                  (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) = true
              · simp only [cabrt, htid1_eq, hdisp, beq_self_eq_true, Bool.and_self]
                exact ⟨_, Or.inl ⟨hnoOther, s', hsvc, rfl⟩,
                  applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon hsvc).symm true hdepth⟩
              · have hdisp_f : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
                    (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) = false :=
                  Bool.eq_false_iff.mpr hdisp
                have hstd_abrt : isStdSig LINUX_SIGABRT = true := by decide
                have hnotign_abrt : isSigIgnoredByAction LINUX_SIGABRT (ms.shared.sigActions LINUX_SIGABRT) = false := by
                  unfold isSigIgnoredByAction
                  have hne_dfl : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL) = false := by
                    cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL) <;> simp [h1] at hdisp_f ⊢
                  have hne_ign : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) = false := by
                    cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) <;> simp [h1] at hdisp_f ⊢
                  simp [hne_dfl, hne_ign]
                simp only [habrt_eq, htid1_eq, hdisp_f, hstd_abrt, hnotign_abrt,
                  beq_self_eq_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
                by_cases hmasked : ((s.os.sigMask &&& SIGABRT_MASK) != 0#64) = true
                · simp only [hmasked, ↓reduceIte] at hdet
                  have hbit : sigMaskBit LINUX_SIGABRT = SIGABRT_MASK := by decide
                  have htid_nat : (1#32).toNat = mainTid := rfl
                  simp only [htid_nat, beq_self_eq_true, ↓reduceIte, hbit]
                  refine ⟨_, ⟨sve', hsve_ts, hsve_mp, rfl⟩, ?_⟩
                  rw [hs'_eq]
                  refine setThread_isSingle_of_sh honly ?_ ?_ hawake hdepth
                  · rw [hsh, hdet]; rfl
                  · rw [hdet, ← hproj]
                    dsimp only [MtState.setThread, MtState.toThreadSingle, applySyscallResult,
                      AsmCore.SyscallResult.retVal, LinuxOsState.setSigPending]
                    simp only [hrun, ↓reduceIte]
                · have hne_dfl : ((s.os.getSigAction LINUX_SIGABRT).handler == SIG_DFL) = false := by
                    rw [← hsa_eq]; cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL) <;> simp [h1] at hdisp_f ⊢
                  have hne_ign : ((s.os.getSigAction LINUX_SIGABRT).handler == SIG_IGN) = false := by
                    rw [← hsa_eq]; cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) <;> simp [h1] at hdisp_f ⊢
                  simp only [hmasked, hne_dfl, hne_ign, Bool.false_eq_true, ↓reduceIte,
                    AsmCore.SyscallResult.trap, applySyscallResult] at hdet
                  exact False.elim (hno_tgkill_trap "unmodeled tgkill" hdet)
            · simp only [cabrt, Bool.false_eq_true, ↓reduceIte, AsmCore.SyscallResult.trap, applySyscallResult] at hdet
              exact False.elim (hno_tgkill_trap "unmodeled tgkill" hdet)
    · have htid_ne_nat : ((s.readReg64 Reg.x1).truncate 32).toNat ≠ mainTid := by
        intro hEq; apply htid1; apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq; simpa [mainTid] using hEq
      have htid_bne : ((s.readReg64 Reg.x1).truncate 32 != 1#32) = true := by
        simp [bne, Bool.eq_false_iff.mpr htid1]
      have hth_none : ms.threads ((s.readReg64 Reg.x1).truncate 32).toNat = none := honly _ htid_ne_nat
      simp only [htid_bne, ↓reduceIte] at hdet
      by_cases hpid : ((s.readReg64 Reg.x1).truncate 32).toNat > AsmCore.PID_MAX_LIMIT
      · simp only [hpid, ↓reduceIte] at hdet
        by_cases htg1 : ((s.readReg64 Reg.x0).truncate 32 != BitVec.ofNat 32 mainTid) = true
        · simp only [htg1, ↓reduceIte, hth_none, hpid]
          exact hret_mk (-ESRCH) hdet
        · simp only [htg1, Bool.false_eq_true, ↓reduceIte, hth_none]
          exact hret_mk (-ESRCH) hdet
      · simp only [hpid, ↓reduceIte, AsmCore.SyscallResult.trap, applySyscallResult] at hdet
        exact False.elim (hno_tgkill_trap "unmodeled tgkill" hdet)

private theorem sigPending_eq_sigabrt_of_and {p : BitVec 64}
    (h1 : (p &&& ~~~SIGABRT_MASK) = 0#64) (h2 : (p &&& SIGABRT_MASK) ≠ 0#64) :
    p = SIGABRT_MASK := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1i := congrArg (fun x => x.getLsbD i) h1
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at h1i
  by_cases hi5 : i = 5
  · subst hi5
    have hbit5 : SIGABRT_MASK.getLsbD 5 = true := by decide
    rw [hbit5]
    exact Classical.byContradiction fun hp5 => by
      have hp5f : p.getLsbD 5 = false := Bool.eq_false_iff.mpr hp5
      apply h2
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hj5 : j = 5
      · subst hj5; rw [hp5f]; rfl
      · simp [sigabrt_getLsbD_false_of_ne5 hj hj5]
  · have ha : SIGABRT_MASK.getLsbD i = false := sigabrt_getLsbD_false_of_ne5 hi hi5
    rw [ha] at h1i ⊢
    simpa using h1i

private theorem sigabrt_and_not_sigMaskBit_of_ne5 {i : Nat} (hi : i < 31) (h5 : i ≠ 5) :
    SIGABRT_MASK &&& ~~~sigMaskBit (BitVec.ofNat 32 (i + 1)) = SIGABRT_MASK := by
  revert i hi h5; decide

private theorem clearIgnoredPending_sigabrt_eq (sigActions : BitVec 32 → SigAction) (mask : BitVec 64)
    (hnotign : isSigIgnoredByAction LINUX_SIGABRT (sigActions LINUX_SIGABRT) = false) :
    clearIgnoredPending sigActions mask SIGABRT_MASK = SIGABRT_MASK := by
  unfold clearIgnoredPending
  have hgo : ∀ (xs : List Nat),
      (∀ i ∈ xs, i < 31) →
      xs.foldl (fun acc i =>
        let sig := BitVec.ofNat 32 (i + 1)
        let bit := sigMaskBit sig
        if (mask &&& bit) == 0#64 && isSigIgnoredByAction sig (sigActions sig) then
          acc &&& ~~~bit
        else acc) SIGABRT_MASK = SIGABRT_MASK := by
    intro xs hlt
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      have hi : i < 31 := hlt i (by simp)
      have hstep :
          (if (mask &&& sigMaskBit (BitVec.ofNat 32 (i + 1))) == 0#64 &&
              isSigIgnoredByAction (BitVec.ofNat 32 (i + 1)) (sigActions (BitVec.ofNat 32 (i + 1))) then
            SIGABRT_MASK &&& ~~~sigMaskBit (BitVec.ofNat 32 (i + 1))
          else SIGABRT_MASK) = SIGABRT_MASK := by
        by_cases h5 : i = 5
        · subst h5
          change (if (mask &&& sigMaskBit LINUX_SIGABRT) == 0#64 &&
              isSigIgnoredByAction LINUX_SIGABRT (sigActions LINUX_SIGABRT) then _ else _) = _
          simp [hnotign]
        · split
          · exact sigabrt_and_not_sigMaskBit_of_ne5 hi h5
          · rfl
      rw [hstep]
      exact ih (fun j hj => hlt j (by simp [hj]))
  exact hgo (List.range 31) (fun i hi => List.mem_range.mp hi)

private theorem invalidateOtherMonitors_single (threads : Tid → Option ThreadState)
    (honly : ∀ t, t ≠ mainTid → threads t = none) (m1 m2 : Memory) :
    MtState.invalidateOtherMonitors threads mainTid m1 m2 = threads := by
  funext t
  unfold MtState.invalidateOtherMonitors
  by_cases ht : t = mainTid
  · subst ht; simp
  · simp [ht, honly t ht]

private theorem execRtSigprocmask_wrap_eq (s : Arm64.State) (sve' : SveState) :
    { wrapSvcState s (execRtSigprocmask s) with sve := sve' } =
      { execRtSigprocmask s with exclMon := none, sve := sve' } := by
  have h1 : ∀ (r : AsmCore.SyscallResult),
      (r.mem = s.mem ∨ ∃ addr bs, s.mem.canWrite addr bs.length = true ∧ r.mem = s.mem.writeBytes addr bs) →
      { wrapSvcState s (applySyscallResult s r) with sve := sve' } =
        { applySyscallResult s r with exclMon := none, sve := sve' } := by
    intro r hr
    rcases hr with hm | ⟨addr, bs, hcw, hm⟩
    · exact wrapSvcState_same_mem_tpidr s (applySyscallResult s r) sve' hm rfl rfl rfl
    · exact wrapSvcState_writeBytes_canWrite s (applySyscallResult s r) sve' addr bs hcw hm rfl rfl rfl
  apply h1
  have hite : ∀ {c : Prop} [Decidable c] {a b : AsmCore.SyscallResult},
      (a.mem = s.mem ∨ ∃ addr bs, s.mem.canWrite addr bs.length = true ∧ a.mem = s.mem.writeBytes addr bs) →
      (b.mem = s.mem ∨ ∃ addr bs, s.mem.canWrite addr bs.length = true ∧ b.mem = s.mem.writeBytes addr bs) →
      ((if c then a else b).mem = s.mem ∨
        ∃ addr bs, s.mem.canWrite addr bs.length = true ∧ (if c then a else b).mem = s.mem.writeBytes addr bs) := by
    intro c _ a b ha hb; split <;> assumption
  unfold AsmCore.execRtSigprocmask
  dsimp only
  have hva : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by decide
  simp only [hva]
  by_cases h_old0 : ((arm64Args s).a2 == 0#64) = true
  · simp only [h_old0, ↓reduceIte]
    repeat' (first | exact Or.inl rfl | refine hite ?_ ?_)
  · by_cases h_oldbad : (!decide ((arm64Args s).a2.toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (arm64Args s).a2 8) = true
    · simp only [h_old0, h_oldbad, Bool.false_eq_true, ↓reduceIte]
      repeat' (first | exact Or.inl rfl | refine hite ?_ ?_)
    · have hcw : s.mem.canWrite (arm64Args s).a2 8 = true := by
        cases hc0 : (!decide ((arm64Args s).a2.toNat + 8 ≤ USER_VA_LIMIT)) <;>
          cases hc1 : s.mem.canWrite (arm64Args s).a2 8 <;> simp [hc1] at h_oldbad ⊢
      simp only [h_old0, h_oldbad, Bool.false_eq_true, ↓reduceIte]
      repeat' (first | exact Or.inl rfl | exact Or.inr ⟨_, _, hcw, rfl⟩ | refine hite ?_ ?_)

private theorem mtRtSigprocmaskStep_to_single {ms ms' : MtState} {s : Arm64.State} {ts : ThreadState}
    (honly : ∀ t, t ≠ mainTid → ms.threads t = none)
    (hsh : ms.shared = SharedState.ofSingle s)
    (hproj : ms.toThreadSingle ts = s)
    (hawake : ts.futexWait = none)
    (hdepth : ts.sigTrampolineDepth = 0)
    (hproc : ms.shared.groupExit = none)
    (hsr : s.status = .Running)
    (hf : Program.pureMem.fetchState s = some (.system false 0#16))
    (hno_mp_s : s.sve.pendingMovprfx = none)
    (hspm : s.readReg64 Reg.x8 = SYS_RT_SIGPROCMASK)
    (hsig : SingleSigInv s)
    (hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hsvc : MtRtSigprocmaskStep Program.pureMem ms mainTid ts ms') :
    ∃ s', Arm64.Step Program.pureMem s s' ∧ IsSingleThreadOf ms' s' := by
  have hsp_sh : ms.shared.sharedSigPending = 0#64 := by rw [hsh]; rfl
  have hos : (ms.toThreadSingle ts).os = s.os := congrArg CpuState.os hproj
  have hts_sp : ts.sigPending = s.os.sigPending := by rw [← hos]; rfl
  have hts_sm : ts.sigMask = s.os.sigMask := by rw [← hos]; rfl
  have hmem_eq : ms.shared.mem = s.mem := by rw [← hproj]; rfl
  have hsa_eq : ms.shared.sigActions = s.os.sigActions := by rw [hsh]; rfl
  unfold MtRtSigprocmaskStep at hsvc
  by_cases hleg : (ms.shared.sharedSigPending == 0#64 &&
      (ts.sigPending &&& ~~~SIGABRT_MASK) == 0#64 &&
      ((ts.sigPending &&& SIGABRT_MASK) == 0#64 ||
       (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
       (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN)) = true
  · simp only [hleg, ↓reduceIte, hproj] at hsvc
    rcases hsvc with ⟨s', heval, hms'⟩
    exact ⟨s', Arm64.Step.exec_svc hsr hf hno_mp_s heval,
      by rw [hms']; exact applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon heval).symm true hdepth⟩
  · have hleg_f : (ms.shared.sharedSigPending == 0#64 &&
        (ts.sigPending &&& ~~~SIGABRT_MASK) == 0#64 &&
        ((ts.sigPending &&& SIGABRT_MASK) == 0#64 ||
         (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
         (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN)) = false :=
      Bool.eq_false_iff.mpr hleg
    simp only [hsp_sh, hts_sp, hsig.2, beq_self_eq_true, Bool.true_and] at hleg_f
    have hsp_ne : (s.os.sigPending &&& SIGABRT_MASK) ≠ 0#64 := by
      intro h0; simp [h0] at hleg_f
    have hsp_abrt : s.os.sigPending = SIGABRT_MASK := sigPending_eq_sigabrt_of_and hsig.2 hsp_ne
    have hne_dfl : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL) = false := by
      cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL) <;> simp [h1] at hleg_f ⊢
    have hne_ign : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) = false := by
      cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) <;> simp [h1] at hleg_f ⊢
    have hnotign : isSigIgnoredByAction LINUX_SIGABRT (ms.shared.sigActions LINUX_SIGABRT) = false := by
      unfold isSigIgnoredByAction; simp [hne_dfl, hne_ign]
    simp only [hleg, Bool.false_eq_true, ↓reduceIte] at hsvc
    have hs'step_of : ∀ (sveOut : SveState), sveOut.vlLen = s.sve.vlLen →
        sveOut.pendingMovprfx = none →
        Arm64.Step Program.pureMem s { execRtSigprocmask s with exclMon := none, sve := sveOut } := by
      intro sveOut hvl hmp_out
      refine Arm64.Step.exec_svc hsr hf hno_mp_s ⟨execRtSigprocmask s, sveOut, ?_, hvl, hmp_out, ?_⟩
      · show Syscall.dispatch Syscall.standardTable s (execRtSigprocmask s)
        unfold Syscall.dispatch; rw [hspm, standardTable_find_rt_sigprocmask]; rfl
      · exact (execRtSigprocmask_wrap_eq s sveOut).symm
    have hno_spm_trap : ∀ msg, (execRtSigprocmask s).status = .Exception msg → False := by
      intro msg htr
      exact hno_trap { execRtSigprocmask s with exclMon := none, sve := s.sve } msg
        htr (hs'step_of s.sve rfl hno_mp_s)
    have hret_ok : ∀ (v : BitVec 64),
        execRtSigprocmask s = applySyscallResult s (.retVal s.mem s.os v) →
        mtRetVal ms mainTid ts v ms' →
        ∃ s', Arm64.Step Program.pureMem s s' ∧ IsSingleThreadOf ms' s' := by
      intro v hdet hmt
      rcases hmt with ⟨sve', hvl, hmp_out, hms'⟩
      have hvl_s : sve'.vlLen = s.sve.vlLen := by rw [← hproj]; exact hvl
      refine ⟨{ execRtSigprocmask s with exclMon := none, sve := sve' }, hs'step_of sve' hvl_s hmp_out, ?_⟩
      rw [hms']
      refine setThread_isSingle honly hsh (by rw [hdet]; rfl) (by rw [hdet]; rfl) (by rw [hdet]; rfl) ?_ hawake hdepth
      rw [hdet, ← hproj]; rfl
    have hx0 : ts.regs.read 0#5 = s.readReg64 Reg.x0 := by rw [← hproj]; rfl
    have hx1 : ts.regs.read 1#5 = s.readReg64 Reg.x1 := by rw [← hproj]; rfl
    have hx2 : ts.regs.read 2#5 = s.readReg64 Reg.x2 := by rw [← hproj]; rfl
    have hx3 : ts.regs.read 3#5 = s.readReg64 Reg.x3 := by rw [← hproj]; rfl
    have hdet : execRtSigprocmask s = applySyscallResult s (AsmCore.execRtSigprocmask arm64Abi (arm64Args s) s.mem s.os) := rfl
    unfold AsmCore.execRtSigprocmask at hdet
    rw [hx0, hx1, hx2, hx3, hmem_eq, hts_sm, hts_sp, hsp_abrt, hsp_sh] at hsvc
    dsimp only [arm64Args] at hdet
    have hva : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by decide
    simp only [hva] at hdet
    by_cases c1 : (s.readReg64 Reg.x3 != 8#64) = true
    · simp only [c1, ↓reduceIte] at hsvc hdet; exact hret_ok (-EINVAL) hdet hsvc
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at hsvc hdet
      by_cases c2 : (s.readReg64 Reg.x1 != 0#64 && !decide ((s.readReg64 Reg.x1).toNat + 8 ≤ USER_VA_LIMIT)) = true
      · simp only [c2, ↓reduceIte] at hsvc hdet; exact hret_ok EFAULT_RET hdet hsvc
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at hsvc hdet
        by_cases c3 : (s.readReg64 Reg.x1 != 0#64 && !s.mem.allPerm (·.r) (s.readReg64 Reg.x1) 8) = true
        · simp only [c3, ↓reduceIte] at hsvc hdet; exact hret_ok EFAULT_RET hdet hsvc
        · simp only [c3, Bool.false_eq_true, ↓reduceIte] at hsvc hdet
          by_cases c4 : (s.readReg64 Reg.x1 != 0#64 && !s.mem.canRead (s.readReg64 Reg.x1) 8) = true
          · simp only [c4, ↓reduceIte, AsmCore.SyscallResult.trap, applySyscallResult] at hdet
            exact False.elim (hno_spm_trap _ (by rw [hdet]))
          · simp only [c4, Bool.false_eq_true, ↓reduceIte] at hsvc hdet
            by_cases c5 : (s.readReg64 Reg.x1 != 0#64 && (s.readReg64 Reg.x0).truncate 32 != 0#32 &&
                (s.readReg64 Reg.x0).truncate 32 != 1#32 && (s.readReg64 Reg.x0).truncate 32 != 2#32) = true
            · simp only [c5, ↓reduceIte] at hsvc hdet; exact hret_ok (-EINVAL) hdet hsvc
            · simp only [c5, Bool.false_eq_true, ↓reduceIte] at hsvc hdet
              let newMask :=
                if s.readReg64 Reg.x1 == 0#64 then s.os.sigMask
                else
                  let m := s.mem.read64 (s.readReg64 Reg.x1)
                  (if (s.readReg64 Reg.x0).truncate 32 == 0#32 then s.os.sigMask ||| m
                   else if (s.readReg64 Reg.x0).truncate 32 == 1#32 then s.os.sigMask &&& ~~~m
                   else m) &&& ~~~SIG_UNBLOCKABLE_MASK
              have hos1_sm : (if s.readReg64 Reg.x1 == 0#64 then s.os else s.os.setSigMask
                  ((if (s.readReg64 Reg.x0).truncate 32 == 0#32 then s.os.sigMask ||| s.mem.read64 (s.readReg64 Reg.x1)
                    else if (s.readReg64 Reg.x0).truncate 32 == 1#32 then s.os.sigMask &&& ~~~s.mem.read64 (s.readReg64 Reg.x1)
                    else s.mem.read64 (s.readReg64 Reg.x1)) &&& ~~~SIG_UNBLOCKABLE_MASK)).sigMask = newMask := by
                dsimp only [newMask]; split <;> rfl
              have hos1_sp : (if s.readReg64 Reg.x1 == 0#64 then s.os else s.os.setSigMask
                  ((if (s.readReg64 Reg.x0).truncate 32 == 0#32 then s.os.sigMask ||| s.mem.read64 (s.readReg64 Reg.x1)
                    else if (s.readReg64 Reg.x0).truncate 32 == 1#32 then s.os.sigMask &&& ~~~s.mem.read64 (s.readReg64 Reg.x1)
                    else s.mem.read64 (s.readReg64 Reg.x1)) &&& ~~~SIG_UNBLOCKABLE_MASK)).sigPending = SIGABRT_MASK := by
                split <;> exact hsp_abrt
              have hos1_sa : (if s.readReg64 Reg.x1 == 0#64 then s.os else s.os.setSigMask
                  ((if (s.readReg64 Reg.x0).truncate 32 == 0#32 then s.os.sigMask ||| s.mem.read64 (s.readReg64 Reg.x1)
                    else if (s.readReg64 Reg.x0).truncate 32 == 1#32 then s.os.sigMask &&& ~~~s.mem.read64 (s.readReg64 Reg.x1)
                    else s.mem.read64 (s.readReg64 Reg.x1)) &&& ~~~SIG_UNBLOCKABLE_MASK)).getSigAction LINUX_SIGABRT =
                  ms.shared.sigActions LINUX_SIGABRT := by
                split <;> (rw [hsa_eq]; rfl)
              have hc6 : (s.readReg64 Reg.x2 != 0#64 && decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) &&
                  s.mem.canWrite (s.readReg64 Reg.x2) 1 && !s.mem.canWrite (s.readReg64 Reg.x2) 8) = false := by
                cases h6 : (s.readReg64 Reg.x2 != 0#64 && decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) &&
                    s.mem.canWrite (s.readReg64 Reg.x2) 1 && !s.mem.canWrite (s.readReg64 Reg.x2) 8)
                · rfl
                · simp only [h6, ↓reduceIte, AsmCore.SyscallResult.trap, applySyscallResult] at hdet
                  exact False.elim (hno_spm_trap _ (by rw [hdet]))
              simp only [hc6, Bool.false_eq_true, ↓reduceIte] at hsvc hdet
              by_cases hdel : (SIGABRT_MASK &&& ~~~newMask == 0#64) = true
              · have hcl : clearIgnoredPending ms.shared.sigActions newMask SIGABRT_MASK = SIGABRT_MASK :=
                  clearIgnoredPending_sigabrt_eq _ _ hnotign
                have hrt0 : ((SIGABRT_MASK ||| 0#64) &&& ~~~newMask &&& ~~~POSIX_STD_SIG_MASK != 0#64) = false := by
                  have : (SIGABRT_MASK &&& ~~~POSIX_STD_SIG_MASK) = 0#64 := by decide
                  rw [BitVec.or_zero, BitVec.and_assoc, BitVec.and_comm (~~~newMask), ← BitVec.and_assoc, this, BitVec.zero_and]
                  rfl
                rw [hcl] at hsvc
                dsimp only [newMask] at hrt0
                simp only [hrt0, Bool.false_eq_true, ↓reduceIte] at hsvc
                simp only [hos1_sp, hos1_sm, hdel, ↓reduceIte] at hdet
                rcases hsvc with ⟨sve', hvl, hmp_out, hms'⟩
                have hvl_s : sve'.vlLen = s.sve.vlLen := by rw [← hproj]; exact hvl
                refine ⟨{ execRtSigprocmask s with exclMon := none, sve := sve' }, hs'step_of sve' hvl_s hmp_out, ?_⟩
                rw [hms']
                have hinv_eq : (if s.readReg64 Reg.x2 != 0#64 &&
                    (if s.readReg64 Reg.x2 == 0#64 then (s.mem, 0#64)
                     else if !decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8 then (s.mem, EFAULT_RET)
                     else (s.mem.writeBytes (s.readReg64 Reg.x2) (leBytes64 s.os.sigMask), 0#64)).2 == 0#64
                  then MtState.invalidateOtherMonitors ms.threads mainTid s.mem
                    (if s.readReg64 Reg.x2 == 0#64 then (s.mem, 0#64)
                     else if !decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8 then (s.mem, EFAULT_RET)
                     else (s.mem.writeBytes (s.readReg64 Reg.x2) (leBytes64 s.os.sigMask), 0#64)).1
                  else ms.threads) = ms.threads := by
                  by_cases hc : (s.readReg64 Reg.x2 != 0#64 &&
                    (if s.readReg64 Reg.x2 == 0#64 then (s.mem, 0#64)
                     else if !decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8 then (s.mem, EFAULT_RET)
                     else (s.mem.writeBytes (s.readReg64 Reg.x2) (leBytes64 s.os.sigMask), 0#64)).2 == 0#64) = true
                  · simp only [hc, ↓reduceIte]
                    exact invalidateOtherMonitors_single ms.threads honly _ _
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                rw [hinv_eq]
                refine setThread_isSingle_of_sh honly ?_ ?_ hawake hdepth
                · rw [hdet, hsh]
                  cases hset : (s.readReg64 Reg.x1 == 0#64) <;>
                    cases hold : (s.readReg64 Reg.x2 == 0#64) <;>
                    try (cases hbad : (!decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8)) <;>
                    rfl
                · rw [hdet]
                  have hts_sp_abrt : ts.sigPending = SIGABRT_MASK := hts_sp.trans hsp_abrt
                  cases hset : (s.readReg64 Reg.x1 == 0#64) <;>
                    cases hold : (s.readReg64 Reg.x2 == 0#64)
                  · cases hbad : (!decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8) <;> (
                      simp only [Bool.false_eq_true, ↓reduceIte, ← hproj,
                        MtState.setThread, MtState.toThreadSingle, 
                        AsmCore.SyscallResult.retVal, LinuxOsState.setSigMask, hts_sp_abrt])
                  · simp only [Bool.false_eq_true, ↓reduceIte, ← hproj,
                      MtState.setThread, MtState.toThreadSingle, 
                      AsmCore.SyscallResult.retVal, LinuxOsState.setSigMask, hts_sp_abrt]
                  · cases hbad : (!decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8) <;> (
                      simp only [Bool.false_eq_true, ↓reduceIte, ← hproj,
                        MtState.setThread, MtState.toThreadSingle, 
                        AsmCore.SyscallResult.retVal, hts_sp_abrt])
                  · simp only [↓reduceIte, ← hproj,
                      MtState.setThread, MtState.toThreadSingle, 
                      AsmCore.SyscallResult.retVal, hts_sp_abrt]
              · have hdel_eq : (SIGABRT_MASK &&& ~~~newMask == SIGABRT_MASK) = true := by
                  have hne0 : SIGABRT_MASK &&& ~~~newMask ≠ 0#64 := fun h => hdel (beq_iff_eq.mpr h)
                  exact beq_iff_eq.mpr (sigPending_eq_sigabrt_of_and (by
                    rw [BitVec.and_assoc, BitVec.and_comm (~~~newMask), ← BitVec.and_assoc,
                      show SIGABRT_MASK &&& ~~~SIGABRT_MASK = 0#64 by decide, BitVec.zero_and])
                    (by rw [BitVec.and_assoc, BitVec.and_comm (~~~newMask), ← BitVec.and_assoc]; simpa using hne0))
                simp only [hos1_sp, hos1_sm, hdel, hdel_eq, Bool.false_eq_true, ↓reduceIte] at hdet
                have hsa2 : ((if s.readReg64 Reg.x1 == 0#64 then s.os else s.os.setSigMask
                    ((if (s.readReg64 Reg.x0).truncate 32 == 0#32 then s.os.sigMask ||| s.mem.read64 (s.readReg64 Reg.x1)
                      else if (s.readReg64 Reg.x0).truncate 32 == 1#32 then s.os.sigMask &&& ~~~s.mem.read64 (s.readReg64 Reg.x1)
                      else s.mem.read64 (s.readReg64 Reg.x1)) &&& ~~~SIG_UNBLOCKABLE_MASK)).setSigPending
                    (SIGABRT_MASK &&& ~~~SIGABRT_MASK)).getSigAction LINUX_SIGABRT =
                    ms.shared.sigActions LINUX_SIGABRT := by
                  split <;> (rw [hsa_eq]; rfl)
                simp only [hsa2, hne_dfl, hne_ign, Bool.false_eq_true, ↓reduceIte, applySyscallResult] at hdet
                exact False.elim (hno_spm_trap _ (by rw [hdet]))

private theorem single_to_mtRtSigprocmaskStep {ms : MtState} {s s' : Arm64.State} {ts : ThreadState}
    (honly : ∀ t, t ≠ mainTid → ms.threads t = none)
    (hsh : ms.shared = SharedState.ofSingle s)
    (hproj : ms.toThreadSingle ts = s)
    (hawake : ts.futexWait = none)
    (hdepth : ts.sigTrampolineDepth = 0)
    (hproc : ms.shared.groupExit = none)
    (hsr : s.status = .Running)
    (hf : Program.pureMem.fetchState s = some (.system false 0#16))
    (hno_mp_s : s.sve.pendingMovprfx = none)
    (hspm : s.readReg64 Reg.x8 = SYS_RT_SIGPROCMASK)
    (hsig : SingleSigInv s)
    (hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hsvc : evalSvcRel Program.pureMem.svc s s') :
    ∃ ms', MtRtSigprocmaskStep Program.pureMem ms mainTid ts ms' ∧ IsSingleThreadOf ms' s' := by
  have hsp_sh : ms.shared.sharedSigPending = 0#64 := by rw [hsh]; rfl
  have hos : (ms.toThreadSingle ts).os = s.os := congrArg CpuState.os hproj
  have hts_sp : ts.sigPending = s.os.sigPending := by rw [← hos]; rfl
  have hts_sm : ts.sigMask = s.os.sigMask := by rw [← hos]; rfl
  have hmem_eq : ms.shared.mem = s.mem := by rw [← hproj]; rfl
  have hsa_eq : ms.shared.sigActions = s.os.sigActions := by rw [hsh]; rfl
  unfold MtRtSigprocmaskStep
  by_cases hleg : (ms.shared.sharedSigPending == 0#64 &&
      (ts.sigPending &&& ~~~SIGABRT_MASK) == 0#64 &&
      ((ts.sigPending &&& SIGABRT_MASK) == 0#64 ||
       (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
       (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN)) = true
  · simp only [hleg, ↓reduceIte, hproj]
    exact ⟨_, ⟨s', hsvc, rfl⟩,
      applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon hsvc).symm true hdepth⟩
  · have hleg_f : (ms.shared.sharedSigPending == 0#64 &&
        (ts.sigPending &&& ~~~SIGABRT_MASK) == 0#64 &&
        ((ts.sigPending &&& SIGABRT_MASK) == 0#64 ||
         (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL ||
         (ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN)) = false :=
      Bool.eq_false_iff.mpr hleg
    simp only [hsp_sh, hts_sp, hsig.2, beq_self_eq_true, Bool.true_and] at hleg_f
    have hsp_ne : (s.os.sigPending &&& SIGABRT_MASK) ≠ 0#64 := by
      intro h0; simp [h0] at hleg_f
    have hsp_abrt : s.os.sigPending = SIGABRT_MASK := sigPending_eq_sigabrt_of_and hsig.2 hsp_ne
    have hne_dfl : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL) = false := by
      cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_DFL) <;> simp [h1] at hleg_f ⊢
    have hne_ign : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) = false := by
      cases h1 : ((ms.shared.sigActions LINUX_SIGABRT).handler == SIG_IGN) <;> simp [h1] at hleg_f ⊢
    have hnotign : isSigIgnoredByAction LINUX_SIGABRT (ms.shared.sigActions LINUX_SIGABRT) = false := by
      unfold isSigIgnoredByAction; simp [hne_dfl, hne_ign]
    simp only [hleg, Bool.false_eq_true, ↓reduceIte]
    rcases hsvc with ⟨sRaw, sve', hdisp, hsve_vl, hsve_mp, hs'_eq⟩
    change Syscall.dispatch Syscall.standardTable s sRaw at hdisp
    unfold Syscall.dispatch at hdisp; rw [hspm, standardTable_find_rt_sigprocmask] at hdisp
    change sRaw = execRtSigprocmask s at hdisp; subst hdisp
    rw [execRtSigprocmask_wrap_eq s sve'] at hs'_eq
    have hsve_ts : sve'.vlLen = ts.sve.vlLen := by rw [← hproj] at hsve_vl; exact hsve_vl
    have hno_spm_trap : ∀ msg, (execRtSigprocmask s).status = .Exception msg → False := by
      intro msg htr
      refine hno_trap { execRtSigprocmask s with exclMon := none, sve := s.sve } msg htr
        (Arm64.Step.exec_svc hsr hf hno_mp_s ⟨execRtSigprocmask s, s.sve, ?_, rfl, hno_mp_s, ?_⟩)
      · show Syscall.dispatch Syscall.standardTable s (execRtSigprocmask s)
        unfold Syscall.dispatch; rw [hspm, standardTable_find_rt_sigprocmask]; rfl
      · exact (execRtSigprocmask_wrap_eq s s.sve).symm
    have hret_mk : ∀ (v : BitVec 64),
        execRtSigprocmask s = applySyscallResult s (.retVal s.mem s.os v) →
        ∃ ms', mtRetVal ms mainTid ts v ms' ∧ IsSingleThreadOf ms' s' := by
      intro v hdet
      refine ⟨_, ⟨sve', hsve_ts, hsve_mp, rfl⟩, ?_⟩
      rw [hs'_eq]
      refine setThread_isSingle honly hsh (by rw [hdet]; rfl) (by rw [hdet]; rfl) (by rw [hdet]; rfl) ?_ hawake hdepth
      rw [hdet, ← hproj]; rfl
    have hx0 : ts.regs.read 0#5 = s.readReg64 Reg.x0 := by rw [← hproj]; rfl
    have hx1 : ts.regs.read 1#5 = s.readReg64 Reg.x1 := by rw [← hproj]; rfl
    have hx2 : ts.regs.read 2#5 = s.readReg64 Reg.x2 := by rw [← hproj]; rfl
    have hx3 : ts.regs.read 3#5 = s.readReg64 Reg.x3 := by rw [← hproj]; rfl
    have hdet : execRtSigprocmask s = applySyscallResult s (AsmCore.execRtSigprocmask arm64Abi (arm64Args s) s.mem s.os) := rfl
    unfold AsmCore.execRtSigprocmask at hdet
    rw [hx0, hx1, hx2, hx3, hmem_eq, hts_sm, hts_sp, hsp_abrt, hsp_sh]
    dsimp only [arm64Args] at hdet
    have hva : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by decide
    simp only [hva] at hdet
    by_cases c1 : (s.readReg64 Reg.x3 != 8#64) = true
    · simp only [c1, ↓reduceIte] at hdet ⊢; exact hret_mk (-EINVAL) hdet
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
      by_cases c2 : (s.readReg64 Reg.x1 != 0#64 && !decide ((s.readReg64 Reg.x1).toNat + 8 ≤ USER_VA_LIMIT)) = true
      · simp only [c2, ↓reduceIte] at hdet ⊢; exact hret_mk EFAULT_RET hdet
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
        by_cases c3 : (s.readReg64 Reg.x1 != 0#64 && !s.mem.allPerm (·.r) (s.readReg64 Reg.x1) 8) = true
        · simp only [c3, ↓reduceIte] at hdet ⊢; exact hret_mk EFAULT_RET hdet
        · simp only [c3, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
          by_cases c4 : (s.readReg64 Reg.x1 != 0#64 && !s.mem.canRead (s.readReg64 Reg.x1) 8) = true
          · simp only [c4, ↓reduceIte, AsmCore.SyscallResult.trap, applySyscallResult] at hdet
            exact False.elim (hno_spm_trap _ (by rw [hdet]))
          · simp only [c4, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
            by_cases c5 : (s.readReg64 Reg.x1 != 0#64 && (s.readReg64 Reg.x0).truncate 32 != 0#32 &&
                (s.readReg64 Reg.x0).truncate 32 != 1#32 && (s.readReg64 Reg.x0).truncate 32 != 2#32) = true
            · simp only [c5, ↓reduceIte] at hdet ⊢; exact hret_mk (-EINVAL) hdet
            · simp only [c5, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
              let newMask :=
                if s.readReg64 Reg.x1 == 0#64 then s.os.sigMask
                else
                  let m := s.mem.read64 (s.readReg64 Reg.x1)
                  (if (s.readReg64 Reg.x0).truncate 32 == 0#32 then s.os.sigMask ||| m
                   else if (s.readReg64 Reg.x0).truncate 32 == 1#32 then s.os.sigMask &&& ~~~m
                   else m) &&& ~~~SIG_UNBLOCKABLE_MASK
              have hos1_sm : (if s.readReg64 Reg.x1 == 0#64 then s.os else s.os.setSigMask
                  ((if (s.readReg64 Reg.x0).truncate 32 == 0#32 then s.os.sigMask ||| s.mem.read64 (s.readReg64 Reg.x1)
                    else if (s.readReg64 Reg.x0).truncate 32 == 1#32 then s.os.sigMask &&& ~~~s.mem.read64 (s.readReg64 Reg.x1)
                    else s.mem.read64 (s.readReg64 Reg.x1)) &&& ~~~SIG_UNBLOCKABLE_MASK)).sigMask = newMask := by
                dsimp only [newMask]; split <;> rfl
              have hos1_sp : (if s.readReg64 Reg.x1 == 0#64 then s.os else s.os.setSigMask
                  ((if (s.readReg64 Reg.x0).truncate 32 == 0#32 then s.os.sigMask ||| s.mem.read64 (s.readReg64 Reg.x1)
                    else if (s.readReg64 Reg.x0).truncate 32 == 1#32 then s.os.sigMask &&& ~~~s.mem.read64 (s.readReg64 Reg.x1)
                    else s.mem.read64 (s.readReg64 Reg.x1)) &&& ~~~SIG_UNBLOCKABLE_MASK)).sigPending = SIGABRT_MASK := by
                split <;> exact hsp_abrt
              have hc6 : (s.readReg64 Reg.x2 != 0#64 && decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) &&
                  s.mem.canWrite (s.readReg64 Reg.x2) 1 && !s.mem.canWrite (s.readReg64 Reg.x2) 8) = false := by
                cases h6 : (s.readReg64 Reg.x2 != 0#64 && decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) &&
                    s.mem.canWrite (s.readReg64 Reg.x2) 1 && !s.mem.canWrite (s.readReg64 Reg.x2) 8)
                · rfl
                · simp only [h6, ↓reduceIte, AsmCore.SyscallResult.trap, applySyscallResult] at hdet
                  exact False.elim (hno_spm_trap _ (by rw [hdet]))
              simp only [hc6, Bool.false_eq_true, ↓reduceIte] at hdet ⊢
              by_cases hdel : (SIGABRT_MASK &&& ~~~newMask == 0#64) = true
              · have hcl : clearIgnoredPending ms.shared.sigActions newMask SIGABRT_MASK = SIGABRT_MASK :=
                  clearIgnoredPending_sigabrt_eq _ _ hnotign
                have hrt0 : ((SIGABRT_MASK ||| 0#64) &&& ~~~newMask &&& ~~~POSIX_STD_SIG_MASK != 0#64) = false := by
                  have : (SIGABRT_MASK &&& ~~~POSIX_STD_SIG_MASK) = 0#64 := by decide
                  rw [BitVec.or_zero, BitVec.and_assoc, BitVec.and_comm (~~~newMask), ← BitVec.and_assoc, this, BitVec.zero_and]
                  rfl
                rw [hcl]
                dsimp only [newMask] at hrt0
                simp only [hrt0, Bool.false_eq_true, ↓reduceIte]
                simp only [hos1_sp, hos1_sm, hdel, ↓reduceIte] at hdet
                refine ⟨_, ⟨sve', hsve_ts, hsve_mp, rfl⟩, ?_⟩
                rw [hs'_eq]
                have hinv_eq : (if s.readReg64 Reg.x2 != 0#64 &&
                    (if s.readReg64 Reg.x2 == 0#64 then (s.mem, 0#64)
                     else if !decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8 then (s.mem, EFAULT_RET)
                     else (s.mem.writeBytes (s.readReg64 Reg.x2) (leBytes64 s.os.sigMask), 0#64)).2 == 0#64
                  then MtState.invalidateOtherMonitors ms.threads mainTid s.mem
                    (if s.readReg64 Reg.x2 == 0#64 then (s.mem, 0#64)
                     else if !decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8 then (s.mem, EFAULT_RET)
                     else (s.mem.writeBytes (s.readReg64 Reg.x2) (leBytes64 s.os.sigMask), 0#64)).1
                  else ms.threads) = ms.threads := by
                  by_cases hc : (s.readReg64 Reg.x2 != 0#64 &&
                    (if s.readReg64 Reg.x2 == 0#64 then (s.mem, 0#64)
                     else if !decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8 then (s.mem, EFAULT_RET)
                     else (s.mem.writeBytes (s.readReg64 Reg.x2) (leBytes64 s.os.sigMask), 0#64)).2 == 0#64) = true
                  · simp only [hc, ↓reduceIte]
                    exact invalidateOtherMonitors_single ms.threads honly _ _
                  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
                rw [hinv_eq]
                refine setThread_isSingle_of_sh honly ?_ ?_ hawake hdepth
                · rw [hdet, hsh]
                  cases hset : (s.readReg64 Reg.x1 == 0#64) <;>
                    cases hold : (s.readReg64 Reg.x2 == 0#64) <;>
                    try (cases hbad : (!decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8)) <;>
                    rfl
                · rw [hdet]
                  have hts_sp_abrt : ts.sigPending = SIGABRT_MASK := hts_sp.trans hsp_abrt
                  cases hset : (s.readReg64 Reg.x1 == 0#64) <;>
                    cases hold : (s.readReg64 Reg.x2 == 0#64)
                  · cases hbad : (!decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8) <;> (
                      simp only [Bool.false_eq_true, ↓reduceIte, ← hproj,
                        MtState.setThread, MtState.toThreadSingle, 
                        AsmCore.SyscallResult.retVal, LinuxOsState.setSigMask, hts_sp_abrt])
                  · simp only [Bool.false_eq_true, ↓reduceIte, ← hproj,
                      MtState.setThread, MtState.toThreadSingle, 
                      AsmCore.SyscallResult.retVal, LinuxOsState.setSigMask, hts_sp_abrt]
                  · cases hbad : (!decide ((s.readReg64 Reg.x2).toNat + 8 ≤ USER_VA_LIMIT) || !s.mem.canWrite (s.readReg64 Reg.x2) 8) <;> (
                      simp only [Bool.false_eq_true, ↓reduceIte, ← hproj,
                        MtState.setThread, MtState.toThreadSingle, 
                        AsmCore.SyscallResult.retVal, hts_sp_abrt])
                  · simp only [↓reduceIte, ← hproj,
                      MtState.setThread, MtState.toThreadSingle, 
                      AsmCore.SyscallResult.retVal, hts_sp_abrt]
              · have hdel_eq : (SIGABRT_MASK &&& ~~~newMask == SIGABRT_MASK) = true := by
                  have hne0 : SIGABRT_MASK &&& ~~~newMask ≠ 0#64 := fun h => hdel (beq_iff_eq.mpr h)
                  exact beq_iff_eq.mpr (sigPending_eq_sigabrt_of_and (by
                    rw [BitVec.and_assoc, BitVec.and_comm (~~~newMask), ← BitVec.and_assoc,
                      show SIGABRT_MASK &&& ~~~SIGABRT_MASK = 0#64 by decide, BitVec.zero_and])
                    (by rw [BitVec.and_assoc, BitVec.and_comm (~~~newMask), ← BitVec.and_assoc]; simpa using hne0))
                simp only [hos1_sp, hos1_sm, hdel, hdel_eq, Bool.false_eq_true, ↓reduceIte] at hdet
                have hsa2 : ((if s.readReg64 Reg.x1 == 0#64 then s.os else s.os.setSigMask
                    ((if (s.readReg64 Reg.x0).truncate 32 == 0#32 then s.os.sigMask ||| s.mem.read64 (s.readReg64 Reg.x1)
                      else if (s.readReg64 Reg.x0).truncate 32 == 1#32 then s.os.sigMask &&& ~~~s.mem.read64 (s.readReg64 Reg.x1)
                      else s.mem.read64 (s.readReg64 Reg.x1)) &&& ~~~SIG_UNBLOCKABLE_MASK)).setSigPending
                    (SIGABRT_MASK &&& ~~~SIGABRT_MASK)).getSigAction LINUX_SIGABRT =
                    ms.shared.sigActions LINUX_SIGABRT := by
                  split <;> (rw [hsa_eq]; rfl)
                simp only [hsa2, hne_dfl, hne_ign, Bool.false_eq_true, ↓reduceIte, applySyscallResult] at hdet
                exact False.elim (hno_spm_trap _ (by rw [hdet]))

private theorem sigabrt_and_not_sigMaskBit_of_ne {p : BitVec 64} {sig : BitVec 32}
    (hp : (p &&& ~~~SIGABRT_MASK) = 0#64) (hne : sig ≠ LINUX_SIGABRT) :
    p &&& ~~~sigMaskBit sig = p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hpi := congrArg (fun x => x.getLsbD i) hp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hpi ⊢
  by_cases hp1 : p.getLsbD i = true
  · rw [hp1] at hpi ⊢
    have habrt : SIGABRT_MASK.getLsbD i = true := by
      cases ha : SIGABRT_MASK.getLsbD i <;> simp [ha] at hpi ⊢
    have hi5 : i = 5 :=
      Classical.byContradiction fun h5 => by
        rw [sigabrt_getLsbD_false_of_ne5 hi h5] at habrt; cases habrt
    subst hi5
    have hbit5 : (sigMaskBit sig).getLsbD 5 = false := by
      unfold sigMaskBit
      by_cases hr : 1 ≤ sig.toNat ∧ sig.toNat ≤ 64
      · simp only [hr, and_self, decide_true, ↓reduceIte]
        have hne6 : sig.toNat ≠ 6 := fun h6 => hne (BitVec.eq_of_toNat_eq h6)
        have h1 : sig.toNat - 1 ≠ 5 := by omega
        simp; omega
      · simp [hr]
    rw [hbit5]; rfl
  · simp [hp1]

private theorem mtRtSigactionFlushStep_eq_apply {ms : MtState} {s s' : Arm64.State} {ts : ThreadState}
    (honly : ∀ t, t ≠ mainTid → ms.threads t = none)
    (hsh : ms.shared = SharedState.ofSingle s)
    (hproj : ms.toThreadSingle ts = s)
    (hnr : s.readReg64 Reg.x8 = SYS_RT_SIGACTION)
    (hflush : isMtRtSigactionFlush s = true)
    (hsig : SingleSigInv s)
    (heval : evalSvcRel Program.pureMem.svc s s') :
    let bit := sigMaskBit ((ts.regs.read 0#5).truncate 32)
    let ms1 := ms.applyThreadSingle mainTid ts s' none true
    ({ shared := { ms1.shared with sharedSigPending := ms1.shared.sharedSigPending &&& ~~~bit }
       threads := fun t => (ms1.threads t).map fun tts =>
         if tts.status == .Running then { tts with sigPending := tts.sigPending &&& ~~~bit } else tts } : MtState) =
      ms1 := by
  have hx0 : (ts.regs.read 0#5).truncate 32 = (s.readReg64 Reg.x0).truncate 32 := by rw [← hproj]; rfl
  let signum := (s.readReg64 Reg.x0).truncate 32
  let bit := sigMaskBit signum
  have hsp_s' : s'.os.sigPending &&& ~~~bit = s'.os.sigPending := by
    rcases heval with ⟨sRaw, sve', hdisp, _, _, hs'⟩
    change Syscall.dispatch Syscall.standardTable s sRaw at hdisp
    unfold Syscall.dispatch at hdisp; rw [hnr, standardTable_find_rt_sigaction] at hdisp
    change sRaw = execRtSigaction s at hdisp; subst hdisp
    have hos' : s'.os = (execRtSigaction s).os := by rw [hs']; rfl
    rw [hos']
    unfold execRtSigaction AsmCore.execRtSigaction
    dsimp only [arm64Args, applySyscallResult]
    by_cases habrt : signum = LINUX_SIGABRT
    · unfold isMtRtSigactionFlush at hflush
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hflush
      rcases hflush with ⟨⟨⟨⟨⟨⟨hsz, hact0⟩, hactov⟩, hcr⟩, hpos⟩, hle64⟩, hign⟩
      have hallr : s.mem.allPerm (·.r) (s.readReg64 Reg.x1) 32 = true := by
        unfold Mem.canRead at hcr; exact ((Bool.and_eq_true _ _).mp hcr).1
      have hign_eq : s.mem.read64 (s.readReg64 Reg.x1) = SIG_IGN := by
        unfold isSigIgnoredByAction at hign
        dsimp only [signum] at habrt
        rw [habrt] at hign
        have hdfl : defaultSigDisposition LINUX_SIGABRT = .terminate := rfl
        simp only [hdfl, beq_iff_eq, bne_iff_ne, Bool.and_eq_true, Bool.or_eq_true] at hign
        rcases hign.2 with h1 | ⟨_, h2⟩
        · exact h1
        · cases h2
      have hnot_kill : (LINUX_SIGABRT == LINUX_SIGKILL) = false := by decide
      have hnot_stop : (LINUX_SIGABRT == LINUX_SIGSTOP) = false := by decide
      have hne_sz : (s.readReg64 Reg.x3 != 8#64) = false := by simp [hsz]
      have hne_act : (s.readReg64 Reg.x1 == 0#64) = false := beq_false_of_ne hact0
      have hne_gt : decide (LINUX_SIGABRT.toNat > 64) = false := by decide
      have h_sle : LINUX_SIGABRT.sle 0#32 = false := by decide
      have h_os1_sp : (s.os.sigPending &&& ~~~SIGABRT_MASK) = 0#64 := hsig.2
      have hva : (BitVec.ofNat 64 USER_VA_LIMIT).toNat = USER_VA_LIMIT := by decide
      dsimp only [bit, signum] at habrt ⊢
      simp only [hva, hne_sz, hactov, hallr, hcr, habrt, h_sle, hne_gt, hnot_kill, hnot_stop, hne_act, hign_eq,
        decide_true, Bool.not_true, Bool.or_false, Bool.and_false, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte, LinuxOsState.setSigAction, LinuxOsState.setSigPending, h_os1_sp]
      repeat' (first | exact BitVec.zero_and | split)
    · have hsp_eq : (AsmCore.execRtSigaction arm64Abi (arm64Args s) s.mem s.os).os.sigPending = s.os.sigPending := by
        unfold AsmCore.execRtSigaction
        dsimp only [arm64Args]
        have hne_b : ((s.readReg64 Reg.x0).truncate 32 == LINUX_SIGABRT) = false := beq_false_of_ne habrt
        have hite : ∀ {c : Prop} [Decidable c] {a b : AsmCore.SyscallResult},
            a.os.sigPending = s.os.sigPending → b.os.sigPending = s.os.sigPending →
            (if c then a else b).os.sigPending = s.os.sigPending := by
          intro c _ a b ha hb; split <;> assumption
        refine hite rfl (hite rfl (hite rfl (hite rfl (hite rfl ?_))))
        have hos1_sp : (if s.readReg64 Reg.x1 == 0#64 then s.os else
            if ((s.readReg64 Reg.x0).truncate 32 == LINUX_SIGABRT && s.mem.read64 (s.readReg64 Reg.x1) == SIG_IGN) = true then
              (s.os.setSigAction ((s.readReg64 Reg.x0).truncate 32)
                { handler := s.mem.read64 (s.readReg64 Reg.x1),
                  flags := s.mem.read64 (s.readReg64 Reg.x1 + 8#64) &&& arm64Abi.uapiSaFlags,
                  restorer := s.mem.read64 (s.readReg64 Reg.x1 + 16#64),
                  mask := s.mem.read64 (s.readReg64 Reg.x1 + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK }).setSigPending
                ((s.os.setSigAction ((s.readReg64 Reg.x0).truncate 32)
                  { handler := s.mem.read64 (s.readReg64 Reg.x1),
                    flags := s.mem.read64 (s.readReg64 Reg.x1 + 8#64) &&& arm64Abi.uapiSaFlags,
                    restorer := s.mem.read64 (s.readReg64 Reg.x1 + 16#64),
                    mask := s.mem.read64 (s.readReg64 Reg.x1 + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK }).sigPending &&& ~~~SIGABRT_MASK)
            else s.os.setSigAction ((s.readReg64 Reg.x0).truncate 32)
              { handler := s.mem.read64 (s.readReg64 Reg.x1),
                flags := s.mem.read64 (s.readReg64 Reg.x1 + 8#64) &&& arm64Abi.uapiSaFlags,
                restorer := s.mem.read64 (s.readReg64 Reg.x1 + 16#64),
                mask := s.mem.read64 (s.readReg64 Reg.x1 + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK }).sigPending = s.os.sigPending := by
          simp only [hne_b, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          split <;> rfl
        exact hite hos1_sp (hite hos1_sp (hite (hite hos1_sp hos1_sp) hos1_sp))
      have hsp' : (applySyscallResult s (AsmCore.execRtSigaction arm64Abi (arm64Args s) s.mem s.os)).os.sigPending = s.os.sigPending := hsp_eq
      change (applySyscallResult s (AsmCore.execRtSigaction arm64Abi (arm64Args s) s.mem s.os)).os.sigPending &&& ~~~bit =
        (applySyscallResult s (AsmCore.execRtSigaction arm64Abi (arm64Args s) s.mem s.os)).os.sigPending
      rw [hsp']
      exact sigabrt_and_not_sigMaskBit_of_ne hsig.2 habrt
  dsimp only
  rw [hx0]
  cases hms1 : ms.applyThreadSingle mainTid ts s' none true with
  | mk sh1 th1 =>
    have hsp0 : sh1.sharedSigPending = 0#64 := by
      have : sh1.sharedSigPending = (ms.applyThreadSingle mainTid ts s' none true).shared.sharedSigPending := by rw [hms1]
      rw [this]; unfold MtState.applyThreadSingle; rw [hsh]; rfl
    congr 1
    · cases sh1 with
      | mk sl ic cp =>
        congr 1
        cases sl
        dsimp only at hsp0 ⊢
        simp only [hsp0, BitVec.zero_and]
    · funext t
      have hth1 : th1 t = (ms.applyThreadSingle mainTid ts s' none true).threads t := by rw [hms1]
      by_cases ht : t = mainTid
      · subst ht
        have hmain1 : th1 mainTid = some {
            regs := s'.regs, vregs := s'.vregs, sp := s'.sp, pc := s'.pc, pstate := s'.pstate,
            tpidrEl0 := s'.tpidrEl0, fpsr := s'.fpsr, fpcr := s'.fpcr, tbi0 := s'.tbi0, dit := s'.dit,
            exclFails := s'.exclFails, sve := s'.sve, exclMon := none, status := s'.status,
            sigAltStack := s'.os.sigAltStack, sigMask := s'.os.sigMask, sigPending := s'.os.sigPending,
            clearChildTid := ts.clearChildTid, futexWait := none, sigTrampolineDepth := ts.sigTrampolineDepth } := by
          rw [hth1]; unfold MtState.applyThreadSingle MtState.invalidateOtherMonitors; simp
        dsimp only
        rw [hmain1]
        dsimp only [bit, signum] at hsp_s'
        simp only [Option.map_some]
        split <;> simp [hsp_s']
      · have hnone1 : th1 t = none := by
          rw [hth1]; unfold MtState.applyThreadSingle MtState.invalidateOtherMonitors; simp [ht, honly t ht]
        dsimp only
        rw [hnone1]; rfl

/-- Exact single-step monitored backward simulation for `Program.pureMem`: when single-threaded
    `s` cannot trap with `.Exception`, every `MtStep Program.pureMem ms tid ms'` from `ms`
    steps `tid = mainTid` and matches an `Arm64.Step Program.pureMem s s'` preserving
    `IsSingleThreadMonOf ms' s' (arm64ExclMonNext Program.pureMem s s' mon)`. -/
theorem mt_to_single_step_mon_pureMem
    {ms ms' : MtState} {tid : Tid} {s : Arm64.State} {mon : Bool}
    (his : IsSingleThreadMonOf ms s mon)
    (_hready : arm64ExclMonReady Program.pureMem s mon)
    (hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hstep : MtStep Program.pureMem ms tid ms')
    (hsig : SingleSigInv s := by exact ⟨by decide, by decide⟩) :
    tid = mainTid ∧ ∃ s', Arm64.Step Program.pureMem s s' ∧
      IsSingleThreadMonOf ms' s' (arm64ExclMonNext Program.pureMem s s' mon) := by
  rcases his with ⟨⟨ts, hmain, honly, hsh, hproj, hawake, hdepth⟩, _⟩
  have htid_eq := mtStep_tid_eq_main honly hstep
  subst htid_eq
  refine ⟨rfl, ?_⟩
  have hs_run : ∀ (h_ts_run : ts.status = .Running), s.status = .Running := by
    intro h; rw [← hproj]; exact h
  have hs_mem : ms.shared.mem = s.mem := by rw [← hproj]; rfl
  have hmono_none : ms.shared.monoNs = none := by rw [hsh]; rfl
  cases hstep with
  | deliver_sig _ _ htid _ _ _ hdel _ =>
    rw [hmain] at htid; injection htid with hts; subst hts
    rw [isDeliverableSig_false_of_isSingle _ hsh hproj hsig] at hdel; cases hdel
  | exec_rt_sigreturn_trampoline _ _ htid _ _ hd _ _ =>
    rw [hmain] at htid; injection htid with hts; subst hts; omega
  | futex_signal_wake _ _ htid _ hwait _ _ =>
    rw [hmain] at htid; injection htid with hts; subst hts
    rw [hawake] at hwait; cases hwait
  | futex_spurious_wake _ htid _ hwait _ _ =>
    rw [hmain] at htid; injection htid with hts; subst hts
    rw [hawake] at hwait; cases hwait
  | futex_deadlock_stutter _ htid _ hwait _ _ =>
    rw [hmain] at htid; injection htid with hts; subst hts
    rw [hawake] at hwait; cases hwait
  | halt_unmapped hproc htid hrun _ _ hfetch =>
    rw [hmain] at htid; injection htid with hts; subst hts
    have hf : Program.pureMem.fetchState s = none := by
      rw [← hproj]; exact hfetch
    refine ⟨{ s with status := .Halted }, Arm64.Step.halt_unmapped (hs_run hrun) hf, ?_, trivial⟩
    rw [hproj]
    exact applyThreadSingle_isSingle honly hsh hproc ts.exclMon (by rw [← hproj]; rfl) false hdepth
  | exec hproc htid hrun _ hfetch hnot_svc hexec =>
    rw [hmain] at htid; injection htid with hts; subst hts
    rw [hproj] at hfetch hexec
    exact ⟨_, Arm64.Step.exec (hs_run hrun) hfetch hnot_svc hexec,
      applyThreadExec_isSingle honly hsh hproc hdepth, trivial⟩
  | exec_svc_movprfx hproc htid hrun _ hfetch hmp =>
    rw [hmain] at htid; injection htid with hts; subst hts
    have hf : Program.pureMem.fetchState s = some (.system false 0#16) := by
      rw [← hproj]; exact hfetch
    have hmp_s : s.sve.pendingMovprfx.isSome = true := by rw [← hproj]; exact hmp
    refine ⟨s.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX"),
      Arm64.Step.exec_svc_movprfx (hs_run hrun) hf hmp_s, ?_, trivial⟩
    rw [hproj]
    exact applyThreadSingle_isSingle honly hsh hproc ts.exclMon (by rw [← hproj]; rfl) false hdepth
  | exec_svc hproc htid hrun _ hfetch hno_mp hsvc =>
    rw [hmain] at htid; injection htid with hts; subst hts
    have hf : Program.pureMem.fetchState s = some (.system false 0#16) := by
      rw [← hproj]; exact hfetch
    have hno_mp_s : s.sve.pendingMovprfx = none := by rw [← hproj]; exact hno_mp
    have hsr := hs_run hrun
    unfold MtSvcStep at hsvc
    rw [hproj] at hsvc
    dsimp only [Program.pureMem, Program.pureWithSvc] at hsvc
    by_cases hclone : s.readReg64 Reg.x8 = SYS_CLONE
    · exact False.elim (hno_trap _ _ rfl (single_step_clone_traps hsr hf hno_mp_s hclone))
    · have hclone_b : (s.readReg64 Reg.x8 == SYS_CLONE) = false := by simp [hclone]
      rw [hclone_b] at hsvc; simp only [Bool.false_eq_true, ↓reduceIte] at hsvc
      by_cases hexit : s.readReg64 Reg.x8 = SYS_EXIT
      · have hexit_b : (s.readReg64 Reg.x8 == SYS_EXIT) = true := by simp [hexit]
        rw [hexit_b] at hsvc; simp only [↓reduceIte] at hsvc
        unfold MtExitThreadStep at hsvc
        rw [hproj] at hsvc
        rcases hsvc with ⟨isLast, sve', hsve_vl, hsve_mp, hisLast, hms'⟩
        have hnoOther : ms.noOtherLiveThreads mainTid := by
          intro t _ ht hget; rw [honly t ht] at hget; cases hget
        have hisLastT : isLast = true := hisLast.mpr hnoOther
        subst hisLastT
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hms'
        have hsve_vl_s : sve'.vlLen = s.sve.vlLen := by rw [← hproj]; exact hsve_vl
        let s' := { execExit s with exclMon := none, sve := sve' }
        have hs'step : Arm64.Step Program.pureMem s s' := by
          refine Arm64.Step.exec_svc hsr hf hno_mp_s ⟨execExit s, sve', ?_, hsve_vl_s, hsve_mp, ?_⟩
          · show Syscall.dispatch Syscall.standardTable s (execExit s)
            unfold Syscall.dispatch
            rw [hexit, standardTable_find_exit]
            rfl
          · exact (wrapSvcState_same_mem_tpidr s (execExit s) sve' rfl rfl).symm
        refine ⟨s', hs'step, ?_, trivial⟩
        rw [hms']
        exact exit_isSingle hmain honly hsh hproj hawake hdepth sve'
      · have hexit_b : (s.readReg64 Reg.x8 == SYS_EXIT) = false := by simp [hexit]
        rw [hexit_b] at hsvc; simp only [Bool.false_eq_true, ↓reduceIte] at hsvc
        by_cases hexitg : s.readReg64 Reg.x8 = SYS_EXIT_GROUP
        · have hexitg_b : (s.readReg64 Reg.x8 == SYS_EXIT_GROUP) = true := by simp [hexitg]
          rw [hexitg_b] at hsvc; simp only [↓reduceIte] at hsvc
          unfold MtExitGroupStep at hsvc
          rw [hproj] at hsvc
          rcases hsvc with ⟨sve', hsve_vl, hsve_mp, hms'⟩
          have hsve_vl_s : sve'.vlLen = s.sve.vlLen := by rw [← hproj]; exact hsve_vl
          let s' := { execExit s with exclMon := none, sve := sve' }
          have hs'step : Arm64.Step Program.pureMem s s' := by
            refine Arm64.Step.exec_svc hsr hf hno_mp_s ⟨execExit s, sve', ?_, hsve_vl_s, hsve_mp, ?_⟩
            · show Syscall.dispatch Syscall.standardTable s (execExit s)
              unfold Syscall.dispatch
              rw [hexitg, standardTable_find_exit_group]
              rfl
            · exact (wrapSvcState_same_mem_tpidr s (execExit s) sve' rfl rfl).symm
          refine ⟨s', hs'step, ?_, trivial⟩
          rw [hms']
          exact exit_isSingle hmain honly hsh hproj hawake hdepth sve'
        · have hexitg_b : (s.readReg64 Reg.x8 == SYS_EXIT_GROUP) = false := by simp [hexitg]
          rw [hexitg_b] at hsvc; simp only [Bool.false_eq_true, ↓reduceIte] at hsvc
          by_cases hgtid : s.readReg64 Reg.x8 = SYS_GETTID
          · have hgtid_b : (s.readReg64 Reg.x8 == SYS_GETTID) = true := by simp [hgtid]
            rw [hgtid_b] at hsvc; simp only [↓reduceIte] at hsvc
            rcases hsvc with ⟨sve', hsve_vl, hsve_mp, hms'⟩
            have hsve_vl_s : sve'.vlLen = s.sve.vlLen := by rw [← hproj]; exact hsve_vl
            let s' := { execGetpid s with exclMon := none, sve := sve' }
            have hs'step : Arm64.Step Program.pureMem s s' := by
              refine Arm64.Step.exec_svc hsr hf hno_mp_s ⟨execGetpid s, sve', ?_, hsve_vl_s, hsve_mp, ?_⟩
              · show Syscall.dispatch Syscall.standardTable s (execGetpid s)
                unfold Syscall.dispatch
                rw [hgtid, standardTable_find_gettid]
                rfl
              · exact (wrapSvcState_same_mem_tpidr s (execGetpid s) sve' rfl rfl).symm
            refine ⟨s', hs'step, ?_, trivial⟩
            rw [hms']
            refine setThread_isSingle honly hsh rfl rfl rfl ?_ hawake hdepth
            dsimp only [s']; rw [← hproj]; rfl
          · have hgtid_b : (s.readReg64 Reg.x8 == SYS_GETTID) = false := by simp [hgtid]
            rw [hgtid_b] at hsvc; simp only [Bool.false_eq_true, ↓reduceIte] at hsvc
            by_cases hstid : s.readReg64 Reg.x8 = SYS_SET_TID_ADDRESS
            · have hstid_b : (s.readReg64 Reg.x8 == SYS_SET_TID_ADDRESS) = true := by simp [hstid]
              rw [hstid_b] at hsvc; simp only [↓reduceIte] at hsvc
              rcases hsvc with ⟨sve', hsve_vl, hsve_mp, hms'⟩
              have hsve_vl_s : sve'.vlLen = s.sve.vlLen := by rw [← hproj]; exact hsve_vl
              let s' := { execSetTidAddress s with exclMon := none, sve := sve' }
              have hs'step : Arm64.Step Program.pureMem s s' := by
                refine Arm64.Step.exec_svc hsr hf hno_mp_s ⟨execSetTidAddress s, sve', ?_, hsve_vl_s, hsve_mp, ?_⟩
                · show Syscall.dispatch Syscall.standardTable s (execSetTidAddress s)
                  unfold Syscall.dispatch
                  rw [hstid, standardTable_find_set_tid_address]
                  rfl
                · exact (wrapSvcState_same_mem_tpidr s (execSetTidAddress s) sve' rfl rfl).symm
              refine ⟨s', hs'step, ?_, trivial⟩
              rw [hms']
              refine setThread_isSingle honly hsh rfl rfl rfl ?_ hawake hdepth
              dsimp only [s']; rw [← hproj]; rfl
            · have hstid_b : (s.readReg64 Reg.x8 == SYS_SET_TID_ADDRESS) = false := by simp [hstid]
              rw [hstid_b] at hsvc; simp only [Bool.false_eq_true, ↓reduceIte] at hsvc
              by_cases hfutex : s.readReg64 Reg.x8 = SYS_FUTEX
              · have hfutex_b : (s.readReg64 Reg.x8 == SYS_FUTEX) = true := by simp [hfutex]
                rw [hfutex_b] at hsvc; simp only [↓reduceIte] at hsvc
                unfold MtFutexStep at hsvc
                rw [hproj] at hsvc
                by_cases hwk : ((s.readReg64 Reg.x1).truncate 32 &&& 0xffffff7f#32) = FUTEX_WAKE
                · have hs'_mem : (execFutex s).mem = s.mem := by
                    unfold execFutex AsmCore.execFutex
                    dsimp only
                    repeat (first | rfl | split)
                  have hs'step_of : ∀ (sveOut : SveState), sveOut.vlLen = s.sve.vlLen →
                      sveOut.pendingMovprfx = none →
                      Arm64.Step Program.pureMem s { execFutex s with exclMon := none, sve := sveOut } := by
                    intro sveOut hvl hmp_out
                    refine Arm64.Step.exec_svc hsr hf hno_mp_s ⟨execFutex s, sveOut, ?_, hvl, hmp_out, ?_⟩
                    · show Syscall.dispatch Syscall.standardTable s (execFutex s)
                      unfold Syscall.dispatch
                      rw [hfutex, standardTable_find_futex]
                      rfl
                    · exact (wrapSvcState_same_mem_tpidr s (execFutex s) sveOut hs'_mem rfl).symm
                  have hnw : (FUTEX_WAKE == FUTEX_WAIT) = false := by decide
                  have hnwb : ((FUTEX_WAKE &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false := by decide
                  have hnwkB : (FUTEX_WAKE == FUTEX_WAKE_BITSET) = false := by decide
                  simp only [hwk, hnw, hnwb, hnwkB, beq_self_eq_true, Bool.false_or, Bool.true_or,
                    Bool.false_and, Bool.false_eq_true, ↓reduceIte, futexKeyCheck] at hsvc
                  rcases hsvc with ⟨sve', hsve_vl, hsve_mp, hsvc⟩
                  have hsve_vl_s : sve'.vlLen = s.sve.vlLen := by rw [← hproj]; exact hsve_vl
                  let sRaw := execFutex s
                  let s' := { sRaw with exclMon := none, sve := sve' }
                  have hs'_eq : sRaw = execFutex s := rfl
                  unfold execFutex liftHandler AsmCore.execFutex at hs'_eq
                  have hne_wk : (((s.readReg64 Reg.x1).truncate 32 &&& 0xffffff7f#32) != FUTEX_WAKE) = false := by
                    simp [hwk]
                  simp only [hne_wk, Bool.false_eq_true, ↓reduceIte] at hs'_eq
                  by_cases halign : (s.readReg64 Reg.x0).toNat % 4 != 0
                  · simp only [halign, ↓reduceIte] at hsvc hs'_eq
                    refine ⟨s', hs'step_of sve' hsve_vl_s hsve_mp, ?_, trivial⟩
                    rw [hsvc]
                    refine setThread_isSingle honly hsh (by dsimp only [s']; rw [hs'_eq]; rfl)
                      (by dsimp only [s']; rw [hs'_eq]; rfl)
                      (by dsimp only [s']; rw [hs'_eq]; rfl) ?_ hawake hdepth
                    dsimp only [s']; rw [hs'_eq, ← hproj]; rfl
                  · simp only [halign, Bool.false_eq_true, ↓reduceIte] at hsvc hs'_eq
                    have hva_eq : (arm64Abi.userVaLimit).toNat = USER_VA_LIMIT := by decide
                    rw [hva_eq] at hs'_eq
                    by_cases hva : !decide ((s.readReg64 Reg.x0).toNat + 4 ≤ USER_VA_LIMIT)
                    · simp only [hva, ↓reduceIte] at hsvc hs'_eq
                      refine ⟨s', hs'step_of sve' hsve_vl_s hsve_mp, ?_, trivial⟩
                      rw [hsvc]
                      refine setThread_isSingle honly hsh (by dsimp only [s']; rw [hs'_eq]; rfl)
                        (by dsimp only [s']; rw [hs'_eq]; rfl)
                        (by dsimp only [s']; rw [hs'_eq]; rfl) ?_ hawake hdepth
                      dsimp only [s']; rw [hs'_eq, ← hproj]; rfl
                    · simp only [hva, Bool.false_eq_true, ↓reduceIte] at hsvc hs'_eq
                      rw [hs_mem] at hsvc
                      by_cases hpriv : ((s.readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32 ||
                          s.mem.canWrite (s.readReg64 Reg.x0) 4
                      · simp only [hpriv, ↓reduceIte] at hsvc hs'_eq
                        refine ⟨s', hs'step_of sve' hsve_vl_s hsve_mp, ?_, trivial⟩
                        rcases hsvc with ⟨woken, wokenSves, _, _, hwaiters, hms'⟩
                        have hw_nil : woken = [] := by
                          cases woken with
                          | nil => rfl
                          | cons wt ws =>
                            obtain ⟨wts, hget, _, hfw_some, _⟩ := hwaiters wt (by simp)
                            by_cases hwt : wt = mainTid
                            · subst hwt; rw [hmain] at hget; injection hget with hts; subst hts
                              rw [hawake] at hfw_some; cases hfw_some
                            · rw [honly wt hwt] at hget; cases hget
                        subst hw_nil
                        have hms'_set : ms' = ms.setThread mainTid
                            { ts with regs := ts.regs.write 0#5 0#64, pc := ts.pc + 4#64, exclMon := none, sve := sve' } := by
                          rw [hms']
                          ext <;> simp [MtState.setThread]
                        rw [hms'_set]
                        refine setThread_isSingle honly hsh (by dsimp only [s']; rw [hs'_eq]; rfl)
                          (by dsimp only [s']; rw [hs'_eq]; rfl)
                          (by dsimp only [s']; rw [hs'_eq]; rfl) ?_ hawake hdepth
                        dsimp only [s']; rw [hs'_eq, ← hproj]; rfl
                      · simp only [hpriv, Bool.false_eq_true, ↓reduceIte] at hsvc hs'_eq
                        by_cases hread : !s.mem.allPerm (·.r) (s.readReg64 Reg.x0) 4
                        · simp only [hread, ↓reduceIte] at hsvc hs'_eq
                          refine ⟨s', hs'step_of sve' hsve_vl_s hsve_mp, ?_, trivial⟩
                          rw [hsvc]
                          refine setThread_isSingle honly hsh (by dsimp only [s']; rw [hs'_eq]; rfl)
                            (by dsimp only [s']; rw [hs'_eq]; rfl)
                            (by dsimp only [s']; rw [hs'_eq]; rfl) ?_ hawake hdepth
                          dsimp only [s']; rw [hs'_eq, ← hproj]; rfl
                        · simp only [hread, Bool.false_eq_true, ↓reduceIte] at hsvc hs'_eq
                          have hs'_trap : { execFutex s with exclMon := none, sve := s.sve } =
                              { s.setStatus (.Exception "unmodeled shared futex on non-writable memory") with exclMon := none } := by
                            change { sRaw with exclMon := none, sve := s.sve } = _
                            rw [hs'_eq]; rfl
                          exact False.elim (hno_trap _ _ (by rw [hs'_trap]; rfl) (hs'step_of s.sve rfl hno_mp_s))
                · exact False.elim (hno_trap _ _ rfl (single_step_futex_wait_traps hsr hf hno_mp_s hfutex hwk))
              · have hfutex_b : (s.readReg64 Reg.x8 == SYS_FUTEX) = false := by simp [hfutex]
                rw [hfutex_b] at hsvc; simp only [Bool.false_eq_true, ↓reduceIte] at hsvc
                by_cases htgkill : s.readReg64 Reg.x8 = SYS_TGKILL
                · simp only [htgkill, beq_self_eq_true, ↓reduceIte] at hsvc
                  obtain ⟨s', hs', his'⟩ :=
                    mtTgkillStep_to_single hmain honly hsh hproj hawake hdepth hproc hrun hsr hf hno_mp_s htgkill hno_trap hsvc
                  exact ⟨s', hs', his', trivial⟩
                · have htg_b : (s.readReg64 Reg.x8 == SYS_TGKILL) = false := by simp [htgkill]
                  rw [htg_b] at hsvc; simp only [Bool.false_eq_true, ↓reduceIte] at hsvc
                  by_cases hspm : s.readReg64 Reg.x8 = SYS_RT_SIGPROCMASK
                  · simp only [hspm, beq_self_eq_true, ↓reduceIte] at hsvc
                    obtain ⟨s', hs', his'⟩ :=
                      mtRtSigprocmaskStep_to_single honly hsh hproj hawake hdepth hproc hsr hf hno_mp_s hspm hsig hno_trap hsvc
                    exact ⟨s', hs', his', trivial⟩
                  · have hspm_b : (s.readReg64 Reg.x8 == SYS_RT_SIGPROCMASK) = false := by simp [hspm]
                    rw [hspm_b] at hsvc; simp only [Bool.false_eq_true, ↓reduceIte] at hsvc
                    by_cases hsrnr : s.readReg64 Reg.x8 = SYS_RT_SIGRETURN
                    · exact False.elim (hno_trap _ _ rfl (single_step_rt_sigreturn_traps hsr hf hno_mp_s hsrnr))
                    · have hsrnr_b : (s.readReg64 Reg.x8 == SYS_RT_SIGRETURN) = false := by simp [hsrnr]
                      rw [hsrnr_b] at hsvc; simp only [Bool.false_eq_true, ↓reduceIte] at hsvc
                      by_cases hsiga : ((s.readReg64 Reg.x8 == SYS_RT_SIGACTION) && isMtRtSigactionFlush s) = true
                      · simp only [hsiga, ↓reduceIte] at hsvc
                        rcases (Bool.and_eq_true _ _).mp hsiga with ⟨hnr_sa, hfl⟩
                        unfold MtRtSigactionFlushStep at hsvc
                        rw [hproj] at hsvc
                        rcases hsvc with ⟨s', heval, hms'⟩
                        have heq := mtRtSigactionFlushStep_eq_apply honly hsh hproj (beq_iff_eq.mp hnr_sa) hfl hsig heval
                        have hms'' : ms' = ms.applyThreadSingle mainTid ts s' none true := hms'.trans heq
                        refine ⟨s', Arm64.Step.exec_svc hsr hf hno_mp_s heval, ?_, trivial⟩
                        rw [hms'']
                        exact applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon heval).symm true hdepth
                      · have hsiga_f : ((s.readReg64 Reg.x8 == SYS_RT_SIGACTION) && isMtRtSigactionFlush s) = false :=
                          Bool.eq_false_iff.mpr hsiga
                        simp only [hsiga_f, hmono_none, Option.isSome_none, Bool.and_false, Bool.false_and,
                          Bool.false_eq_true, ↓reduceIte] at hsvc
                        by_cases htkill : s.readReg64 Reg.x8 = SYS_TKILL
                        · simp only [htkill, beq_self_eq_true, ↓reduceIte] at hsvc
                          have hnoOther : ms.noOtherLiveThreads mainTid := by
                            intro t _ ht hget; rw [honly t ht] at hget; cases hget
                          rcases hsvc with ⟨_, _, s', heval, hms'⟩ | ⟨hneg, _⟩
                          · refine ⟨s', Arm64.Step.exec_svc hsr hf hno_mp_s heval, ?_, trivial⟩
                            rw [hms']
                            exact applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon heval).symm true hdepth
                          · exact False.elim (hneg ⟨trivial, hnoOther⟩)
                        · have htkill_b : (s.readReg64 Reg.x8 == SYS_TKILL) = false := by simp [htkill]
                          rw [htkill_b] at hsvc; simp only [Bool.false_eq_true, ↓reduceIte] at hsvc
                          rcases hsvc with ⟨s', heval, hms'⟩
                          refine ⟨s', Arm64.Step.exec_svc hsr hf hno_mp_s heval, ?_, trivial⟩
                          rw [hms']
                          exact applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon heval).symm true hdepth

/-- Exact single-step backward simulation for `Program.pureMem`: when single-threaded `s` cannot
    trap with `.Exception`, every `MtStep Program.pureMem ms tid ms'` from `ms`
    steps `tid = mainTid` and matches an `Arm64.Step Program.pureMem s s'`
    preserving `IsSingleThreadOf ms' s'` (including `SYS_EXIT` and `SYS_EXIT_GROUP`). -/
theorem mtStep_backward_sim {ms ms' : MtState} {tid : Tid} {s : Arm64.State}
    (his : IsSingleThreadOf ms s)
    (_hmon : ExclMonReady ms s)
    (hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hstep : MtStep Program.pureMem ms tid ms')
    (hsig : SingleSigInv s := by exact ⟨by decide, by decide⟩) :
    tid = mainTid ∧ ∃ s', Arm64.Step Program.pureMem s s' ∧ IsSingleThreadOf ms' s' := by
  obtain ⟨htid, s', hs', his'⟩ :=
    mt_to_single_step_mon_pureMem ⟨his, trivial⟩ (arm64ExclMonReady_true Program.pureMem s) hno_trap hstep hsig
  exact ⟨htid, s', hs', his'.1⟩

/-- Unlabeled corollary of `mtStep_backward_sim`. -/
theorem mtStepU_backward_sim {ms ms' : MtState} {s : Arm64.State}
    (his : IsSingleThreadOf ms s)
    (hmon : ExclMonReady ms s)
    (hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hstep : MtStepU Program.pureMem ms ms')
    (hsig : SingleSigInv s := by exact ⟨by decide, by decide⟩) :
    ∃ s', Arm64.Step Program.pureMem s s' ∧ IsSingleThreadOf ms' s' := by
  rcases hstep with ⟨_, hmt⟩
  exact (mtStep_backward_sim his hmon hno_trap hmt hsig).2

/-- Exact single-step monitored forward simulation for any `prog : Program` with
    `prog.threading = .singleThread`. -/
theorem single_to_mt_step_mon_prog {prog : Program} (hallow : prog.threading = .singleThread)
    {ms : MtState} {s s' : Arm64.State} {mon : Bool}
    (his : IsSingleThreadMonOf ms s mon)
    (_hready : arm64ExclMonReady prog s mon)
    (hstep : Arm64.Step prog s s') :
    ∃ ms', MtStep prog ms mainTid ms' ∧
      IsSingleThreadMonOf ms' s' (arm64ExclMonNext prog s s' mon) := by
  rcases his with ⟨⟨ts, hmain, honly, hsh, hproj, hawake, hdepth⟩, _⟩
  have hrun : s.status = .Running := by cases hstep <;> assumption
  have hproc : ms.shared.groupExit = none := by rw [hsh]; unfold SharedState.ofSingle; rw [hrun]
  have hts_run : ts.status = .Running := by rw [← hproj] at hrun; exact hrun
  cases hstep with
  | exec _ hfetch hnot_svc hexec =>
    refine ⟨applyThreadExec ms mainTid ts _ s',
      MtStep.exec hproc hmain hts_run hawake (by rw [hproj]; exact hfetch) hnot_svc
        (by rw [hproj]; exact hexec),
      applyThreadExec_isSingle honly hsh hproc hdepth, trivial⟩
  | halt_unmapped _ hfetch =>
    refine ⟨_, MtStep.halt_unmapped hproc hmain hts_run hawake (fun h _ => by rw [hallow] at h; cases h)
      (by rw [hproj]; exact hfetch), ?_, trivial⟩
    rw [hproj]
    exact applyThreadSingle_isSingle honly hsh hproc ts.exclMon (by rw [← hproj]; rfl) false hdepth
  | exec_svc_movprfx _ hfetch hmp =>
    refine ⟨_, MtStep.exec_svc_movprfx hproc hmain hts_run hawake
      (by rw [hproj]; exact hfetch) (by rw [← hproj] at hmp; exact hmp), ?_, trivial⟩
    rw [hproj]
    exact applyThreadSingle_isSingle honly hsh hproc ts.exclMon (by rw [← hproj]; rfl) false hdepth
  | exec_svc _ hfetch hno_mp hsvc =>
    refine ⟨ms.applyThreadSingle mainTid ts s' none true,
      MtStep.exec_svc hproc hmain hts_run hawake (by rw [hproj]; exact hfetch)
        (by rw [← hproj] at hno_mp; exact hno_mp) ?_, ?_, trivial⟩
    · unfold MtSvcStep; simp only [hallow, hproj]
      exact ⟨s', hsvc, rfl⟩
    · exact applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon hsvc).symm true hdepth

/-- Exact single-step monitored forward simulation for `Program.pureMem`: when single-threaded `s`
    cannot trap with `.Exception`, every `Arm64.Step Program.pureMem s s'` is matched by an
    `MtStep Program.pureMem ms mainTid ms'` preserving `IsSingleThreadMonOf` via `arm64ExclMonNext`. -/
theorem single_to_mt_step_mon_pureMem
    {ms : MtState} {s s' : Arm64.State} {mon : Bool}
    (his : IsSingleThreadMonOf ms s mon)
    (_hready : arm64ExclMonReady Program.pureMem s mon)
    (hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hstep : Arm64.Step Program.pureMem s s')
    (hsig : SingleSigInv s := by exact ⟨by decide, by decide⟩) :
    ∃ ms', MtStep Program.pureMem ms mainTid ms' ∧
      IsSingleThreadMonOf ms' s' (arm64ExclMonNext Program.pureMem s s' mon) := by
  rcases his with ⟨⟨ts, hmain, honly, hsh, hproj, hawake, hdepth⟩, _⟩
  have hrun : s.status = .Running := by cases hstep <;> assumption
  have hproc : ms.shared.groupExit = none := by rw [hsh]; unfold SharedState.ofSingle; rw [hrun]
  have hts_run : ts.status = .Running := by rw [← hproj] at hrun; exact hrun
  have hs_mem : ms.shared.mem = s.mem := by rw [← hproj]; rfl
  have hmono_none : ms.shared.monoNs = none := by rw [hsh]; rfl
  cases hstep with
  | exec _ hfetch hnot_svc hexec =>
    refine ⟨applyThreadExec ms mainTid ts _ s',
      MtStep.exec hproc hmain hts_run hawake (by rw [hproj]; exact hfetch) hnot_svc
        (by rw [hproj]; exact hexec),
      applyThreadExec_isSingle honly hsh hproc hdepth, trivial⟩
  | halt_unmapped _ hfetch =>
    refine ⟨_, MtStep.halt_unmapped hproc hmain hts_run hawake (fun _ hd => by omega)
      (by rw [hproj]; exact hfetch), ?_, trivial⟩
    rw [hproj]
    exact applyThreadSingle_isSingle honly hsh hproc ts.exclMon (by rw [← hproj]; rfl) false hdepth
  | exec_svc_movprfx _ hfetch hmp =>
    refine ⟨_, MtStep.exec_svc_movprfx hproc hmain hts_run hawake
      (by rw [hproj]; exact hfetch) (by rw [← hproj] at hmp; exact hmp), ?_, trivial⟩
    rw [hproj]
    exact applyThreadSingle_isSingle honly hsh hproc ts.exclMon (by rw [← hproj]; rfl) false hdepth
  | exec_svc _ hfetch hno_mp hsvc =>
    have hf : Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) := by
      rw [hproj]; exact hfetch
    have hno_mp_ts : ts.sve.pendingMovprfx = none := by rw [← hproj] at hno_mp; exact hno_mp
    suffices ∃ ms', MtSvcStep Program.pureMem ms mainTid ts ms' ∧ IsSingleThreadOf ms' s' by
      rcases this with ⟨ms', hms_svc, his'⟩
      exact ⟨ms', MtStep.exec_svc hproc hmain hts_run hawake hf hno_mp_ts hms_svc, his', trivial⟩
    have hnoOther : ms.noOtherLiveThreads mainTid := fun t _ ht hget => by rw [honly t ht] at hget; cases hget
    unfold MtSvcStep; rw [hproj]; dsimp only [Program.pureMem, Program.pureWithSvc]
    by_cases hclone : s.readReg64 Reg.x8 = SYS_CLONE
    · exact False.elim (hno_trap _ _ rfl (single_step_clone_traps hrun hfetch hno_mp hclone))
    · simp only [show (s.readReg64 Reg.x8 == SYS_CLONE) = false by simp [hclone], Bool.false_eq_true, ↓reduceIte]
      by_cases hexit : s.readReg64 Reg.x8 = SYS_EXIT
      · simp only [hexit, beq_self_eq_true, ↓reduceIte]
        obtain ⟨sve', hsve_vl, hsve_mp, hs'⟩ := pureMem_svc_eq hsvc hexit standardTable_find_exit rfl rfl
        subst hs'
        refine ⟨_, ?_, exit_isSingle hmain honly hsh hproj hawake hdepth sve'⟩
        unfold MtExitThreadStep; rw [hproj]
        exact ⟨true, sve', by rw [← hproj] at hsve_vl; exact hsve_vl, hsve_mp, by simp [hnoOther], by simp⟩
      · simp only [show (s.readReg64 Reg.x8 == SYS_EXIT) = false by simp [hexit], Bool.false_eq_true, ↓reduceIte]
        by_cases hexitg : s.readReg64 Reg.x8 = SYS_EXIT_GROUP
        · simp only [hexitg, beq_self_eq_true, ↓reduceIte]
          obtain ⟨sve', hsve_vl, hsve_mp, hs'⟩ := pureMem_svc_eq hsvc hexitg standardTable_find_exit_group rfl rfl
          subst hs'
          unfold MtExitGroupStep; rw [hproj]
          exact ⟨_, ⟨sve', by rw [← hproj] at hsve_vl; exact hsve_vl, hsve_mp, rfl⟩,
            exit_isSingle hmain honly hsh hproj hawake hdepth sve'⟩
        · simp only [show (s.readReg64 Reg.x8 == SYS_EXIT_GROUP) = false by simp [hexitg], Bool.false_eq_true, ↓reduceIte]
          by_cases hgtid : s.readReg64 Reg.x8 = SYS_GETTID
          · simp only [hgtid, beq_self_eq_true, ↓reduceIte]
            obtain ⟨sve', hsve_vl, hsve_mp, hs'⟩ := pureMem_svc_eq hsvc hgtid standardTable_find_gettid rfl rfl
            subst hs'
            exact ⟨_, ⟨sve', by rw [← hproj] at hsve_vl; exact hsve_vl, hsve_mp, rfl⟩,
              setThread_isSingle honly hsh rfl rfl rfl (by rw [← hproj]; rfl) hawake hdepth⟩
          · simp only [show (s.readReg64 Reg.x8 == SYS_GETTID) = false by simp [hgtid], Bool.false_eq_true, ↓reduceIte]
            by_cases hstid : s.readReg64 Reg.x8 = SYS_SET_TID_ADDRESS
            · simp only [hstid, beq_self_eq_true, ↓reduceIte]
              obtain ⟨sve', hsve_vl, hsve_mp, hs'⟩ := pureMem_svc_eq hsvc hstid standardTable_find_set_tid_address rfl rfl
              subst hs'
              exact ⟨_, ⟨sve', by rw [← hproj] at hsve_vl; exact hsve_vl, hsve_mp, rfl⟩,
                setThread_isSingle honly hsh rfl rfl rfl (by rw [← hproj]; rfl) hawake hdepth⟩
            · simp only [show (s.readReg64 Reg.x8 == SYS_SET_TID_ADDRESS) = false by simp [hstid], Bool.false_eq_true, ↓reduceIte]
              by_cases hfutex : s.readReg64 Reg.x8 = SYS_FUTEX
              · simp only [hfutex, beq_self_eq_true, ↓reduceIte]
                unfold MtFutexStep; rw [hproj]
                by_cases hwk : ((s.readReg64 Reg.x1).truncate 32 &&& 0xffffff7f#32) = FUTEX_WAKE
                · have hs'_mem : (execFutex s).mem = s.mem := by
                    unfold execFutex AsmCore.execFutex; dsimp only; repeat (first | rfl | split)
                  obtain ⟨sve', hsve_vl, hsve_mp, hs'⟩ := pureMem_svc_eq hsvc hfutex standardTable_find_futex hs'_mem rfl
                  subst hs'
                  have hsve_ts : sve'.vlLen = ts.sve.vlLen := by rw [← hproj] at hsve_vl; exact hsve_vl
                  have htrap_futex : ∀ msg, execFutex s = s.setStatus (.Exception msg) → False := by
                    intro msg htr
                    refine hno_trap { execFutex s with exclMon := none, sve := s.sve } msg
                      (by dsimp only; rw [htr]; rfl)
                      (Arm64.Step.exec_svc hrun hfetch hno_mp ⟨execFutex s, s.sve, ?_, rfl, hno_mp, ?_⟩)
                    · show Syscall.dispatch Syscall.standardTable s (execFutex s)
                      unfold Syscall.dispatch; rw [hfutex, standardTable_find_futex]; rfl
                    · rw [wrapSvcState_same_mem_tpidr s (execFutex s) s.sve hs'_mem rfl]
                  have hnw : (FUTEX_WAKE == FUTEX_WAIT) = false := by decide
                  have hnwb : ((FUTEX_WAKE &&& 0xfffffeff#32) == FUTEX_WAIT_BITSET) = false := by decide
                  have hnwkB : (FUTEX_WAKE == FUTEX_WAKE_BITSET) = false := by decide
                  simp only [hwk, hnw, hnwb, hnwkB, beq_self_eq_true, Bool.false_or, Bool.true_or,
                    Bool.false_and, Bool.false_eq_true, ↓reduceIte, futexKeyCheck]
                  let sRaw := execFutex s
                  have hs'_eq : sRaw = execFutex s := rfl
                  unfold execFutex liftHandler AsmCore.execFutex at hs'_eq
                  simp only [show (((s.readReg64 Reg.x1).truncate 32 &&& 0xffffff7f#32) != FUTEX_WAKE) = false by simp [hwk],
                    Bool.false_eq_true, ↓reduceIte] at hs'_eq
                  have hret : ∀ (v : BitVec 64), sRaw = applySyscallResult s (.retVal s.mem s.os v) →
                      IsSingleThreadOf (ms.setThread mainTid
                        { ts with regs := ts.regs.write 0#5 v, pc := ts.pc + 4#64, exclMon := none, sve := sve' })
                        { sRaw with exclMon := none, sve := sve' } := by
                    intro v hv
                    refine setThread_isSingle honly hsh (by rw [hv]; rfl) (by rw [hv]; rfl)
                      (by rw [hv]; rfl) (by rw [hv, ← hproj]; rfl) hawake hdepth
                  by_cases halign : (s.readReg64 Reg.x0).toNat % 4 != 0
                  · simp only [halign, ↓reduceIte] at hs'_eq ⊢
                    exact ⟨_, ⟨sve', hsve_ts, hsve_mp, rfl⟩, hret (-EINVAL) hs'_eq⟩
                  · simp only [halign, Bool.false_eq_true, ↓reduceIte] at hs'_eq ⊢
                    have hva_eq : (arm64Abi.userVaLimit).toNat = USER_VA_LIMIT := by decide
                    rw [hva_eq] at hs'_eq
                    by_cases hva : !decide ((s.readReg64 Reg.x0).toNat + 4 ≤ USER_VA_LIMIT)
                    · simp only [hva, ↓reduceIte] at hs'_eq ⊢
                      exact ⟨_, ⟨sve', hsve_ts, hsve_mp, rfl⟩, hret EFAULT_RET hs'_eq⟩
                    · simp only [hva, Bool.false_eq_true, ↓reduceIte] at hs'_eq ⊢
                      rw [hs_mem]
                      by_cases hpriv : ((s.readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG) != 0#32 ||
                          s.mem.canWrite (s.readReg64 Reg.x0) 4
                      · simp only [hpriv, ↓reduceIte] at hs'_eq ⊢
                        let ts' : ThreadState := { ts with regs := ts.regs.write 0#5 0#64, pc := ts.pc + 4#64, exclMon := none, sve := sve' }
                        exact ⟨ms.setThread mainTid ts',
                          ⟨sve', hsve_ts, hsve_mp, [], fun _ => ts.sve, List.nodup_nil, Nat.zero_le _,
                            fun _ h => False.elim (List.not_mem_nil h), by ext <;> simp [MtState.setThread, ts']⟩,
                          hret 0#64 hs'_eq⟩
                      · simp only [hpriv, Bool.false_eq_true, ↓reduceIte] at hs'_eq ⊢
                        by_cases hread : !s.mem.allPerm (·.r) (s.readReg64 Reg.x0) 4
                        · simp only [hread, ↓reduceIte] at hs'_eq ⊢
                          exact ⟨_, ⟨sve', hsve_ts, hsve_mp, rfl⟩, hret EFAULT_RET hs'_eq⟩
                        · simp only [hread, Bool.false_eq_true, ↓reduceIte] at hs'_eq
                          exact False.elim (htrap_futex _ hs'_eq)
                · exact False.elim (hno_trap _ _ rfl (single_step_futex_wait_traps hrun hfetch hno_mp hfutex hwk))
              · simp only [show (s.readReg64 Reg.x8 == SYS_FUTEX) = false by simp [hfutex], Bool.false_eq_true, ↓reduceIte]
                by_cases htgkill : s.readReg64 Reg.x8 = SYS_TGKILL
                · simp only [htgkill, beq_self_eq_true, ↓reduceIte]
                  exact single_to_mtTgkillStep hmain honly hsh hproj hawake hdepth hproc hts_run hrun hfetch hno_mp htgkill hno_trap hsvc
                · simp only [show (s.readReg64 Reg.x8 == SYS_TGKILL) = false by simp [htgkill], Bool.false_eq_true, ↓reduceIte]
                  by_cases hspm : s.readReg64 Reg.x8 = SYS_RT_SIGPROCMASK
                  · simp only [hspm, beq_self_eq_true, ↓reduceIte]
                    exact single_to_mtRtSigprocmaskStep honly hsh hproj hawake hdepth hproc hrun hfetch hno_mp hspm hsig hno_trap hsvc
                  · simp only [show (s.readReg64 Reg.x8 == SYS_RT_SIGPROCMASK) = false by simp [hspm], Bool.false_eq_true, ↓reduceIte]
                    by_cases hsrnr : s.readReg64 Reg.x8 = SYS_RT_SIGRETURN
                    · exact False.elim (hno_trap _ _ rfl (single_step_rt_sigreturn_traps hrun hfetch hno_mp hsrnr))
                    · simp only [show (s.readReg64 Reg.x8 == SYS_RT_SIGRETURN) = false by simp [hsrnr], Bool.false_eq_true, ↓reduceIte]
                      by_cases hsiga : ((s.readReg64 Reg.x8 == SYS_RT_SIGACTION) && isMtRtSigactionFlush s) = true
                      · simp only [hsiga, ↓reduceIte]
                        rcases (Bool.and_eq_true _ _).mp hsiga with ⟨hnr_sa, hfl⟩
                        have heq := mtRtSigactionFlushStep_eq_apply honly hsh hproj (beq_iff_eq.mp hnr_sa) hfl hsig hsvc
                        refine ⟨ms.applyThreadSingle mainTid ts s' none true, ?_,
                          applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon hsvc).symm true hdepth⟩
                        unfold MtRtSigactionFlushStep; rw [hproj]
                        exact ⟨s', hsvc, heq.symm⟩
                      · simp only [Bool.eq_false_iff.mpr hsiga, hmono_none, Option.isSome_none,
                          Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        by_cases htkill : s.readReg64 Reg.x8 = SYS_TKILL
                        · simp only [htkill, beq_self_eq_true, ↓reduceIte]
                          exact ⟨_, Or.inl ⟨trivial, hnoOther, s', hsvc, rfl⟩,
                            applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon hsvc).symm true hdepth⟩
                        · simp only [show (s.readReg64 Reg.x8 == SYS_TKILL) = false by simp [htkill], Bool.false_eq_true, ↓reduceIte]
                          exact ⟨_, ⟨s', hsvc, rfl⟩,
                            applyThreadSingle_isSingle honly hsh hproc none (evalSvcRel_exclMon hsvc).symm true hdepth⟩

/-- Forward progress for any `prog : Program` with `prog.threading = .singleThread`. -/
theorem mtStep_progress_of_single_prog {prog : Program} (hallow : prog.threading = .singleThread)
    {ms : MtState} {s : Arm64.State}
    (his : IsSingleThreadOf ms s)
    (hprog : ∃ s', Arm64.Step prog s s') :
    ∃ tid ms', MtStep prog ms tid ms' := by
  rcases his with ⟨ts, hmain, _, hsh, hproj, hawake, _⟩
  rcases hprog with ⟨s', hstep⟩
  have hrun : s.status = .Running := by cases hstep <;> assumption
  have hproc : ms.shared.groupExit = none := by rw [hsh]; unfold SharedState.ofSingle; rw [hrun]
  have hts_run : ts.status = .Running := by rw [← hproj] at hrun; exact hrun
  cases hstep with
  | exec _ hfetch hnot_svc hexec =>
    refine ⟨mainTid, applyThreadExec ms mainTid ts _ s',
      MtStep.exec hproc hmain hts_run hawake (by rw [hproj]; exact hfetch) hnot_svc
        (by rw [hproj]; exact hexec)⟩
  | halt_unmapped _ hfetch =>
    refine ⟨mainTid, _, MtStep.halt_unmapped hproc hmain hts_run hawake
      (fun h _ => by rw [hallow] at h; cases h) (by rw [hproj]; exact hfetch)⟩
  | exec_svc_movprfx _ hfetch hmp =>
    refine ⟨mainTid, _, MtStep.exec_svc_movprfx hproc hmain hts_run hawake
      (by rw [hproj]; exact hfetch) (by rw [← hproj] at hmp; exact hmp)⟩
  | exec_svc _ hfetch hno_mp hsvc =>
    have hf : prog.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) := by
      rw [hproj]; exact hfetch
    refine ⟨mainTid, ms.applyThreadSingle mainTid ts s' none true,
      MtStep.exec_svc hproc hmain hts_run hawake hf (by rw [← hproj] at hno_mp; exact hno_mp) ?_⟩
    unfold MtSvcStep
    simp only [hallow, hproj]
    exact ⟨s', hsvc, rfl⟩

/-- Forward progress for `Program.pureMem`: whenever a running single-threaded state `s` can take
    an `Arm64.Step`, its corresponding `ms` (`IsSingleThreadOf ms s`) can take at least one
    `MtStep` transition. -/
theorem mtStep_progress_of_single {ms : MtState} {s : Arm64.State}
    (his : IsSingleThreadOf ms s)
    (hprog : ∃ s', Arm64.Step Program.pureMem s s') :
    ∃ tid ms', MtStep Program.pureMem ms tid ms' := by
  rcases his with ⟨ts, hmain, honly, hsh, hproj, hawake, hdepth⟩
  rcases hprog with ⟨s', hstep⟩
  have hrun : s.status = .Running := by cases hstep <;> assumption
  have hproc : ms.shared.groupExit = none := by rw [hsh]; unfold SharedState.ofSingle; rw [hrun]
  have hts_run : ts.status = .Running := by rw [← hproj] at hrun; exact hrun
  have hmono_none : ms.shared.monoNs = none := by rw [hsh]; rfl
  cases hstep with
  | exec _ hfetch hnot_svc hexec =>
    refine ⟨mainTid, applyThreadExec ms mainTid ts _ s',
      MtStep.exec hproc hmain hts_run hawake (by rw [hproj]; exact hfetch) hnot_svc
        (by rw [hproj]; exact hexec)⟩
  | halt_unmapped _ hfetch =>
    refine ⟨mainTid, _, MtStep.halt_unmapped hproc hmain hts_run hawake
      (fun _ hd => by omega) (by rw [hproj]; exact hfetch)⟩
  | exec_svc_movprfx _ hfetch hmp =>
    refine ⟨mainTid, _, MtStep.exec_svc_movprfx hproc hmain hts_run hawake
      (by rw [hproj]; exact hfetch) (by rw [← hproj] at hmp; exact hmp)⟩
  | exec_svc _ hfetch hno_mp hsvc =>
    have hf : Program.pureMem.fetchState (ms.toThreadSingle ts) = some (.system false 0#16) := by
      rw [hproj]; exact hfetch
    have hno_mp_ts : ts.sve.pendingMovprfx = none := by rw [← hproj] at hno_mp; exact hno_mp
    suffices ∃ ms', MtSvcStep Program.pureMem ms mainTid ts ms' by
      rcases this with ⟨ms', hms'⟩
      exact ⟨mainTid, ms', MtStep.exec_svc hproc hmain hts_run hawake hf hno_mp_ts hms'⟩
    unfold MtSvcStep
    rw [hproj]
    dsimp only [Program.pureMem, Program.pureWithSvc]
    by_cases hclone : s.readReg64 Reg.x8 = SYS_CLONE
    · simp only [hclone, beq_self_eq_true, ↓reduceIte]
      unfold MtCloneStep; rw [hproj]
      by_cases hf1 : (((s.readReg64 Reg.x0 &&& CLONE_THREAD_REQUIRED) != CLONE_THREAD_REQUIRED) ||
          ((s.readReg64 Reg.x0 &&& ~~~CLONE_SUPPORTED_MASK) != 0#64)) = true
      · simp only [hf1, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [hf1, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, ts.sve, rfl, hno_mp_ts, Or.inl ⟨-EAGAIN, Or.inl rfl, rfl⟩⟩
    · have hc : (s.readReg64 Reg.x8 == SYS_CLONE) = false := by simp [hclone]
      rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hexit : s.readReg64 Reg.x8 = SYS_EXIT
      · simp only [hexit, beq_self_eq_true, ↓reduceIte]
        unfold MtExitThreadStep; rw [hproj]
        have hno : ms.noOtherLiveThreads mainTid := by
          intro t _ ht hget; rw [honly t ht] at hget; cases hget
        apply Exists.intro
        refine ⟨true, ts.sve, rfl, hno_mp_ts, by simp [hno], ?_⟩
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rfl
      · have he : (s.readReg64 Reg.x8 == SYS_EXIT) = false := by simp [hexit]
        rw [he]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hexitg : s.readReg64 Reg.x8 = SYS_EXIT_GROUP
        · simp only [hexitg, beq_self_eq_true, ↓reduceIte]; exact ⟨_, ts.sve, rfl, hno_mp_ts, rfl⟩
        · have heg : (s.readReg64 Reg.x8 == SYS_EXIT_GROUP) = false := by simp [hexitg]
          rw [heg]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hgtid : s.readReg64 Reg.x8 = SYS_GETTID
          · simp only [hgtid, beq_self_eq_true, ↓reduceIte]; exact ⟨_, ts.sve, rfl, hno_mp_ts, rfl⟩
          · have hg : (s.readReg64 Reg.x8 == SYS_GETTID) = false := by simp [hgtid]
            rw [hg]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hstid : s.readReg64 Reg.x8 = SYS_SET_TID_ADDRESS
            · simp only [hstid, beq_self_eq_true, ↓reduceIte]; exact ⟨_, ts.sve, rfl, hno_mp_ts, rfl⟩
            · have hs : (s.readReg64 Reg.x8 == SYS_SET_TID_ADDRESS) = false := by simp [hstid]
              rw [hs]; simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hfutex : s.readReg64 Reg.x8 = SYS_FUTEX
              · simp only [hfutex, beq_self_eq_true, ↓reduceIte]
                unfold MtFutexStep; rw [hproj]
                have ite_ex {c : Prop} [Decidable c] {P1 P2 : MtState → Prop}
                    (h1 : ∃ x, P1 x) (h2 : ∃ x, P2 x) : ∃ x, if c then P1 x else P2 x := by
                  by_cases hc : c
                  · obtain ⟨x, hx⟩ := h1; exact ⟨x, by simp [hc, hx]⟩
                  · obtain ⟨x, hx⟩ := h2; exact ⟨x, by simp [hc, hx]⟩
                have sve_ex {P : MtState → SveState → Prop} (h : ∃ x, P x ts.sve) :
                    ∃ x sve', sve'.vlLen = ts.sve.vlLen ∧ sve'.pendingMovprfx = none ∧ P x sve' :=
                  let ⟨x, hx⟩ := h; ⟨x, ts.sve, rfl, hno_mp_ts, hx⟩
                refine ite_ex ?_ (ite_ex ?_ (ite_ex ?_ (ite_ex ?_ ⟨_, rfl⟩)))
                · refine ite_ex ⟨_, rfl⟩ (sve_ex (ite_ex ⟨_, rfl⟩ ?_))
                  cases futexKeyCheck USER_VA_LIMIT ms.shared.mem (s.readReg64 Reg.x0)
                      ((s.readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
                  | errno _ => exact ⟨_, rfl⟩
                  | trap _ => exact ⟨_, rfl⟩
                  | ok u =>
                    cases u
                    exact ite_ex ⟨_, rfl⟩ (ite_ex ⟨_, rfl⟩ (ite_ex ⟨_, rfl⟩ ⟨_, rfl⟩))
                · refine sve_ex (ite_ex ⟨_, rfl⟩ ?_)
                  cases futexKeyCheck USER_VA_LIMIT ms.shared.mem (s.readReg64 Reg.x0)
                      ((s.readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
                  | errno _ => exact ⟨_, rfl⟩
                  | trap _ => exact ⟨_, rfl⟩
                  | ok u =>
                    cases u
                    exact ⟨_, [], fun _ => ts.sve, List.nodup_nil, Nat.zero_le _,
                      fun _ h => False.elim (List.not_mem_nil h), rfl⟩
                · refine sve_ex (ite_ex ⟨_, rfl⟩ ?_)
                  cases futexKeyCheck USER_VA_LIMIT ms.shared.mem (s.readReg64 Reg.x0)
                      ((s.readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
                  | errno _ => exact ⟨_, rfl⟩
                  | trap _ => exact ⟨_, rfl⟩
                  | ok u1 =>
                    cases u1
                    cases futexKeyCheck USER_VA_LIMIT ms.shared.mem (s.readReg64 Reg.x4)
                        ((s.readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
                    | errno _ => exact ⟨_, rfl⟩
                    | trap _ => exact ⟨_, rfl⟩
                    | ok u2 =>
                      cases u2
                      exact ite_ex ⟨_, rfl⟩ (ite_ex ⟨_, rfl⟩ (ite_ex ⟨_, rfl⟩
                        ⟨_, [], [], fun _ => ts.sve, List.nodup_nil, List.nodup_nil,
                          fun _ h => False.elim (List.not_mem_nil h), Nat.zero_le _, Nat.zero_le _,
                          Or.inl rfl, fun _ h => False.elim (List.not_mem_nil h),
                          fun _ h => False.elim (List.not_mem_nil h), rfl⟩))
                · refine sve_ex ?_
                  cases futexKeyCheck USER_VA_LIMIT ms.shared.mem (s.readReg64 Reg.x0)
                      ((s.readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) false with
                  | errno _ => exact ⟨_, rfl⟩
                  | trap _ => exact ⟨_, rfl⟩
                  | ok u1 =>
                    cases u1
                    cases futexKeyCheck USER_VA_LIMIT ms.shared.mem (s.readReg64 Reg.x4)
                        ((s.readReg64 Reg.x1).truncate 32 &&& FUTEX_PRIVATE_FLAG != 0#32) true with
                    | errno _ => exact ⟨_, rfl⟩
                    | trap _ => exact ⟨_, rfl⟩
                    | ok u2 =>
                      cases u2
                      rcases futexWakeOpDecode ((s.readReg64 Reg.x5).truncate 32) with ⟨opCode, cmpCode, oparg, cmparg⟩
                      dsimp only
                      cases futexWakeOpCompute opCode 0#32 oparg with
                      | none => exact ⟨_, rfl⟩
                      | some _ =>
                        dsimp only
                        refine ite_ex ⟨_, rfl⟩ (ite_ex ⟨_, rfl⟩ ?_)
                        cases futexWakeOpCmp cmpCode (ms.shared.mem.read32 (s.readReg64 Reg.x4)) cmparg with
                        | none => exact ⟨_, rfl⟩
                        | some _ =>
                          exact ⟨_, [], [], fun _ => ts.sve, List.nodup_nil, List.nodup_nil,
                            fun _ h => False.elim (List.not_mem_nil h), Nat.zero_le _, Nat.zero_le _,
                            fun _ h => False.elim (List.not_mem_nil h),
                            fun _ h => False.elim (List.not_mem_nil h), rfl⟩
              · have hf' : (s.readReg64 Reg.x8 == SYS_FUTEX) = false := by simp [hfutex]
                rw [hf']; simp only [Bool.false_eq_true, ↓reduceIte]
                have hnoOther : ms.noOtherLiveThreads mainTid := by
                  intro t _ ht hget; rw [honly t ht] at hget; cases hget
                have hexIte : ∀ {p : Prop} [Decidable p] {P Q : MtState → Prop},
                    (∃ m, P m) → (∃ m, Q m) → ∃ m, if p then P m else Q m := by
                  intro p _ P Q hP hQ; split <;> assumption
                have hretEx : ∀ (v : BitVec 64), ∃ m, mtRetVal ms mainTid ts v m :=
                  fun _ => ⟨_, ts.sve, rfl, hno_mp_ts, rfl⟩
                by_cases htgkill : s.readReg64 Reg.x8 = SYS_TGKILL
                · simp only [htgkill, beq_self_eq_true, ↓reduceIte]
                  unfold MtTgkillStep; dsimp only
                  refine hexIte (hretEx _) (hexIte ?_ ?_)
                  · cases ms.threads ((ts.regs.read 1#5).truncate 32).toNat with
                    | none => exact hexIte (hretEx _) ⟨_, rfl⟩
                    | some tts => exact hexIte (hretEx _) (hexIte (hretEx _) ⟨_, rfl⟩)
                  · cases ms.threads ((ts.regs.read 1#5).truncate 32).toNat with
                    | none => exact hretEx _
                    | some tts =>
                      refine hexIte (hretEx _) (hexIte (hretEx _) (hexIte (hretEx _)
                        (hexIte ?_ (hexIte ?_ ⟨_, rfl⟩))))
                      · rw [hproj]; exact ⟨_, Or.inl ⟨hnoOther, s', hsvc, rfl⟩⟩
                      · exact hexIte (hretEx _) ⟨_, ts.sve, rfl, hno_mp_ts, rfl⟩
                · simp only [show (s.readReg64 Reg.x8 == SYS_TGKILL) = false by simp [htgkill], Bool.false_eq_true, ↓reduceIte]
                  by_cases hspm : s.readReg64 Reg.x8 = SYS_RT_SIGPROCMASK
                  · simp only [hspm, beq_self_eq_true, ↓reduceIte]
                    unfold MtRtSigprocmaskStep; dsimp only
                    refine hexIte ?_ ?_
                    · rw [hproj]; exact ⟨_, s', hsvc, rfl⟩
                    · exact hexIte (hretEx _) (hexIte (hretEx _) (hexIte (hretEx _)
                        (hexIte ⟨_, rfl⟩ (hexIte (hretEx _) (hexIte ⟨_, rfl⟩ (hexIte ⟨_, rfl⟩ ⟨_, ts.sve, rfl, hno_mp_ts, rfl⟩))))))
                  · simp only [show (s.readReg64 Reg.x8 == SYS_RT_SIGPROCMASK) = false by simp [hspm], Bool.false_eq_true, ↓reduceIte]
                    by_cases hsrnr : s.readReg64 Reg.x8 = SYS_RT_SIGRETURN
                    · have hsrnr_b : (s.readReg64 Reg.x8 == SYS_RT_SIGRETURN) = true := by simp [hsrnr]
                      simp only [hsrnr_b, ↓reduceIte]
                      unfold MtSigReturnStep; dsimp only
                      split
                      · exact ⟨_, rfl⟩
                      · split
                        · exact ⟨_, rfl⟩
                        · cases decodePstate? (ms.shared.mem.read64 (ts.sp + OFF_SF_MC_PSTATE)) with
                          | none => exact ⟨_, rfl⟩
                          | some _ =>
                            cases parseReservedRecs ms.shared.mem ms.shared.cpu (ts.sp + OFF_SF_MC_RESERVED) 256 0 none with
                            | badFrame => exact ⟨_, rfl⟩
                            | unmodeled _ => exact ⟨_, rfl⟩
                            | ok _ _ _ => exact ⟨_, ts.sve, rfl, hno_mp_ts, rfl⟩
                    · simp only [show (s.readReg64 Reg.x8 == SYS_RT_SIGRETURN) = false by simp [hsrnr], Bool.false_eq_true, ↓reduceIte]
                      by_cases hsiga : ((s.readReg64 Reg.x8 == SYS_RT_SIGACTION) && isMtRtSigactionFlush s) = true
                      · simp only [hsiga, ↓reduceIte]
                        unfold MtRtSigactionFlushStep; rw [hproj]
                        exact ⟨_, s', hsvc, rfl⟩
                      · simp only [Bool.eq_false_iff.mpr hsiga, hmono_none, Option.isSome_none,
                          Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                        by_cases htkill : s.readReg64 Reg.x8 = SYS_TKILL
                        · simp only [htkill, beq_self_eq_true, ↓reduceIte]
                          exact ⟨_, Or.inl ⟨trivial, hnoOther, s', hsvc, rfl⟩⟩
                        · simp only [show (s.readReg64 Reg.x8 == SYS_TKILL) = false by simp [htkill], Bool.false_eq_true, ↓reduceIte]
                          exact ⟨_, s', hsvc, rfl⟩

/-- Unlabeled corollary of `mtStep_progress_of_single`. -/
theorem mtStepU_progress_of_single {ms : MtState} {s : Arm64.State}
    (his : IsSingleThreadOf ms s)
    (hprog : ∃ s', Arm64.Step Program.pureMem s s') :
    ∃ ms', MtStepU Program.pureMem ms ms' := by
  rcases mtStep_progress_of_single his hprog with ⟨tid, ms', hmt⟩
  exact ⟨ms', tid, hmt⟩

/-- Unlabeled corollary of `mtStep_progress_of_single_prog`. -/
theorem mtStepU_progress_of_single_prog {prog : Program} (hallow : prog.threading = .singleThread)
    {ms : MtState} {s : Arm64.State}
    (his : IsSingleThreadOf ms s)
    (hprog : ∃ s', Arm64.Step prog s s') :
    ∃ ms', MtStepU prog ms ms' := by
  rcases mtStep_progress_of_single_prog hallow his hprog with ⟨tid, ms', hmt⟩
  exact ⟨ms', tid, hmt⟩

/-! ## 2b. Preservation of `SingleSigInv` on `Program.pureMem` -/

/-- `ElfImage.loadState` always initializes `s0.os.sigPending = 0#64`, hence `SingleSigInv s0`. -/
theorem loadState_singleSigInv {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile}
    {s0 : Arm64.State}
    (hload : img.loadState inputs cpu = .ok s0) :
    SingleSigInv s0 := by
  unfold ElfImage.loadState at hload
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload
  · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload
    by_cases hdirs : (inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)) = true
    · simp [hdirs] at hload
    · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      by_cases hfiles : (inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))) = true
      · simp [hfiles] at hload
      · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload
        cases hb : buildInitialStack img inputs with
        | error _ => rw [hb] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp, stackReg⟩
          rw [hb] at hload
          have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
              (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
            intro _ c _ _ _ h; cases c <;> simp_all
          replace hload := hite (hite hload)
          injection hload with hs0
          subst hs0
          exact singleSigInv_of_sigPending_zero rfl

private def OptOsEq {OsExt VmExt : Type} (o : Option (CpuState OsExt VmExt)) (os : OsExt) : Prop :=
  ∀ s', o = some s' → s'.os = os

private theorem optOsEq_none {OsExt VmExt : Type} {os : OsExt} :
    OptOsEq (none : Option (CpuState OsExt VmExt)) os := fun _ h => by cases h

private theorem optOsEq_some {OsExt VmExt : Type} {s' : CpuState OsExt VmExt} {os : OsExt}
    (h : s'.os = os) : OptOsEq (some s') os := fun _ heq => by cases heq; exact h

private theorem optOsEq_ite {OsExt VmExt : Type} {c : Prop} [Decidable c]
    {a b : Option (CpuState OsExt VmExt)} {os : OsExt}
    (ha : OptOsEq a os) (hb : OptOsEq b os) :
    OptOsEq (if c then a else b) os := by split <;> assumption

private theorem sve_execLd1_os {OsExt VmExt : Type} [VmMeta VmExt]
    (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLd1 kind es msz signed pg zt addr s).os = s.os := by
  unfold Sve.execLd1
  cases kind with
  | normal | nonTemporal =>
    unfold Sve.execLd1Normal; dsimp only; split <;> rfl
  | firstFault | nonFault => rfl

private theorem sve_execSt1_os {OsExt VmExt : Type} [VmMeta VmExt]
    (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execSt1 es msz pg zt addr s).os = s.os := by
  unfold Sve.execSt1; dsimp only; split <;> rfl

private theorem sve_execLd1rq_os {OsExt VmExt : Type} [VmMeta VmExt]
    (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLd1rq es pg zt addr s).os = s.os := by
  unfold Sve.execLd1rq; dsimp only; split <;> rfl

private theorem sve_execLdN_os {OsExt VmExt : Type} [VmMeta VmExt]
    (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execLdN nreg es pg zt addr s).os = s.os := by
  unfold Sve.execLdN
  have hgo : ∀ (loadOne : Nat → Option (BitVec 2048)) (rem r : Nat) (cur s' : CpuState OsExt VmExt),
      Sve.execLdN.goRegs zt loadOne rem r cur = some s' → s'.os = cur.os := by
    intro loadOne rem; induction rem with
    | zero => intro _ _ _ h; cases h; rfl
    | succ k ih =>
      intro r cur s' h
      dsimp only [Sve.execLdN.goRegs] at h
      cases hl : loadOne r with
      | none => simp only [hl] at h; cases h
      | some z =>
        simp only [hl] at h
        exact ih (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) z) s' h
  dsimp only
  cases hg : Sve.execLdN.goRegs zt (fun r => Sve.execLdN.goLane nreg es addr s (s.readPReg (pg.zeroExtend 4)) r (es.lanes s.sve.vlBytes) 0 0#2048) nreg 0 s with
  | none => rfl
  | some s' => exact hgo _ nreg 0 s s' hg

private theorem sve_execStN_os {OsExt VmExt : Type} [VmMeta VmExt]
    (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : CpuState OsExt VmExt) :
    (Sve.execStN nreg es pg zt addr s).os = s.os := by
  unfold Sve.execStN; dsimp only; split <;> rfl

private theorem execSveInst_os_eq {OsExt VmExt : Type} [VmMeta VmExt]
    (op : SveInstr) (s : CpuState OsExt VmExt) :
    (execSveInst op s).os = s.os := by
  unfold execSveInst
  have h1 : OptOsEq (Sve.execMemOrCtrl? op s) s.os := by
    cases op <;> (
      dsimp only [Sve.execMemOrCtrl?]
      repeat' (first
        | exact optOsEq_none
        | exact optOsEq_some rfl
        | exact optOsEq_some (sve_execLd1_os _ _ _ _ _ _ _ _)
        | exact optOsEq_some (sve_execSt1_os _ _ _ _ _ _)
        | exact optOsEq_some (sve_execLd1rq_os _ _ _ _ _)
        | exact optOsEq_some (sve_execLdN_os _ _ _ _ _ _)
        | exact optOsEq_some (sve_execStN_os _ _ _ _ _ _)
        | refine optOsEq_ite ?_ ?_
        | split))
  have h2 : OptOsEq (Sve.execArith? op s) s.os := by
    cases op <;> (
      dsimp only [Sve.execArith?]
      repeat' (first | exact optOsEq_none | exact optOsEq_some rfl | refine optOsEq_ite ?_ ?_ | split))
  have h3 : OptOsEq (Sve.execFp? op s) s.os := by
    cases op <;> (
      dsimp only [Sve.execFp?]
      repeat' (first | exact optOsEq_none | exact optOsEq_some rfl | refine optOsEq_ite ?_ ?_ | split))
  split
  · rfl
  · split
    · rfl
    · cases hm : Sve.execMemOrCtrl? op s with
      | some s' => exact h1 s' hm
      | none =>
        cases ha : Sve.execArith? op s with
        | some s' => exact h2 s' ha
        | none =>
          cases hf : Sve.execFp? op s with
          | some s' => exact h3 s' hf
          | none => rfl

private theorem execInstPure_os_eq (inst : Instr) (s : Arm64.State) :
    (execInstPure inst s).os = s.os := by
  have hite : ∀ {c : Prop} [Decidable c] {a b : Arm64.State},
      a.os = s.os → b.os = s.os → (if c then a else b).os = s.os := by
    intro c _ a b ha hb; split <;> assumption
  have hsimdr : ∀ {rd : BitVec 5} {r : Except String (BitVec 128)} {s1 : Arm64.State},
      s1.os = s.os → (applySimdResult s1 rd r).os = s.os := by
    intro rd r s1 h1; unfold applySimdResult; cases r <;> simpa [CpuState.advancePC, CpuState.writeVReg128, CpuState.setStatus]
  have hsimds : ∀ {rd : BitVec 5} {r : Except String (BitVec 128)} {sf : Option (BitVec 32)} {s1 : Arm64.State},
      s1.os = s.os → (applySimdSatResult s1 rd r sf).os = s.os := by
    intro rd r sf s1 h1; unfold applySimdSatResult; cases r <;> cases sf <;>
      simpa [CpuState.advancePC, CpuState.writeVReg128, CpuState.orFpsr, CpuState.setStatus]
  have hsimdld : ∀ (sz : SimdMemSize) (m : Memory) (n : Nat) (vt : VReg) (addr : BitVec 64) (s1 : Arm64.State),
      s1.os = s.os → (simdLoadRegs sz m n vt addr s1).os = s.os := by
    intro sz m n; induction n with
    | zero => intro _ _ _ h; exact h
    | succ k ih => intro vt addr s1 h; dsimp only [simdLoadRegs]; exact ih _ _ _ (by simpa [CpuState.writeVReg128] using h)
  have hsimdldu : ∀ (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize) (m : Memory) (n : Nat) (vt : VReg) (addr : BitVec 64) (s1 : Arm64.State),
      s1.os = s.os → (simdLoadRegsUntag untag sz m n vt addr s1).os = s.os := by
    intro untag sz m n; induction n with
    | zero => intro _ _ _ h; exact h
    | succ k ih => intro vt addr s1 h; dsimp only [simdLoadRegsUntag]; exact ih _ _ _ (by simpa [CpuState.writeVReg128] using h)
  cases inst with
  | sve op => exact execSveInst_os_eq op s
  | _ =>
    dsimp only [execInstPure, execAddSubImm, execLogicalImm, execLogicalShift, execAddSubShift,
      execAddSubExt, execAddSubCarry, execCondCompare, execMoveWide, execBitfield, execCondSelect,
      execDataProc1, execDataProc2, execDataProc3, execLdr, execLdrLit, execStr, execLdp, execStp]
    repeat' (first
      | rfl
      | exact hsimdld _ _ _ _ _ _ rfl
      | exact hsimdldu _ _ _ _ _ _ _ rfl
      | (dsimp only [CpuState.advancePC, CpuState.setPC, CpuState.setStatus, CpuState.setPState,
          CpuState.setFpsr, CpuState.orFpsr, CpuState.setFpcr, CpuState.setDit, CpuState.stepExclOracle,
          CpuState.writeReg, CpuState.writeReg64, CpuState.writeReg32,
          CpuState.writeVReg128, CpuState.writeVReg64, CpuState.writeVReg32, CpuState.setMem,
          CpuState.setExclMon, CpuState.clearExclMon];
          first | rfl | exact hsimdld _ _ _ _ _ _ rfl | exact hsimdldu _ _ _ _ _ _ _ rfl)
      | refine hite ?_ ?_
      | refine hsimdr ?_
      | refine hsimds ?_
      | split)

private theorem execInstCore_os_eq (inst : Instr) (s s' : Arm64.State)
    (h : (execInstCore inst s).Rel s') : s'.os = s.os := by
  unfold execInstCore at h
  split at h
  · rename_i pn
    dsimp only at h
    by_cases hsve : (!s.cpu.sve) = true
    · simp only [hsve, ↓reduceIte, ExecResult.Rel] at h; subst h; rfl
    · simp only [hsve, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hmono : Sve.isMonotonicPred (s.readPReg pn) = true
      · simp only [hmono, ↓reduceIte, ExecResult.Rel] at h; subst h; rfl
      · simp only [hmono, Bool.false_eq_true, ↓reduceIte, ExecResult.Rel] at h
        rcases h with ⟨_, rfl⟩; rfl
  · dsimp only [ExecResult.Rel] at h
    subst h
    exact execInstPure_os_eq inst s

private theorem execInst_os_eq (inst : Instr) (s s' : Arm64.State)
    (h : (execInst inst s).Rel s') : s'.os = s.os := by
  unfold execInst at h
  cases hm : s.sve.pendingMovprfx with
  | none =>
    simp only [hm] at h
    exact execInstCore_os_eq inst s s' h
  | some mp =>
    simp only [hm] at h
    by_cases hv : Sve.isValidMovprfxTarget mp inst = true
    · simp only [hv, ↓reduceIte] at h
      exact execInstCore_os_eq inst { s with sve := { s.sve with pendingMovprfx := none } } s' h
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ExecResult.Rel] at h
      subst h; rfl

private def OsSigEq (os1 os2 : LinuxOsState) : Prop :=
  os1.sigPending = os2.sigPending ∧ os1.sigMask = os2.sigMask

private def SvcPreservesSingleSigInv (rel : Syscall.SyscallRel) : Prop :=
  ∀ s s', rel s s' → SingleSigInv s → SingleSigInv s'

private theorem svcSingleSigInv_of_osSigEq {f : Arm64.State → Arm64.State}
    (h : ∀ s, OsSigEq (f s).os s.os) :
    SvcPreservesSingleSigInv (SvcRel.ofFn f) := by
  intro s s' hs' hsig
  cases hs'
  rcases h s with ⟨hp, hm⟩
  exact ⟨by rw [hp, hm]; exact hsig.1, by rw [hp]; exact hsig.2⟩

private theorem svcSingleSigInv_of_rel_osSigEq {rel : Syscall.SyscallRel}
    (h : ∀ s s', rel s s' → OsSigEq s'.os s.os) :
    SvcPreservesSingleSigInv rel := by
  intro s s' hr hsig
  rcases h s s' hr with ⟨hp, hm⟩
  exact ⟨by rw [hp, hm]; exact hsig.1, by rw [hp]; exact hsig.2⟩

private theorem svcSingleSigInv_dispatch (table : List (BitVec 64 × Syscall.SyscallRel))
    (h : ∀ p ∈ table, SvcPreservesSingleSigInv p.2) :
    SvcPreservesSingleSigInv (Syscall.dispatch table) := by
  intro s s' hdisp hsig
  unfold Syscall.dispatch at hdisp
  cases hf : table.find? (·.1 == s.readReg64 Reg.x8) with
  | none =>
    rw [hf] at hdisp; cases hdisp; exact hsig
  | some entry =>
    rw [hf] at hdisp
    exact h entry (List.mem_of_find?_eq_some hf) s s' hdisp hsig

private theorem sr_osSigEq_ite {c : Prop} [Decidable c] {a b : AsmCore.SyscallResult} {os : LinuxOsState}
    (ha : OsSigEq a.os os) (hb : OsSigEq b.os os) :
    OsSigEq (if c then a else b).os os := by
  split <;> assumption

private theorem osSigEq_rfl {os : LinuxOsState} : OsSigEq os os := ⟨rfl, rfl⟩

private theorem osSigEq_trans {a b c : LinuxOsState} (h1 : OsSigEq a b) (h2 : OsSigEq b c) :
    OsSigEq a c := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem sigabrt_and_not_mask_of_masked {m : BitVec 64}
    (h : ((m &&& SIGABRT_MASK) != 0#64) = true) :
    (SIGABRT_MASK &&& ~~~m) = 0#64 := by
  have hne : (m &&& SIGABRT_MASK) ≠ 0#64 := bne_iff_ne.mp h
  have hm5 : m.getLsbD 5 = true :=
    Classical.byContradiction fun hm5f => by
      have hmf : m.getLsbD 5 = false := Bool.eq_false_iff.mpr hm5f
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hi5 : i = 5
      · subst hi5; rw [hmf]; rfl
      · simp [sigabrt_getLsbD_false_of_ne5 hi hi5]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases hi5 : i = 5
  · subst hi5; rw [hm5]; rfl
  · simp [sigabrt_getLsbD_false_of_ne5 hi hi5]

private theorem singleSigInv_or_sigabrt {os : LinuxOsState}
    (h1 : (os.sigPending &&& ~~~os.sigMask) = 0#64)
    (h2 : (os.sigPending &&& ~~~SIGABRT_MASK) = 0#64)
    (hmasked : ((os.sigMask &&& SIGABRT_MASK) != 0#64) = true) :
    ((os.sigPending ||| SIGABRT_MASK) &&& ~~~os.sigMask) = 0#64 ∧
    ((os.sigPending ||| SIGABRT_MASK) &&& ~~~SIGABRT_MASK) = 0#64 := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.and_or_distrib_right, h1, sigabrt_and_not_mask_of_masked hmasked, BitVec.zero_or]
  · rw [BitVec.and_or_distrib_right, h2, show SIGABRT_MASK &&& ~~~SIGABRT_MASK = 0#64 by decide, BitVec.zero_or]

private theorem svcSingleSigInv_execTkill : SvcPreservesSingleSigInv (SvcRel.ofFn execTkill) := by
  intro s s' hs' hsig; cases hs'
  unfold execTkill AsmCore.execTkill
  dsimp only [SingleSigInv, applySyscallResult] at hsig ⊢
  repeat' (split)
  all_goals first
    | exact hsig
    | (rename_i hmasked; exact singleSigInv_or_sigabrt hsig.1 hsig.2 hmasked)

private theorem svcSingleSigInv_execTgkill : SvcPreservesSingleSigInv (SvcRel.ofFn execTgkill) := by
  intro s s' hs' hsig; cases hs'
  unfold execTgkill AsmCore.execTgkill
  dsimp only [SingleSigInv, applySyscallResult] at hsig ⊢
  repeat' (split)
  all_goals first
    | exact hsig
    | (rename_i hmasked; exact singleSigInv_or_sigabrt hsig.1 hsig.2 hmasked)

private theorem svcSingleSigInv_execRtSigaction : SvcPreservesSingleSigInv (SvcRel.ofFn execRtSigaction) := by
  intro s s' hs' hsig; cases hs'
  have hite : ∀ {c : Prop} [Decidable c] {a b : AsmCore.SyscallResult},
      SingleSigInv (applySyscallResult s a) →
      SingleSigInv (applySyscallResult s b) →
      SingleSigInv (applySyscallResult s (if c then a else b)) := by
    intro c _ a b ha hb; split <;> assumption
  unfold execRtSigaction AsmCore.execRtSigaction
  dsimp only
  refine hite hsig (hite hsig (hite hsig (hite hsig (hite hsig ?_))))
  have hos1 : ∀ (mem' : Memory) (ret' : BitVec 64) (st' : ExecStatus) (wr adv : Bool),
      SingleSigInv (applySyscallResult s
        { mem := mem', os := if (arm64Args s).a1 == 0#64 then s.os else
            let handler := s.mem.read64 (arm64Args s).a1
            let osAct := s.os.setSigAction ((arm64Args s).a0.truncate 32)
              { handler := handler
                flags := s.mem.read64 ((arm64Args s).a1 + 8#64) &&& arm64Abi.uapiSaFlags
                restorer := s.mem.read64 ((arm64Args s).a1 + 16#64)
                mask := s.mem.read64 ((arm64Args s).a1 + 24#64) &&& ~~~SIG_UNBLOCKABLE_MASK }
            if ((arm64Args s).a0.truncate 32 == LINUX_SIGABRT && handler == SIG_IGN) = true then
              osAct.setSigPending (osAct.sigPending &&& ~~~SIGABRT_MASK)
            else osAct,
          ret := ret', status := st', writeRet := wr, advancePc := adv }) := by
    intro mem' ret' st' wr adv
    dsimp only [SingleSigInv, applySyscallResult]
    split
    · exact hsig
    · split
      · dsimp only [LinuxOsState.setSigAction, LinuxOsState.setSigPending]
        rw [hsig.2]; exact ⟨BitVec.zero_and, BitVec.zero_and⟩
      · exact hsig
  exact hite (hos1 _ _ _ _ _) (hite (hos1 _ _ _ _ _) (hite (hite (hos1 _ _ _ _ _) (hos1 _ _ _ _ _)) (hos1 _ _ _ _ _)))

private theorem svcSingleSigInv_execRtSigprocmask : SvcPreservesSingleSigInv (SvcRel.ofFn execRtSigprocmask) := by
  intro s s' hs' hsig; cases hs'
  have hite : ∀ {c : Prop} [Decidable c] {a b : AsmCore.SyscallResult},
      (c → SingleSigInv (applySyscallResult s a)) →
      (¬ c → SingleSigInv (applySyscallResult s b)) →
      SingleSigInv (applySyscallResult s (if c then a else b)) := by
    intro c _ a b ha hb; by_cases hc : c <;> simp only [hc, ↓reduceIte]
    · exact ha hc
    · exact hb hc
  unfold execRtSigprocmask AsmCore.execRtSigprocmask
  dsimp only
  refine hite (fun _ => hsig) (fun _ => hite (fun _ => hsig) (fun _ => hite (fun _ => hsig)
    (fun _ => hite (fun _ => hsig) (fun _ => hite (fun _ => hsig) (fun _ => ?_)))))
  let os1 :=
    if (arm64Args s).a1 == 0#64 then s.os
    else s.os.setSigMask ((if (arm64Args s).a0.truncate 32 == 0#32 then s.os.sigMask ||| s.mem.read64 (arm64Args s).a1
      else if (arm64Args s).a0.truncate 32 == 1#32 then s.os.sigMask &&& ~~~s.mem.read64 (arm64Args s).a1
      else s.mem.read64 (arm64Args s).a1) &&& ~~~SIG_UNBLOCKABLE_MASK)
  have hos1_sp : os1.sigPending = s.os.sigPending := by
    dsimp only [os1]; split <;> rfl
  refine hite (fun _ => hsig) (fun _ => ?_)
  refine hite (fun hdel => ?_) (fun hnot0 => hite (fun _ => ?_) (fun hnotabrt => ?_))
  · dsimp only [SingleSigInv, applySyscallResult, AsmCore.SyscallResult.retVal, os1] at hdel hos1_sp ⊢
    exact ⟨beq_iff_eq.mp hdel, by rw [hos1_sp]; exact hsig.2⟩
  · refine hite (fun _ => ?_) (fun _ => hite (fun _ => ?_) (fun _ => ?_)) <;> (
      dsimp only [SingleSigInv, applySyscallResult, LinuxOsState.setSigPending, os1] at hos1_sp ⊢
      rw [hos1_sp, hsig.2]
      exact ⟨BitVec.zero_and, BitVec.zero_and⟩)
  · exfalso
    dsimp only [os1] at hos1_sp ⊢
    have hne0 : (s.os.sigPending &&& ~~~os1.sigMask) ≠ 0#64 := by
      intro hz; exact hnot0 (by dsimp only [os1] at hz ⊢; rw [hos1_sp]; exact beq_iff_eq.mpr hz)
    have hsp_abrt : s.os.sigPending = SIGABRT_MASK := by
      apply sigPending_eq_sigabrt_of_and hsig.2
      intro hz
      apply hne0
      have h0 : s.os.sigPending = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h2i := congrArg (fun x => x.getLsbD i) hsig.2
        have hzi := congrArg (fun x => x.getLsbD i) hz
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at h2i hzi ⊢
        cases ha : SIGABRT_MASK.getLsbD i <;> simp [ha] at h2i hzi ⊢
        · exact h2i
        · exact hzi
      rw [h0, BitVec.zero_and]
    have heq : (s.os.sigPending &&& ~~~os1.sigMask) = SIGABRT_MASK := by
      rw [hsp_abrt] at hne0 ⊢
      exact sigPending_eq_sigabrt_of_and
        (by rw [BitVec.and_assoc, BitVec.and_comm (~~~os1.sigMask), ← BitVec.and_assoc,
              show SIGABRT_MASK &&& ~~~SIGABRT_MASK = 0#64 by decide, BitVec.zero_and])
        (by rw [BitVec.and_assoc, BitVec.and_comm (~~~os1.sigMask), ← BitVec.and_assoc]; simpa using hne0)
    exact hnotabrt (by dsimp only [os1, arm64Args] at heq hos1_sp ⊢; rw [hos1_sp]; exact beq_iff_eq.mpr heq)

private theorem sr_osSigEq_applyOpenVerdict (mem : Memory) (os : LinuxOsState) (v : AsmCore.OpenVerdict) :
    OsSigEq (AsmCore.applyOpenVerdict mem os v).os os := by
  cases v with
  | opened _ _ p => cases p <;> exact osSigEq_rfl
  | errno _ => exact osSigEq_rfl
  | trap _ => exact osSigEq_rfl

private theorem sr_osSigEq_readIovecs (mem : Memory) (os : LinuxOsState) (vec : BitVec 64) (n : Nat) :
    ∀ r, AsmCore.readIovecs mem os vec n = .error r → OsSigEq r.os os := by
  induction n generalizing vec with
  | zero => intro r h; cases h
  | succ k ih =>
    intro r h
    dsimp only [AsmCore.readIovecs] at h
    split at h; · cases h; exact osSigEq_rfl
    split at h; · cases h; exact osSigEq_rfl
    split at h; · cases h; exact osSigEq_rfl
    cases hr : AsmCore.readIovecs mem os (vec + 16#64) k with
    | error r' => simp only [hr, Except.map] at h; cases h; exact ih (vec + 16#64) r hr
    | ok segs => simp only [hr, Except.map] at h; cases h

private theorem sr_osSigEq_execIovLoop (step : AsmCore.SyscallHandler)
    (hstep : ∀ abi args mem os, OsSigEq (step abi args mem os).os os)
    (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (acc : Nat) (segs : List (BitVec 64 × BitVec 64)) :
    OsSigEq (AsmCore.execIovLoop step abi args mem os acc segs).os os := by
  induction segs generalizing mem os acc with
  | nil => exact osSigEq_rfl
  | cons hd tl ih =>
    rcases hd with ⟨base, len⟩
    unfold AsmCore.execIovLoop
    have hr := hstep abi { args with a1 := base, a2 := len } mem os
    dsimp only
    split
    · repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact hr | exact osSigEq_trans (ih _ _ _) hr)
    · exact hr

private theorem sr_osSigEq_fsizeExceeded (mem : Memory) (os : LinuxOsState) :
    OsSigEq (AsmCore.fsizeExceededResult mem os).os os := by
  unfold AsmCore.fsizeExceededResult
  refine sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl osSigEq_rfl)

private theorem sr_osSigEq_execRwvCommon (step : AsmCore.SyscallHandler)
    (hstep : ∀ abi args mem os, OsSigEq (step abi args mem os).os os)
    (isRead : Bool) (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    OsSigEq (AsmCore.execRwvCommon step isRead abi args mem os).os os := by
  unfold AsmCore.execRwvCommon
  dsimp only
  refine sr_osSigEq_ite ?_ ?_
  · refine sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl ?_))
    cases hr : AsmCore.readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
    | error r => exact sr_osSigEq_readIovecs mem os args.a1 _ r hr
    | ok segs =>
      exact sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl osSigEq_rfl))
  · split
    · refine sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl ?_)))
      cases hr : AsmCore.readIovecs mem os args.a1 (args.a2.truncate 32).toNat with
      | error r => exact sr_osSigEq_readIovecs mem os args.a1 _ r hr
      | ok segs =>
        refine sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl ?_))
        cases os.fs.lookupFd (args.a0.truncate 32) with
        | errno _ => exact osSigEq_rfl
        | trap _ => exact osSigEq_rfl
        | ok p =>
          refine sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite ?_ (sr_osSigEq_execIovLoop step hstep _ _ _ _ _ _))
          cases os.rlimits.rlimFsize with
          | none => exact sr_osSigEq_execIovLoop step hstep _ _ _ _ _ _
          | some lim =>
            refine sr_osSigEq_ite (sr_osSigEq_fsizeExceeded _ _) (sr_osSigEq_execIovLoop step hstep _ _ _ _ _ _)
    · exact osSigEq_rfl

private theorem rel_imp_ite {c : Prop} [Decidable c] {P Q G : Prop}
    (hP : P → G) (hQ : Q → G) : (if c then P else Q) → G := by
  split <;> assumption

private theorem rel_imp_or {P Q G : Prop} (hP : P → G) (hQ : Q → G) : (P ∨ Q) → G :=
  fun h => h.elim hP hQ

private theorem rel_imp_and_r {P Q G : Prop} (hQ : Q → G) : (P ∧ Q) → G :=
  fun h => hQ h.2

private theorem rel_imp_exists {α : Type _} {P : α → Prop} {G : Prop}
    (h : ∀ x, P x → G) : (∃ x, P x) → G :=
  fun ⟨x, hx⟩ => h x hx

private theorem rel_imp_eq_apply {s s' : Arm64.State} {r : AsmCore.SyscallResult}
    (hr : OsSigEq r.os s.os) :
    s' = applySyscallResult s r → OsSigEq s'.os s.os := by
  rintro rfl; exact hr

private theorem rel_imp_fsResolve {α : Type} {x : AsmCore.FsResolve α} {G : Prop}
    {fErr : BitVec 64 → Prop} {fTrap : String → Prop} {fOk : α → Prop}
    (h1 : ∀ e, fErr e → G) (h2 : ∀ m, fTrap m → G) (h3 : ∀ a, fOk a → G) :
    (match x with | .errno e => fErr e | .trap m => fTrap m | .ok a => fOk a) → G := by
  cases x with
  | errno e => exact h1 e
  | trap m => exact h2 m
  | ok a => exact h3 a

private theorem rel_imp_option {α : Type} {x : Option α} {G : Prop}
    {fNone : Prop} {fSome : α → Prop}
    (h1 : fNone → G) (h2 : ∀ a, fSome a → G) :
    (match x with | none => fNone | some a => fSome a) → G := by
  cases x with
  | none => exact h1
  | some a => exact h2 a

private theorem eq_error_of_ite {c : Prop} [Decidable c] {α β : Type} {e r : α} {k : β}
    (h : (if c then Except.error e else Except.ok k) = Except.error r) : r = e := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, Except.error.injEq] at h; exact h.symm
  · simp only [hc, ↓reduceIte] at h; cases h

private theorem sr_osSigEq_execMmapAt (mem : Memory) (os : LinuxOsState)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (memForMap : Memory) (reclaimed unmappedTotal unmappedData : Nat) :
    OsSigEq (AsmCore.execMmapAt mem os base size prot memForMap reclaimed unmappedTotal unmappedData).os os := by
  unfold AsmCore.execMmapAt
  repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl)
  all_goals cases (reclaimed == 0) <;> exact osSigEq_rfl

private theorem sr_osSigEq_match_rlimFsize {c : Prop} [Decidable c]
    {mem : Memory} {os : LinuxOsState} {newLen : Nat} {fNone : AsmCore.SyscallResult}
    (hNone : OsSigEq fNone.os os) :
    OsSigEq (match (if c then match os.rlimits.rlimFsize with
      | some lim => if decide (newLen > lim) then some (AsmCore.fsizeExceededResult mem os) else none
      | none => none else none) with
      | some res => res | none => fNone).os os := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    cases os.rlimits.rlimFsize with
    | none => exact hNone
    | some lim =>
      by_cases hgt : decide (newLen > lim) = true
      · simp only [hgt, ↓reduceIte]; exact sr_osSigEq_fsizeExceeded mem os
      · simp only [hgt, Bool.false_eq_true, ↓reduceIte]; exact hNone
  · simp only [hc, ↓reduceIte]; exact hNone

private theorem sr_osSigEq_execRead (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    OsSigEq (AsmCore.execRead abi args mem os).os os := by
  unfold AsmCore.execRead
  dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ => exact osSigEq_rfl
  | trap _ => exact osSigEq_rfl
  | ok p =>
    rcases p with ⟨fd32, desc⟩
    dsimp only
    repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl)
    · cases desc.kind with
      | eventfd efd =>
        dsimp only [AsmCore.execEventfdRead]
        repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl)
      | _ => exact osSigEq_rfl
    · cases os.fs.stdinQueue <;> (try dsimp only; repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl))

private theorem sr_osSigEq_execWriteCommon (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (useExplicitPos : Bool) :
    OsSigEq (AsmCore.execWriteCommon abi args mem os useExplicitPos).os os := by
  unfold AsmCore.execWriteCommon
  dsimp only
  refine sr_osSigEq_ite osSigEq_rfl ?_
  cases os.fs.lookupFdSlot (args.a0.truncate 32) with
  | errno _ => exact osSigEq_rfl
  | trap _ => exact osSigEq_rfl
  | ok p =>
    rcases p with ⟨fd32, ofdId, desc⟩
    dsimp only
    refine sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite ?_ (sr_osSigEq_ite (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl osSigEq_rfl))
      (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite (sr_osSigEq_ite osSigEq_rfl osSigEq_rfl)
        (sr_osSigEq_ite ?_ (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl ?_)))))))
    · refine sr_osSigEq_ite ?_ (sr_osSigEq_ite ?_ ?_)
      · cases os.fs.stdioKindOfSlot fd32 ofdId desc <;> (try dsimp only; repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_))
      · repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_)
      · cases os.fs.stdioOutputStream? fd32 ofdId <;> (try dsimp only; repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_))
    · cases (AsmCore.FdEntry.ofSlotOfd ofdId desc).kind with
      | eventfd efd =>
        dsimp only
        refine sr_osSigEq_ite osSigEq_rfl ?_
        unfold AsmCore.execEventfdWrite; dsimp only
        repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
      | _ => repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_)
    · refine sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl ?_)
      have hfsz : ∀ {pos count' : Nat} {k : Nat → AsmCore.SyscallResult},
          (∀ c, OsSigEq (k c).os os) →
          OsSigEq (match (match os.rlimits.rlimFsize with
            | none => Except.ok count'
            | some lim => if decide (pos ≥ lim) then Except.error (AsmCore.fsizeExceededResult mem os) else Except.ok (min count' (lim - pos))) with
            | Except.error res => res
            | Except.ok count'' => k count'').os os := by
        intro pos count' k hk
        cases os.rlimits.rlimFsize with
        | none => exact hk count'
        | some lim =>
          by_cases h : decide (pos ≥ lim) = true
          · simp only [h, ↓reduceIte]; exact sr_osSigEq_fsizeExceeded _ _
          · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hk _
      refine hfsz fun count'' => ?_
      repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl)

private theorem sr_osSigEq_execWrite (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    OsSigEq (AsmCore.execWrite abi args mem os).os os :=
  sr_osSigEq_execWriteCommon abi args mem os false

private theorem svcSingleSigInv_of_liftFn {f : AsmCore.SyscallHandler}
    (h : ∀ args mem os, OsSigEq (f arm64Abi args mem os).os os) :
    SvcPreservesSingleSigInv (liftRel (AsmCore.SyscallHandlerRel.ofFn f)) := by
  intro s s' hs' hsig
  cases hs'
  rcases h (arm64Args s) s.mem s.os with ⟨hp, hm⟩
  exact ⟨by dsimp only [SingleSigInv, applySyscallResult]; rw [hp, hm]; exact hsig.1,
         by dsimp only [SingleSigInv, applySyscallResult]; rw [hp]; exact hsig.2⟩

private theorem svcSingleSigInv_stdio :
    ∀ p ∈ Syscall.stdioTable, SvcPreservesSingleSigInv p.2 := by
  intro p hp
  simp only [Syscall.stdioTable, AsmCore.Syscall.stdioTable, Arm64.liftTable,
    List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
    dsimp only [liftRel, AsmCore.execReadRel, AsmCore.execDevUrandomReadRel]
    repeat' (first
      | exact rel_imp_eq_apply (sr_osSigEq_execRead _ _ _ _)
      | exact rel_imp_eq_apply osSigEq_rfl
      | refine rel_imp_ite ?_ ?_
      | refine rel_imp_or ?_ ?_
      | refine rel_imp_and_r ?_
      | refine rel_imp_exists fun _ => ?_
      | refine rel_imp_option ?_ (fun _ => ?_)
      | (intro h; subst h; exact osSigEq_rfl)
      | split)
  · exact svcSingleSigInv_of_liftFn fun _ _ _ => sr_osSigEq_execWrite _ _ _ _
  · exact svcSingleSigInv_of_liftFn fun _ _ _ =>
      sr_osSigEq_execRwvCommon AsmCore.execRead sr_osSigEq_execRead true _ _ _ _
  · exact svcSingleSigInv_of_liftFn fun _ _ _ =>
      sr_osSigEq_execRwvCommon AsmCore.execWrite sr_osSigEq_execWrite false _ _ _ _
  · exact svcSingleSigInv_of_liftFn fun _ _ _ => osSigEq_rfl
  · exact svcSingleSigInv_of_liftFn fun _ _ _ => osSigEq_rfl

private theorem sr_osSigEq_execFtruncate (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    OsSigEq (AsmCore.execFtruncate abi args mem os).os os := by
  unfold AsmCore.execFtruncate; dsimp only
  refine sr_osSigEq_ite osSigEq_rfl ?_
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ => exact osSigEq_rfl
  | trap _ => exact osSigEq_rfl
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    refine sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite ?_
      (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl ?_)))))
    · cases os.fs.stdioKindOf fd desc <;> (try dsimp only; repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_))
    · refine sr_osSigEq_match_rlimFsize ?_
      refine sr_osSigEq_ite osSigEq_rfl ?_
      generalize (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) = path?
      cases os.fs.tree.inodes desc.ino with
      | none => cases path? <;> exact osSigEq_rfl
      | some inode =>
        cases path? <;> cases inode with
        | mk _ content => cases content <;> exact osSigEq_rfl

private theorem sr_osSigEq_execFallocate (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) :
    OsSigEq (AsmCore.execFallocate abi args mem os).os os := by
  unfold AsmCore.execFallocate; dsimp only
  cases os.fs.lookupFd (args.a0.truncate 32) with
  | errno _ => exact osSigEq_rfl
  | trap _ => exact osSigEq_rfl
  | ok p =>
    rcases p with ⟨fd, desc⟩; dsimp only
    refine sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl
      (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite ?_
      (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl
      (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl
      (sr_osSigEq_ite osSigEq_rfl ?_))))))))))))
    · cases os.fs.stdioKindOf fd desc <;> exact osSigEq_rfl
    · cases os.fs.tree.inodes desc.ino with
      | none =>
        dsimp only
        refine sr_osSigEq_ite osSigEq_rfl ?_
        cases os.rlimits.rlimFsize with
        | none =>
          generalize (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) = path?
          cases path? <;> exact osSigEq_rfl
        | some lim =>
          dsimp only
          by_cases hgt : decide (args.a2.toNat + args.a3.toNat > lim) = true
          · simp only [hgt, ↓reduceIte]; exact sr_osSigEq_fsizeExceeded _ _
          · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
            generalize (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) = path?
            cases path? <;> exact osSigEq_rfl
      | some inode =>
        cases inode with
        | mk mode content =>
          cases content with
          | dir | symlink _ | opaqueSymlink _ => exact osSigEq_rfl
          | file _ | opaqueFile _ =>
            dsimp only
            refine sr_osSigEq_ite osSigEq_rfl ?_
            cases os.rlimits.rlimFsize with
            | none =>
              generalize (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) = path?
              cases path? <;> exact osSigEq_rfl
            | some lim =>
              dsimp only
              by_cases hgt : decide (args.a2.toNat + args.a3.toNat > lim) = true
              · simp only [hgt, ↓reduceIte]; exact sr_osSigEq_fsizeExceeded _ _
              · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
                generalize (if desc.kind == .localFile then os.fs.tree.pathOf desc.ino else none) = path?
                cases path? <;> exact osSigEq_rfl

private theorem sr_osSigEq_execRenameatCommon (flags : BitVec 32) (abi : AsmCore.SyscallAbi)
    (args : AsmCore.SyscallArgs) (mem : Memory) (os : LinuxOsState) :
    OsSigEq (AsmCore.execRenameatCommon flags abi args mem os).os os := by
  unfold AsmCore.execRenameatCommon; dsimp only
  refine sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl ?_)
  cases AsmCore.readCString mem args.a1 with
  | trap _ => exact osSigEq_rfl
  | errno _ => exact osSigEq_rfl
  | ok oldRaw =>
    dsimp only
    cases AsmCore.readCString mem args.a3 with
    | trap _ => exact osSigEq_rfl
    | errno _ => exact osSigEq_rfl
    | ok newRaw =>
      dsimp only
      refine sr_osSigEq_ite osSigEq_rfl ?_
      cases AsmCore.resolveAtPath os.fs (args.a0.truncate 32)
          (if (AsmCore.stripTrailingSlashes oldRaw).isEmpty then "/" else AsmCore.stripTrailingSlashes oldRaw) false with
      | trap _ => exact osSigEq_rfl
      | errno _ => exact osSigEq_rfl
      | ok oldp =>
        rcases oldp with ⟨op, opath, oino⟩; dsimp only
        refine sr_osSigEq_ite osSigEq_rfl ?_
        cases AsmCore.resolveAtPath os.fs (args.a2.truncate 32)
            (if (AsmCore.stripTrailingSlashes newRaw).isEmpty then "/" else AsmCore.stripTrailingSlashes newRaw) false with
        | trap _ => exact osSigEq_rfl
        | errno _ => exact osSigEq_rfl
        | ok newp =>
          rcases newp with ⟨np, npath, nino⟩; dsimp only
          refine sr_osSigEq_ite osSigEq_rfl (sr_osSigEq_ite osSigEq_rfl ?_)
          cases op <;> try exact osSigEq_rfl
          cases opath <;> try exact osSigEq_rfl
          cases oino <;> try exact osSigEq_rfl
          cases np <;> try exact osSigEq_rfl
          cases npath <;> try exact osSigEq_rfl
          dsimp only
          cases os.fs.tree.inodes _ with
          | none => exact osSigEq_rfl
          | some oldInode =>
            cases os.fs.tree.lookupName _ <;> try exact osSigEq_rfl
            cases os.fs.tree.lookupName _ <;> try exact osSigEq_rfl
            dsimp only
            cases os.fs.tree.inodes _ <;> try exact osSigEq_rfl
            cases os.fs.tree.inodes _ <;> try exact osSigEq_rfl
            dsimp only
            repeat' (first
              | refine sr_osSigEq_ite ?_ ?_
              | exact osSigEq_rfl)
            cases AsmCore.checkOwnerPerm _ AsmCore.S_IWUSR <;> try exact osSigEq_rfl
            dsimp only
            cases AsmCore.checkOwnerPerm _ AsmCore.S_IWUSR <;> try exact osSigEq_rfl
            dsimp only
            split <;> try exact osSigEq_rfl
            split <;> try exact osSigEq_rfl
            cases oldInode with
            | mk _ content => cases content <;> exact osSigEq_rfl

private theorem svcSingleSigInv_fileIo :
    ∀ p ∈ Syscall.fileIoOnlyTable, SvcPreservesSingleSigInv p.2 := by
  intro p hp
  simp only [Syscall.fileIoOnlyTable, AsmCore.Syscall.fileIoOnlyTable, Arm64.liftTable,
    List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execFcntl]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execIoctl]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execUnlinkat]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · exact svcSingleSigInv_of_liftFn fun _ _ _ => sr_osSigEq_execRenameatCommon 0#32 _ _ _ _
  · exact svcSingleSigInv_of_liftFn fun _ _ _ => sr_osSigEq_execFtruncate _ _ _ _
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execFchdir]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execOpenat]
    cases AsmCore.checkOpenFlags arm64Abi (args.a2.truncate 32) with
    | some _ => exact sr_osSigEq_applyOpenVerdict _ _ _
    | none =>
      dsimp only
      cases AsmCore.readCString mem args.a1 with
      | trap _ => exact osSigEq_rfl
      | errno _ => dsimp only; cases os.fs.allocFdFrom 0 <;> exact osSigEq_rfl
      | ok _ => exact sr_osSigEq_applyOpenVerdict _ _ _
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execClose]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execLseek]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
    dsimp only [liftRel, AsmCore.execPread64Rel, AsmCore.execDevUrandomReadRel]
    repeat' (first
      | exact rel_imp_eq_apply osSigEq_rfl
      | refine rel_imp_ite ?_ ?_
      | refine rel_imp_or ?_ ?_
      | refine rel_imp_and_r ?_
      | refine rel_imp_exists fun _ => ?_
      | refine rel_imp_fsResolve (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
      | refine rel_imp_option ?_ (fun _ => ?_)
      | (intro h; subst h; exact osSigEq_rfl)
      | split)
  · exact svcSingleSigInv_of_liftFn fun _ _ _ => sr_osSigEq_execWriteCommon _ _ _ _ true
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    have hf : ∀ (abi : AsmCore.SyscallAbi) (a : AsmCore.SyscallArgs),
        OsSigEq (AsmCore.execFstat abi a mem os).os os := fun abi a => by
      dsimp only [AsmCore.execFstat]
      cases os.fs.lookupFd (a.a0.truncate 32) with
      | errno _ | trap _ => exact osSigEq_rfl
      | ok p =>
        rcases p with ⟨_, desc⟩
        dsimp only
        repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_)
    have hn : ∀ (abi : AsmCore.SyscallAbi),
        OsSigEq (AsmCore.execNewfstatat abi args mem os).os os := fun abi => by
      dsimp only [AsmCore.execNewfstatat]
      refine sr_osSigEq_ite osSigEq_rfl ?_
      generalize (if (args.a1 == 0#64 && (args.a3.truncate 32 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32) = true then
          AsmCore.FsResolve.ok "" else AsmCore.readCString mem args.a1) = pathRes
      cases pathRes with
      | errno _ | trap _ => exact osSigEq_rfl
      | ok rawPath =>
        dsimp only
        refine sr_osSigEq_ite (hf abi _) ?_
        cases AsmCore.resolveAtPath os.fs (args.a0.truncate 32) rawPath
            (followLast := ((args.a3.truncate 32 &&& AsmCore.AT_SYMLINK_NOFOLLOW_W32) == 0#32))
            (allowEmpty := ((args.a3.truncate 32 &&& AsmCore.AT_EMPTY_PATH_W32) != 0#32)) with
        | errno _ | trap _ => exact osSigEq_rfl
        | ok r =>
          rcases r with ⟨_, _, opt⟩
          cases opt with
          | none => exact osSigEq_rfl
          | some ino =>
            dsimp only
            cases os.fs.tree.inodes ino with
            | none => exact osSigEq_rfl
            | some _ => dsimp only; repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_)
    exact hn arm64Abi
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    have hf : ∀ (abi : AsmCore.SyscallAbi),
        OsSigEq (AsmCore.execFstat abi args mem os).os os := fun abi => by
      dsimp only [AsmCore.execFstat]
      cases os.fs.lookupFd (args.a0.truncate 32) with
      | errno _ | trap _ => exact osSigEq_rfl
      | ok p =>
        rcases p with ⟨_, desc⟩
        dsimp only
        repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_)
    exact hf arm64Abi
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execFsync]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · exact svcSingleSigInv_of_liftFn fun _ _ _ => sr_osSigEq_execRenameatCommon _ _ _ _ _
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execMkdirat]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execSymlinkat]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · exact svcSingleSigInv_of_liftFn fun _ _ _ => sr_osSigEq_execFallocate _ _ _ _
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execFchmod]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execFchmodat]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
    dsimp only [liftRel, AsmCore.execGetdents64Rel]
    repeat' (first
      | exact rel_imp_eq_apply osSigEq_rfl
      | refine rel_imp_ite ?_ ?_
      | refine rel_imp_or ?_ ?_
      | refine rel_imp_and_r ?_
      | refine rel_imp_exists fun _ => ?_
      | refine rel_imp_fsResolve (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
      | refine rel_imp_option ?_ (fun _ => ?_)
      | (intro h; subst h; exact osSigEq_rfl)
      | split)
  · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
    dsimp only [liftRel, AsmCore.execReadlinkatRel]
    repeat' (first
      | exact rel_imp_eq_apply osSigEq_rfl
      | refine rel_imp_ite ?_ ?_
      | refine rel_imp_or ?_ ?_
      | refine rel_imp_and_r ?_
      | refine rel_imp_exists fun _ => ?_
      | refine rel_imp_fsResolve (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
      | refine rel_imp_option ?_ (fun _ => ?_)
      | (intro h; subst h; exact osSigEq_rfl)
      | split)
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execUtimensat]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execUmask]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execStatx]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execOpenat2]
    repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl)
    cases AsmCore.readCString mem args.a1 with
    | trap _ => exact osSigEq_rfl
    | errno _ => dsimp only; cases os.fs.allocFdFrom 0 <;> exact osSigEq_rfl
    | ok _ => exact sr_osSigEq_applyOpenVerdict _ _ _

private theorem svcSingleSigInv_eventpoll :
    ∀ p ∈ Syscall.eventpollTable, SvcPreservesSingleSigInv p.2 := by
  intro p hp
  simp only [Syscall.eventpollTable, Arm64.liftTable, AsmCore.Syscall.eventpollTable,
    List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execEventfd2]
    refine sr_osSigEq_ite osSigEq_rfl ?_
    cases os.fs.allocFdFrom 0 <;> exact osSigEq_rfl
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execEpollCreate1]
    refine sr_osSigEq_ite osSigEq_rfl ?_
    cases os.fs.allocFdFrom 0 <;> exact osSigEq_rfl
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execEpollCtl]
    repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
  · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
    dsimp only [liftRel, AsmCore.execEpollPwaitRel]
    repeat' (first
      | exact rel_imp_eq_apply osSigEq_rfl
      | refine rel_imp_ite ?_ ?_
      | refine rel_imp_or ?_ ?_
      | refine rel_imp_and_r ?_
      | refine rel_imp_exists fun _ => ?_
      | refine rel_imp_fsResolve (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
      | refine rel_imp_option ?_ (fun _ => ?_)
      | (intro h; subst h; exact osSigEq_rfl)
      | split)

private theorem svcSingleSigInv_alloc :
    ∀ p ∈ Syscall.allocTable, SvcPreservesSingleSigInv p.2 := by
  intro p hp
  simp only [Syscall.allocTable, AsmCore.Syscall.allocTable, Arm64.liftTable,
    AsmCore.Syscall.overrideEntry, arm64AllocNrs, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execBrk]
    repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl)
  · apply svcSingleSigInv_of_liftFn; intro args mem os
    dsimp only [AsmCore.execMunmap]
    repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl)
  · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
    dsimp only [liftRel, AsmCore.execMremapRel]
    repeat' (first
      | refine rel_imp_ite ?_ ?_
      | refine rel_imp_or ?_ ?_
      | refine rel_imp_and_r ?_
      | refine rel_imp_exists fun _ => ?_
      | refine rel_imp_option ?_ (fun _ => ?_)
      | exact rel_imp_eq_apply osSigEq_rfl
      | exact rel_imp_eq_apply (sr_osSigEq_ite osSigEq_rfl osSigEq_rfl)
      | (intro h; subst h; exact osSigEq_rfl))
  · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
    dsimp only [liftRel, AsmCore.execMmapRel]
    repeat' (first
      | refine rel_imp_ite ?_ ?_
      | refine rel_imp_or ?_ ?_
      | refine rel_imp_and_r ?_
      | refine rel_imp_exists fun _ => ?_
      | refine rel_imp_option ?_ (fun _ => ?_)
      | exact rel_imp_eq_apply osSigEq_rfl
      | exact rel_imp_eq_apply (sr_osSigEq_ite osSigEq_rfl osSigEq_rfl)
      | exact rel_imp_eq_apply (sr_osSigEq_execMmapAt _ _ _ _ _ _ _ _ _)
      | (intro h; subst h; exact osSigEq_rfl))
  · change SvcPreservesSingleSigInv (SvcRel.ofFn execMprotect)
    apply svcSingleSigInv_of_osSigEq; intro s
    have hos : (execMprotect s).os = (AsmCore.execMprotect arm64Abi (arm64Args s) s.mem s.os).os := by
      unfold execMprotect; dsimp only; split <;> rfl
    rw [hos]
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped
    repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl)
  · change SvcPreservesSingleSigInv (liftRel AsmCore.execMadviseRel)
    apply svcSingleSigInv_of_rel_osSigEq; intro s s'
    dsimp only [liftRel, AsmCore.execMadviseRel]
    repeat' (first
      | refine rel_imp_ite ?_ ?_
      | refine rel_imp_or ?_ ?_
      | refine rel_imp_and_r ?_
      | refine rel_imp_exists fun _ => ?_
      | refine rel_imp_option ?_ (fun _ => ?_)
      | exact rel_imp_eq_apply osSigEq_rfl
      | exact rel_imp_eq_apply (by unfold AsmCore.execMadvise; repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl))
      | (intro h; subst h; exact osSigEq_rfl))

private theorem svcSingleSigInv_miscNet :
    ∀ p ∈ Syscall.pollTable ++ Syscall.signalsTable ++ Syscall.timeTable ++
        Syscall.randomTable ++ Syscall.miscTable ++ Syscall.netTable,
      SvcPreservesSingleSigInv p.2 := by
  intro p hp
  simp only [Syscall.pollTable, Syscall.signalsTable, Syscall.timeTable,
    Syscall.randomTable, Syscall.miscTable, Syscall.netTable,
    AsmCore.Syscall.pollTable, AsmCore.Syscall.signalsTable, AsmCore.Syscall.timeTable,
    AsmCore.Syscall.randomTable, AsmCore.Syscall.miscTable, AsmCore.Syscall.netTable,
    Arm64.liftTable, List.map, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp)
  · rcases hp with rfl
    apply svcSingleSigInv_of_rel_osSigEq; intro s s'
    dsimp only [liftRel, AsmCore.execPpollRel]
    repeat' (first
      | refine rel_imp_ite ?_ ?_
      | refine rel_imp_or ?_ ?_
      | refine rel_imp_and_r ?_
      | refine rel_imp_exists fun _ => ?_
      | refine rel_imp_option ?_ (fun _ => ?_)
      | exact rel_imp_eq_apply osSigEq_rfl
      | (intro h; subst h; exact osSigEq_rfl))
    all_goals
      try cases AsmCore.readTimespec s.mem (s.readReg64 .x2)
      try dsimp only
      repeat' (first
        | refine rel_imp_ite ?_ ?_
        | refine rel_imp_or ?_ ?_
        | refine rel_imp_and_r ?_
        | refine rel_imp_exists fun _ => ?_
        | exact rel_imp_eq_apply osSigEq_rfl
        | (intro h; subst h; exact osSigEq_rfl))
    all_goals
      try cases AsmCore.evalPpollEntries s.os.fs s.mem (s.readReg64 .x0) (s.readReg64 .x1 |>.truncate 32).toNat 0 0
      try dsimp only
      repeat' (first
        | refine rel_imp_ite ?_ ?_
        | refine rel_imp_or ?_ ?_
        | refine rel_imp_and_r ?_
        | refine rel_imp_exists fun _ => ?_
        | exact rel_imp_eq_apply osSigEq_rfl
        | (intro h; subst h; exact osSigEq_rfl))
  · rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact svcSingleSigInv_execTkill
    · exact svcSingleSigInv_execTgkill
    · apply svcSingleSigInv_of_liftFn; intro args mem os
      dsimp only [AsmCore.execSigaltstack]
      repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
    · exact svcSingleSigInv_execRtSigaction
    · exact svcSingleSigInv_execRtSigprocmask
  · rcases hp with rfl
    apply svcSingleSigInv_of_rel_osSigEq; intro s s'
    dsimp only [liftRel, AsmCore.execClockGettimeRel]
    repeat' (first
      | exact rel_imp_eq_apply osSigEq_rfl
      | refine rel_imp_ite ?_ ?_
      | refine rel_imp_or ?_ ?_
      | refine rel_imp_and_r ?_
      | refine rel_imp_exists fun _ => ?_
      | refine rel_imp_option ?_ (fun _ => ?_)
      | (intro h; subst h; exact osSigEq_rfl))
  · rcases hp with rfl
    apply svcSingleSigInv_of_rel_osSigEq; intro s s'
    dsimp only [liftRel, AsmCore.execGetrandomRel]
    repeat' (first
      | exact rel_imp_eq_apply osSigEq_rfl
      | refine rel_imp_ite ?_ ?_
      | refine rel_imp_or ?_ ?_
      | refine rel_imp_and_r ?_
      | refine rel_imp_exists fun _ => ?_
      | refine rel_imp_option ?_ (fun _ => ?_)
      | (intro h; subst h; exact osSigEq_rfl))
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply svcSingleSigInv_of_liftFn; intro args mem os
      dsimp only [AsmCore.execSetTidAddress]; exact osSigEq_rfl
    · apply svcSingleSigInv_of_liftFn; intro args mem os
      dsimp only [AsmCore.execFutex]
      repeat' (first | exact osSigEq_rfl | refine sr_osSigEq_ite ?_ ?_ | split)
    · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
      dsimp only [liftRel, AsmCore.execSchedGetaffinityRel]
      repeat' (first
        | exact rel_imp_eq_apply osSigEq_rfl
        | refine rel_imp_ite ?_ ?_
        | refine rel_imp_or ?_ ?_
        | refine rel_imp_and_r ?_
        | refine rel_imp_exists fun _ => ?_
        | (intro h; subst h; exact osSigEq_rfl))
    · apply svcSingleSigInv_of_liftFn; intro args mem os
      dsimp only [AsmCore.execSchedYield]; exact osSigEq_rfl
    · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
      dsimp only [liftRel, AsmCore.execPrctlRel]
      repeat' (first
        | exact rel_imp_eq_apply osSigEq_rfl
        | refine rel_imp_ite ?_ ?_
        | refine rel_imp_or ?_ ?_
        | refine rel_imp_and_r ?_
        | refine rel_imp_exists fun _ => ?_
        | (intro h; subst h; exact osSigEq_rfl)
        | split)
    · apply svcSingleSigInv_of_liftFn; intro args mem os
      dsimp only [AsmCore.execGetpid]; exact osSigEq_rfl
    · apply svcSingleSigInv_of_liftFn; intro args mem os
      dsimp only [AsmCore.execGetpid]; exact osSigEq_rfl
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply svcSingleSigInv_of_liftFn; intro args mem os
      dsimp only [AsmCore.execSocket]
      cases os.fs.allocFdFrom 0 <;> (try dsimp only; repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl))
    · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
      dsimp only [liftRel, AsmCore.execConnectRel]
      repeat' (first
        | exact rel_imp_eq_apply osSigEq_rfl
        | refine rel_imp_ite ?_ ?_
        | refine rel_imp_or ?_ ?_
        | refine rel_imp_and_r ?_
        | refine rel_imp_exists fun _ => ?_
        | refine rel_imp_fsResolve (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
        | refine rel_imp_option ?_ (fun _ => ?_)
        | (intro h; subst h; exact osSigEq_rfl)
        | split)
    · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
      dsimp only [liftRel, AsmCore.execSendtoRel]
      repeat' (first
        | exact rel_imp_eq_apply osSigEq_rfl
        | refine rel_imp_ite ?_ ?_
        | refine rel_imp_or ?_ ?_
        | refine rel_imp_and_r ?_
        | refine rel_imp_exists fun _ => ?_
        | refine rel_imp_fsResolve (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
        | refine rel_imp_option ?_ (fun _ => ?_)
        | (intro h; subst h; exact osSigEq_rfl)
        | split)
    · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
      dsimp only [liftRel, AsmCore.execRecvfromRel]
      repeat' (first
        | exact rel_imp_eq_apply osSigEq_rfl
        | refine rel_imp_ite ?_ ?_
        | refine rel_imp_or ?_ ?_
        | refine rel_imp_and_r ?_
        | refine rel_imp_exists fun _ => ?_
        | refine rel_imp_fsResolve (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
        | refine rel_imp_option ?_ (fun _ => ?_)
        | (intro h; subst h; exact osSigEq_rfl)
        | split)
    · apply svcSingleSigInv_of_liftFn; intro args mem os
      dsimp only [AsmCore.execSetsockopt]
      cases os.fs.lookupFd (args.a0.truncate 32) with
      | errno _ => exact osSigEq_rfl
      | trap _ => exact osSigEq_rfl
      | ok p =>
        rcases p with ⟨_, desc⟩; dsimp only
        cases desc.kind with
        | socket sock =>
          dsimp only
          refine sr_osSigEq_ite osSigEq_rfl ?_
          cases sock with
          | unix _ => dsimp only; repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl)
          | inet _ st => cases st <;> (dsimp only; repeat' (first | refine sr_osSigEq_ite ?_ ?_ | exact osSigEq_rfl))
        | _ => exact osSigEq_rfl
    · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
      dsimp only [liftRel, AsmCore.execGetsockoptRel]
      repeat' (first
        | exact rel_imp_eq_apply osSigEq_rfl
        | refine rel_imp_ite ?_ ?_
        | refine rel_imp_or ?_ ?_
        | refine rel_imp_and_r ?_
        | refine rel_imp_exists fun _ => ?_
        | refine rel_imp_fsResolve (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
        | refine rel_imp_option ?_ (fun _ => ?_)
        | (intro h; subst h; exact osSigEq_rfl)
        | split)
    · apply svcSingleSigInv_of_rel_osSigEq; intro s s'
      dsimp only [liftRel, AsmCore.execShutdownRel]
      repeat' (first
        | exact rel_imp_eq_apply osSigEq_rfl
        | refine rel_imp_ite ?_ ?_
        | refine rel_imp_or ?_ ?_
        | refine rel_imp_and_r ?_
        | refine rel_imp_exists fun _ => ?_
        | refine rel_imp_fsResolve (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
        | refine rel_imp_option ?_ (fun _ => ?_)
        | (intro h; subst h; exact osSigEq_rfl)
        | split)

private theorem svcSingleSigInv_standard : SvcPreservesSingleSigInv Syscall.standard := by
  apply svcSingleSigInv_dispatch Syscall.standardTable
  intro p hp
  simp only [Syscall.standardTable, List.mem_append] at hp
  rcases hp with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact svcSingleSigInv_stdio p h
  · exact svcSingleSigInv_fileIo p h
  · exact svcSingleSigInv_miscNet p (by simp [h])
  · exact svcSingleSigInv_eventpoll p h
  · exact svcSingleSigInv_alloc p h
  · exact svcSingleSigInv_miscNet p (by simp [h])
  · exact svcSingleSigInv_miscNet p (by simp [h])
  · exact svcSingleSigInv_miscNet p (by simp [h])
  · exact svcSingleSigInv_miscNet p (by simp [h])
  · exact svcSingleSigInv_miscNet p (by simp [h])

/-- Every single-threaded `Arm64.Step Program.pureMem` preserves `SingleSigInv`. -/
theorem step_pureMem_singleSigInv {s s' : Arm64.State}
    (hstep : Arm64.Step Program.pureMem s s')
    (hsig : SingleSigInv s) :
    SingleSigInv s' := by
  cases hstep with
  | exec _ _ _ hexec =>
    have hos := execInst_os_eq _ s s' hexec
    exact ⟨by rw [hos]; exact hsig.1, by rw [hos]; exact hsig.2⟩
  | halt_unmapped _ _ =>
    exact hsig
  | exec_svc_movprfx _ _ _ =>
    exact hsig
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', hrel, _, _, rfl⟩
    exact svcSingleSigInv_standard s sRaw hrel hsig

/-! ## 3. Trace-Preserving Reachability & Multi-Step Simulation -/

/-- Lift `Arm64.StepReachesTrace Program.pureMem` from any `ms0` satisfying `IsSingleThreadOf ms0 s0`
    to `MtStepReachesTrace Program.pureMem`, preserving the exact emitted `List Effect` trace. -/
theorem single_to_mt_stepReachesTrace_of_isSingle
    {s0 : Arm64.State} {ms0 : MtState} {tr0 : List Effect}
    {doneSingle : Arm64.State → List Effect → Prop}
    {doneMt : MtState → List Effect → Prop}
    (his0 : IsSingleThreadOf ms0 s0)
    (hsingle : Arm64.StepReachesTrace Program.pureMem doneSingle s0 tr0)
    (hmon : ∀ s ms, Arm64.Steps Program.pureMem s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hno_ex : ∀ s tr msg, s.status = .Exception msg → ¬ doneSingle s tr)
    (hdone : ∀ s ms tr, IsSingleThreadOf ms s → doneSingle s tr → doneMt ms tr)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    MtStepReachesTrace Program.pureMem doneMt ms0 tr0 := by
  induction hsingle generalizing ms0 with
  | here hd =>
    exact MtStepReachesTrace.here (hdone _ _ _ his0 hd)
  | @step sCur trCur hrun hprog hnext ih =>
    have hno_trap : ∀ s' msg, s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem sCur s' := by
      intro s' msg hex htrap
      cases hnext s' htrap with
      | here hd => exact hno_ex s' _ msg hex hd
      | step hrun' _ _ => rw [hex] at hrun'; cases hrun'
    refine MtStepReachesTrace.step ((procStatus_of_isSingle his0).trans hrun)
      (mtStep_progress_of_single his0 hprog) ?_
    intro tid ms' hmt_step
    have hmon_now := hmon sCur ms0 (Arm64.Steps.refl sCur) his0
    obtain ⟨htid, s', hs'_step, his'⟩ := mtStep_backward_sim his0 hmon_now hno_trap hmt_step hsig0
    subst htid
    rw [single_to_mt_stepEffects his0 his' hmon_now (fun _ => hsig0)]
    exact ih s' hs'_step his' (fun s'' ms'' hsteps => hmon s'' ms'' (Arm64.Steps.step hs'_step hsteps))
      (step_pureMem_singleSigInv hs'_step hsig0)

/-- Lift `Arm64.StepReachesTrace Program.pureMem` from `s0` to
    `MtStepReachesTrace Program.pureMem` starting at `MtState.ofSingle s0`. -/
theorem single_to_mt_stepReachesTrace
    {s0 : Arm64.State} {tr0 : List Effect}
    {doneSingle : Arm64.State → List Effect → Prop}
    {doneMt : MtState → List Effect → Prop}
    (hsingle : Arm64.StepReachesTrace Program.pureMem doneSingle s0 tr0)
    (hmon : ∀ s ms, Arm64.Steps Program.pureMem s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hno_ex : ∀ s tr msg, s.status = .Exception msg → ¬ doneSingle s tr)
    (hdone : ∀ s ms tr, IsSingleThreadOf ms s → doneSingle s tr → doneMt ms tr)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    MtStepReachesTrace Program.pureMem doneMt (MtState.ofSingle s0) tr0 :=
  single_to_mt_stepReachesTrace_of_isSingle (isSingleThreadOf_ofSingle s0) hsingle hmon hno_ex hdone hsig0

/-- Lift `Arm64.StepReachesTrace prog` for any `prog : Program` with `prog.threading = .singleThread`
    from any `ms0` satisfying `IsSingleThreadOf ms0 s0` (no trap side-condition required). -/
theorem single_to_mt_stepReachesTrace_prog_of_isSingle
    {prog : Program} (hallow : prog.threading = .singleThread)
    {s0 : Arm64.State} {ms0 : MtState} {tr0 : List Effect}
    {doneSingle : Arm64.State → List Effect → Prop}
    {doneMt : MtState → List Effect → Prop}
    (his0 : IsSingleThreadOf ms0 s0)
    (hsingle : Arm64.StepReachesTrace prog doneSingle s0 tr0)
    (hmon : ∀ s ms, Arm64.Steps prog s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hdone : ∀ s ms tr, IsSingleThreadOf ms s → doneSingle s tr → doneMt ms tr) :
    MtStepReachesTrace prog doneMt ms0 tr0 := by
  induction hsingle generalizing ms0 with
  | here hd =>
    exact MtStepReachesTrace.here (hdone _ _ _ his0 hd)
  | @step sCur trCur hrun hprog hnext ih =>
    refine MtStepReachesTrace.step ((procStatus_of_isSingle his0).trans hrun)
      (mtStep_progress_of_single_prog hallow his0 hprog) ?_
    intro tid ms' hmt_step
    have hmon_now := hmon sCur ms0 (Arm64.Steps.refl sCur) his0
    obtain ⟨htid, s', hs'_step, his'⟩ := mtStep_backward_sim_prog hallow his0 hmon_now hmt_step
    subst htid
    rw [single_to_mt_stepEffects_prog hallow his0 his']
    exact ih s' hs'_step his' (fun s'' ms'' hsteps => hmon s'' ms'' (Arm64.Steps.step hs'_step hsteps))

/-- Lift `Arm64.StepReachesTrace prog` for any `prog : Program` with `prog.threading = .singleThread`
    from `s0` to `MtStepReachesTrace prog` starting at `MtState.ofSingle s0`. -/
theorem single_to_mt_stepReachesTrace_prog
    {prog : Program} (hallow : prog.threading = .singleThread)
    {s0 : Arm64.State} {tr0 : List Effect}
    {doneSingle : Arm64.State → List Effect → Prop}
    {doneMt : MtState → List Effect → Prop}
    (hsingle : Arm64.StepReachesTrace prog doneSingle s0 tr0)
    (hmon : ∀ s ms, Arm64.Steps prog s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hdone : ∀ s ms tr, IsSingleThreadOf ms s → doneSingle s tr → doneMt ms tr) :
    MtStepReachesTrace prog doneMt (MtState.ofSingle s0) tr0 :=
  single_to_mt_stepReachesTrace_prog_of_isSingle hallow (isSingleThreadOf_ofSingle s0) hsingle hmon hdone

/-- Backward multi-step trace simulation for `Program.pureMem` from any `ms0` with
    `IsSingleThreadOf ms0 s0`: every `MtStepsTrace Program.pureMem ms0 msf tr` corresponds to an
    `Arm64.StepsTrace Program.pureMem s0 sf tr` with identical effect trace `tr` and
    `IsSingleThreadOf msf sf`. -/
theorem mt_to_single_stepsTrace_of_isSingle
    {s0 : Arm64.State} {ms0 msf : MtState} {tr : List Effect}
    (his0 : IsSingleThreadOf ms0 s0)
    (hsteps : MtStepsTrace Program.pureMem ms0 msf tr)
    (hmon : ∀ s ms, Arm64.Steps Program.pureMem s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hno_trap : ∀ s s' msg, Arm64.Steps Program.pureMem s0 s →
      s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ∃ sf, IsSingleThreadOf msf sf ∧ Arm64.StepsTrace Program.pureMem s0 sf tr := by
  induction hsteps generalizing s0 with
  | refl ms =>
    exact ⟨s0, his0, Arm64.StepsTrace.refl s0⟩
  | step h1 h2 ih =>
    have hmon0 := hmon s0 _ (Arm64.Steps.refl s0) his0
    obtain ⟨htid, s1, hs1_step, his1⟩ :=
      mtStep_backward_sim his0 hmon0
        (fun s' msg hex => hno_trap s0 s' msg (Arm64.Steps.refl s0) hex) h1 hsig0
    subst htid
    obtain ⟨sf, hisf, hrest⟩ := ih his1
      (fun s ms hs => hmon s ms (Arm64.Steps.step hs1_step hs))
      (fun s s' msg hs => hno_trap s s' msg (Arm64.Steps.step hs1_step hs))
      (step_pureMem_singleSigInv hs1_step hsig0)
    refine ⟨sf, hisf, ?_⟩
    rw [single_to_mt_stepEffects his0 his1 hmon0 (fun _ => hsig0)]
    exact Arm64.StepsTrace.step hs1_step hrest

/-- Backward multi-step trace simulation for `Program.pureMem` from `MtState.ofSingle s0`
    (used for `ProcessPartialRunsTo`, `ProcessExitsWithTrace`, and `ElfSyscallEquiv`). -/
theorem mt_to_single_stepsTrace
    {s0 : Arm64.State} {msf : MtState} {tr : List Effect}
    (hsteps : MtStepsTrace Program.pureMem (MtState.ofSingle s0) msf tr)
    (hmon : ∀ s ms, Arm64.Steps Program.pureMem s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hno_trap : ∀ s s' msg, Arm64.Steps Program.pureMem s0 s →
      s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ∃ sf, IsSingleThreadOf msf sf ∧ Arm64.StepsTrace Program.pureMem s0 sf tr :=
  mt_to_single_stepsTrace_of_isSingle (isSingleThreadOf_ofSingle s0) hsteps hmon hno_trap hsig0

/-- Backward multi-step trace simulation for any `prog : Program` with `prog.threading = .singleThread`
    from any `ms0` with `IsSingleThreadOf ms0 s0` (no trap side-condition required). -/
theorem mt_to_single_stepsTrace_prog_of_isSingle
    {prog : Program} (hallow : prog.threading = .singleThread)
    {s0 : Arm64.State} {ms0 msf : MtState} {tr : List Effect}
    (his0 : IsSingleThreadOf ms0 s0)
    (hsteps : MtStepsTrace prog ms0 msf tr)
    (hmon : ∀ s ms, Arm64.Steps prog s0 s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ∃ sf, IsSingleThreadOf msf sf ∧ Arm64.StepsTrace prog s0 sf tr := by
  induction hsteps generalizing s0 with
  | refl ms =>
    exact ⟨s0, his0, Arm64.StepsTrace.refl s0⟩
  | step h1 h2 ih =>
    have hmon0 := hmon s0 _ (Arm64.Steps.refl s0) his0
    obtain ⟨htid, s1, hs1_step, his1⟩ :=
      mtStep_backward_sim_prog hallow his0 hmon0 h1
    subst htid
    obtain ⟨sf, hisf, hrest⟩ := ih his1
      (fun s ms hs => hmon s ms (Arm64.Steps.step hs1_step hs))
    refine ⟨sf, hisf, ?_⟩
    rw [single_to_mt_stepEffects_prog hallow his0 his1]
    exact Arm64.StepsTrace.step hs1_step hrest

/-- Backward multi-step trace simulation for any `prog : Program` with `prog.threading = .singleThread`
    from `MtState.ofSingle s0`. -/
theorem mt_to_single_stepsTrace_prog
    {prog : Program} (hallow : prog.threading = .singleThread)
    {s0 : Arm64.State} {msf : MtState} {tr : List Effect}
    (hsteps : MtStepsTrace prog (MtState.ofSingle s0) msf tr)
    (hmon : ∀ s ms, Arm64.Steps prog s0 s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ∃ sf, IsSingleThreadOf msf sf ∧ Arm64.StepsTrace prog s0 sf tr :=
  mt_to_single_stepsTrace_prog_of_isSingle hallow (isSingleThreadOf_ofSingle s0) hsteps hmon

/-! ## 4. Trap-Freedom Helpers & Process / Whole-Binary Lifting Theorems -/

private theorem exists_stepsTrace_of_steps {prog : Program} {s1 s2 : Arm64.State}
    (h : Arm64.Steps prog s1 s2) :
    ∃ tr, Arm64.StepsTrace prog s1 s2 tr := by
  induction h with
  | refl s => exact ⟨[], Arm64.StepsTrace.refl s⟩
  | step h1 _ ih =>
    rcases ih with ⟨tr, htr⟩
    exact ⟨_, Arm64.StepsTrace.step h1 htr⟩

private theorem steps_snoc {prog : Program} {s1 s2 s3 : Arm64.State}
    (h1 : Arm64.Steps prog s1 s2) (h2 : Arm64.Step prog s2 s3) :
    Arm64.Steps prog s1 s3 := by
  induction h1 with
  | refl _ => exact Arm64.Steps.step h2 (Arm64.Steps.refl _)
  | step ha _ ih => exact Arm64.Steps.step ha (ih h2)

/-- Any `Arm64.StepReachesTrace` whose terminal predicate `done` excludes both `.Running` and
    `.Exception` implies that no reachable state can trap with `.Exception`. -/
theorem no_trap_of_stepReachesTrace {prog : Program} {done : Arm64.State → List Effect → Prop}
    {s0 : Arm64.State} {tr0 : List Effect}
    (hreach : Arm64.StepReachesTrace prog done s0 tr0)
    (hdone_stopped : ∀ s tr, done s tr → s.status ≠ .Running)
    (hno_ex : ∀ s tr msg, s.status = .Exception msg → ¬ done s tr) :
    ∀ s s' msg, Arm64.Steps prog s0 s → s'.status = .Exception msg → ¬ Arm64.Step prog s s' := by
  have hstep_run : ∀ {a b : Arm64.State}, Arm64.Step prog a b → a.status = .Running := by
    intro a b h; cases h <;> assumption
  have hreach_step : ∀ {s1 s2 : Arm64.State}, Arm64.Steps prog s1 s2 →
      ∀ {tr1}, Arm64.StepReachesTrace prog done s1 tr1 →
      ∃ tr2, Arm64.StepReachesTrace prog done s2 tr2 := by
    intro s1 s2 hsteps
    induction hsteps with
    | refl _ => intro tr1 hr; exact ⟨tr1, hr⟩
    | step h1 _ ih =>
      intro tr1 hr
      have hrun1 := hstep_run h1
      cases hr with
      | here hd => exact False.elim (hdone_stopped _ _ hd hrun1)
      | step _ _ hnext => exact ih (hnext _ h1)
  intro s s' msg hsteps hex htrap
  obtain ⟨_, hr⟩ := hreach_step hsteps hreach
  have hrun := hstep_run htrap
  cases hr with
  | here hd => exact hdone_stopped _ _ hd hrun
  | step _ _ hnext =>
    cases hnext s' htrap with
    | here hd => exact hno_ex s' _ msg hex hd
    | step hrun' _ _ => rw [hex] at hrun'; cases hrun'

/-- Convenience specialization of `no_trap_of_stepReachesTrace` for `SingleProcessRunsTo`. -/
theorem no_trap_of_singleProcessRunsTo
    {prog : Program} {s0 : Arm64.State}
    {post : ProcessOutcome → Prop} {oom : Arm64.State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsingle : SingleProcessRunsTo prog s0 post oom tracePost) :
    ∀ s s' msg, Arm64.Steps prog s0 s → s'.status = .Exception msg → ¬ Arm64.Step prog s s' := by
  refine no_trap_of_stepReachesTrace hsingle ?_ ?_
  · intro s _ hd hrun
    rcases hd with ⟨_, hterm, _, _⟩ | ⟨hoom_st, _⟩
    · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (dsimp only [singleArm64Machine] at hst; rw [hrun] at hst; cases hst)
    · dsimp only [singleArm64Machine] at hoom_st; rw [hrun] at hoom_st; cases hoom_st
  · intro s _ msg hex hd
    rcases hd with ⟨_, hterm, _, _⟩ | ⟨hoom_st, _⟩
    · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (dsimp only [singleArm64Machine] at hst; rw [hex] at hst; cases hst)
    · dsimp only [singleArm64Machine] at hoom_st; rw [hex] at hoom_st; cases hoom_st

/-- Convenience trap-freedom lemma for `SingleProcessPartialRunsTo`. -/
theorem no_trap_of_singleProcessPartialRunsTo
    {prog : Program} {s0 : Arm64.State}
    {post : ProcessOutcome → Prop} {oom : Arm64.State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsingle : SingleProcessPartialRunsTo prog s0 post oom tracePost) :
    ∀ s s' msg, Arm64.Steps prog s0 s → s'.status = .Exception msg → ¬ Arm64.Step prog s s' := by
  intro s s' msg hsteps hex htrap
  obtain ⟨tr, htr⟩ := exists_stepsTrace_of_steps (steps_snoc hsteps htrap)
  rcases (hsingle s' tr htr).2 with ⟨_, hterm, _, _⟩ | ⟨hoom_st, _⟩ | ⟨hrun', _⟩
  · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (dsimp only [singleArm64Machine] at hst; rw [hex] at hst; cases hst)
  · dsimp only [singleArm64Machine] at hoom_st; rw [hex] at hoom_st; cases hoom_st
  · dsimp only [singleArm64Machine] at hrun'; rw [hex] at hrun'; cases hrun'

/-- Lift any OOM predicate from single-threaded `Arm64.State` to `MtState`. -/
@[expose] def liftOom (oom : Arm64.State → Prop) (ms : MtState) : Prop :=
  ∃ s, IsSingleThreadOf ms s ∧ oom s

/-- Lift a single-threaded demonic total-correctness proof (`SingleProcessRunsTo Program.pureMem`)
    to unified `ProcessRunsTo Program.pureMem (MtState.ofSingle s0)` with an arbitrary target OOM
    predicate `oomMt` implied by `oom` under `IsSingleThreadOf`. -/
theorem single_to_mt_processRunsTo_oom
    {s0 : Arm64.State} {post : ProcessOutcome → Prop}
    {oom : Arm64.State → Prop} {oomMt : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsingle : SingleProcessRunsTo Program.pureMem s0 post oom tracePost)
    (hmon : ∀ s ms, Arm64.Steps Program.pureMem s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hoom : ∀ s ms, IsSingleThreadOf ms s → oom s → oomMt ms)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) post oomMt tracePost := by
  refine single_to_mt_stepReachesTrace hsingle hmon ?_ ?_ hsig0
  · intro s _ msg hex hd
    rcases hd with ⟨_, hterm, _, _⟩ | ⟨hoom_st, _⟩
    · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> (dsimp only [singleArm64Machine] at hst; rw [hex] at hst; cases hst)
    · dsimp only [singleArm64Machine] at hoom_st; rw [hex] at hoom_st; cases hoom_st
  · intro s ms tr his hd
    rcases hd with ⟨out, hterm, hpost, htr⟩ | ⟨hoom_st, hoom_s⟩
    · exact Or.inl ⟨out, (terminatedOutcome_of_isSingle his).mpr hterm, hpost, htr⟩
    · exact Or.inr ⟨(procStatus_of_isSingle his).trans hoom_st, hoom s ms his hoom_s⟩

/-- Lift a single-threaded demonic total-correctness proof (`SingleProcessRunsTo Program.pureMem`)
    to unified `ProcessRunsTo Program.pureMem (MtState.ofSingle s0) post (liftOom oom) tracePost`. -/
theorem single_to_mt_processRunsTo
    {s0 : Arm64.State} {post : ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsingle : SingleProcessRunsTo Program.pureMem s0 post oom tracePost)
    (hmon : ∀ s ms, Arm64.Steps Program.pureMem s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessRunsTo Program.pureMem (MtState.ofSingle s0) post (liftOom oom) tracePost :=
  single_to_mt_processRunsTo_oom hsingle hmon (fun s _ his h => ⟨s, his, h⟩) hsig0

/-- Lift `SingleProcessRunsTo prog` for any `prog : Program` with `prog.threading = .singleThread`
    to unified `ProcessRunsTo prog (MtState.ofSingle s0) post oomMt tracePost`. -/
theorem single_to_mt_processRunsTo_prog_oom
    {prog : Program} (hallow : prog.threading = .singleThread)
    {s0 : Arm64.State} {post : ProcessOutcome → Prop}
    {oom : Arm64.State → Prop} {oomMt : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsingle : SingleProcessRunsTo prog s0 post oom tracePost)
    (hmon : ∀ s ms, Arm64.Steps prog s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hoom : ∀ s ms, IsSingleThreadOf ms s → oom s → oomMt ms) :
    ProcessRunsTo prog (MtState.ofSingle s0) post oomMt tracePost := by
  refine single_to_mt_stepReachesTrace_prog hallow hsingle hmon ?_
  intro s ms tr his hd
  rcases hd with ⟨out, hterm, hpost, htr⟩ | ⟨hoom_st, hoom_s⟩
  · exact Or.inl ⟨out, (terminatedOutcome_of_isSingle his).mpr hterm, hpost, htr⟩
  · exact Or.inr ⟨(procStatus_of_isSingle his).trans hoom_st, hoom s ms his hoom_s⟩

/-- Lift `SingleProcessRunsTo prog` for any `prog : Program` with `prog.threading = .singleThread`
    to unified `ProcessRunsTo prog (MtState.ofSingle s0) post (liftOom oom) tracePost`. -/
theorem single_to_mt_processRunsTo_prog
    {prog : Program} (hallow : prog.threading = .singleThread)
    {s0 : Arm64.State} {post : ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsingle : SingleProcessRunsTo prog s0 post oom tracePost)
    (hmon : ∀ s ms, Arm64.Steps prog s0 s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ProcessRunsTo prog (MtState.ofSingle s0) post (liftOom oom) tracePost :=
  single_to_mt_processRunsTo_prog_oom hallow hsingle hmon (fun s _ his h => ⟨s, his, h⟩)

/-- Lift a single-threaded partial-correctness proof (`SingleProcessPartialRunsTo Program.pureMem`)
    to unified `ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0)` with arbitrary target
    OOM predicate `oomMt`. -/
theorem single_to_mt_processPartialRunsTo_oom
    {s0 : Arm64.State} {post : ProcessOutcome → Prop}
    {oom : Arm64.State → Prop} {oomMt : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsingle : SingleProcessPartialRunsTo Program.pureMem s0 post oom tracePost)
    (hmon : ∀ s ms, Arm64.Steps Program.pureMem s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hoom : ∀ s ms, IsSingleThreadOf ms s → oom s → oomMt ms)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) post oomMt tracePost := by
  intro ms' tr hmt_steps
  obtain ⟨s', his', hs'_steps⟩ :=
    mt_to_single_stepsTrace hmt_steps hmon (no_trap_of_singleProcessPartialRunsTo hsingle) hsig0
  refine ⟨trivial, ?_⟩
  rcases (hsingle s' tr hs'_steps).2 with ⟨out, hterm, hpost, htr⟩ | ⟨hoom_st, hoom_s⟩ | ⟨hrun, hprog⟩
  · exact Or.inl ⟨out, (terminatedOutcome_of_isSingle his').mpr hterm, hpost, htr⟩
  · exact Or.inr (Or.inl ⟨(procStatus_of_isSingle his').trans hoom_st, hoom s' ms' his' hoom_s⟩)
  · exact Or.inr (Or.inr ⟨(procStatus_of_isSingle his').trans hrun, mtStepU_progress_of_single his' hprog⟩)

/-- Lift a single-threaded partial-correctness proof (`SingleProcessPartialRunsTo Program.pureMem`)
    to unified `ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) post (liftOom oom) tracePost`. -/
theorem single_to_mt_processPartialRunsTo
    {s0 : Arm64.State} {post : ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsingle : SingleProcessPartialRunsTo Program.pureMem s0 post oom tracePost)
    (hmon : ∀ s ms, Arm64.Steps Program.pureMem s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ProcessPartialRunsTo Program.pureMem (MtState.ofSingle s0) post (liftOom oom) tracePost :=
  single_to_mt_processPartialRunsTo_oom hsingle hmon (fun s _ his h => ⟨s, his, h⟩) hsig0

/-- Lift `SingleProcessPartialRunsTo prog` for any `prog : Program` with `prog.threading = .singleThread`
    to unified `ProcessPartialRunsTo prog (MtState.ofSingle s0)` with arbitrary target `oomMt`. -/
theorem single_to_mt_processPartialRunsTo_prog_oom
    {prog : Program} (hallow : prog.threading = .singleThread)
    {s0 : Arm64.State} {post : ProcessOutcome → Prop}
    {oom : Arm64.State → Prop} {oomMt : MtState → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsingle : SingleProcessPartialRunsTo prog s0 post oom tracePost)
    (hmon : ∀ s ms, Arm64.Steps prog s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hoom : ∀ s ms, IsSingleThreadOf ms s → oom s → oomMt ms) :
    ProcessPartialRunsTo prog (MtState.ofSingle s0) post oomMt tracePost := by
  intro ms' tr hmt_steps
  obtain ⟨s', his', hs'_steps⟩ := mt_to_single_stepsTrace_prog hallow hmt_steps hmon
  refine ⟨trivial, ?_⟩
  rcases (hsingle s' tr hs'_steps).2 with ⟨out, hterm, hpost, htr⟩ | ⟨hoom_st, hoom_s⟩ | ⟨hrun, hprog⟩
  · exact Or.inl ⟨out, (terminatedOutcome_of_isSingle his').mpr hterm, hpost, htr⟩
  · exact Or.inr (Or.inl ⟨(procStatus_of_isSingle his').trans hoom_st, hoom s' ms' his' hoom_s⟩)
  · exact Or.inr (Or.inr ⟨(procStatus_of_isSingle his').trans hrun,
      mtStepU_progress_of_single_prog hallow his' hprog⟩)

/-- Lift `SingleProcessPartialRunsTo prog` for any `prog : Program` with `prog.threading = .singleThread`
    to unified `ProcessPartialRunsTo prog (MtState.ofSingle s0) post (liftOom oom) tracePost`. -/
theorem single_to_mt_processPartialRunsTo_prog
    {prog : Program} (hallow : prog.threading = .singleThread)
    {s0 : Arm64.State} {post : ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (hsingle : SingleProcessPartialRunsTo prog s0 post oom tracePost)
    (hmon : ∀ s ms, Arm64.Steps prog s0 s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ProcessPartialRunsTo prog (MtState.ofSingle s0) post (liftOom oom) tracePost :=
  single_to_mt_processPartialRunsTo_prog_oom hallow hsingle hmon (fun s _ his h => ⟨s, his, h⟩)

/-- Backward projection of `ProcessExitsWithTrace Program.pureMem` to
    `SingleProcessExitsWithTrace Program.pureMem` (preserving exact outcome `out` and trace `tr`). -/
theorem mt_to_single_processExitsWithTrace
    {s0 : Arm64.State} {out : ProcessOutcome} {tr : List Effect}
    (hex : ProcessExitsWithTrace Program.pureMem (MtState.ofSingle s0) out tr)
    (hmon : ∀ s ms, Arm64.Steps Program.pureMem s0 s → IsSingleThreadOf ms s → ExclMonReady ms s)
    (hno_trap : ∀ s s' msg, Arm64.Steps Program.pureMem s0 s →
      s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    SingleProcessExitsWithTrace Program.pureMem s0 out tr := by
  rcases hex with ⟨msf, hsteps, hterm⟩
  obtain ⟨sf, hisf, hs_steps⟩ := mt_to_single_stepsTrace hsteps hmon hno_trap hsig0
  exact ⟨sf, hs_steps, (terminatedOutcome_of_isSingle hisf).mp hterm⟩

/-- Backward projection of `ProcessExitsWithTrace prog` for any `prog` with
    `prog.threading = .singleThread` to `SingleProcessExitsWithTrace prog`. -/
theorem mt_to_single_processExitsWithTrace_prog
    {prog : Program} (hallow : prog.threading = .singleThread)
    {s0 : Arm64.State} {out : ProcessOutcome} {tr : List Effect}
    (hex : ProcessExitsWithTrace prog (MtState.ofSingle s0) out tr)
    (hmon : ∀ s ms, Arm64.Steps prog s0 s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    SingleProcessExitsWithTrace prog s0 out tr := by
  rcases hex with ⟨msf, hsteps, hterm⟩
  obtain ⟨sf, hisf, hs_steps⟩ := mt_to_single_stepsTrace_prog hallow hsteps hmon
  exact ⟨sf, hs_steps, (terminatedOutcome_of_isSingle hisf).mp hterm⟩

/-- Whole-binary total-correctness lifting (`SingleElfRunsTo → ElfRunsTo`). -/
theorem single_to_mt_elfRunsTo
    {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → Arm64.State → Prop}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (helf : SingleElfRunsTo elfBytes pre post oom Program.pureMem tracePost cpuPre)
    (hmon : ∀ cpu inputs s0 s ms, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      (∃ img, ElfImage.parse elfBytes = .ok img ∧ img.loadState inputs cpu = .ok s0) →
      Arm64.Steps Program.pureMem s0 s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfRunsTo elfBytes pre post (fun inputs => liftOom (oom inputs)) Program.pureMem tracePost cpuPre := by
  rcases helf with ⟨img, hparse, hrun⟩
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  rcases hrun cpu hcpu inputs hpre hauxv with ⟨s0, hload, hproc⟩
  exact ⟨s0, hload, single_to_mt_processRunsTo hproc (fun s ms hs his =>
    hmon cpu inputs s0 s ms hcpu hpre hauxv ⟨img, hparse, hload⟩ hs his) (loadState_singleSigInv hload)⟩

/-- Whole-binary total-correctness lifting for any `prog : Program` with `prog.threading = .singleThread`. -/
theorem single_to_mt_elfRunsTo_prog
    {prog : Program} (hallow : prog.threading = .singleThread)
    {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → Arm64.State → Prop}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (helf : SingleElfRunsTo elfBytes pre post oom prog tracePost cpuPre)
    (hmon : ∀ cpu inputs s0 s ms, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      (∃ img, ElfImage.parse elfBytes = .ok img ∧ img.loadState inputs cpu = .ok s0) →
      Arm64.Steps prog s0 s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfRunsTo elfBytes pre post (fun inputs => liftOom (oom inputs)) prog tracePost cpuPre := by
  rcases helf with ⟨img, hparse, hrun⟩
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  rcases hrun cpu hcpu inputs hpre hauxv with ⟨s0, hload, hproc⟩
  exact ⟨s0, hload, single_to_mt_processRunsTo_prog hallow hproc (fun s ms hs his =>
    hmon cpu inputs s0 s ms hcpu hpre hauxv ⟨img, hparse, hload⟩ hs his)⟩

/-- Whole-binary partial-correctness lifting (`SingleElfPartialRunsTo → ElfPartialRunsTo`). -/
theorem single_to_mt_elfPartialRunsTo
    {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → Arm64.State → Prop}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (helf : SingleElfPartialRunsTo elfBytes pre post oom Program.pureMem tracePost cpuPre)
    (hmon : ∀ cpu inputs s0 s ms, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      (∃ img, ElfImage.parse elfBytes = .ok img ∧ img.loadState inputs cpu = .ok s0) →
      Arm64.Steps Program.pureMem s0 s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post (fun inputs => liftOom (oom inputs)) Program.pureMem tracePost (cpuPre := cpuPre) := by
  rcases helf with ⟨img, hparse, hrun⟩
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  rcases hrun cpu hcpu inputs hpre hauxv with ⟨s0, hload, hproc⟩
  exact ⟨s0, hload, single_to_mt_processPartialRunsTo hproc (fun s ms hs his =>
    hmon cpu inputs s0 s ms hcpu hpre hauxv ⟨img, hparse, hload⟩ hs his) (loadState_singleSigInv hload)⟩

/-- Whole-binary partial-correctness lifting for any `prog : Program` with `prog.threading = .singleThread`. -/
theorem single_to_mt_elfPartialRunsTo_prog
    {prog : Program} (hallow : prog.threading = .singleThread)
    {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → Arm64.State → Prop}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (helf : SingleElfPartialRunsTo elfBytes pre post oom prog tracePost cpuPre)
    (hmon : ∀ cpu inputs s0 s ms, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      (∃ img, ElfImage.parse elfBytes = .ok img ∧ img.loadState inputs cpu = .ok s0) →
      Arm64.Steps prog s0 s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post (fun inputs => liftOom (oom inputs)) prog tracePost (cpuPre := cpuPre) := by
  rcases helf with ⟨img, hparse, hrun⟩
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  rcases hrun cpu hcpu inputs hpre hauxv with ⟨s0, hload, hproc⟩
  exact ⟨s0, hload, single_to_mt_processPartialRunsTo_prog hallow hproc (fun s ms hs his =>
    hmon cpu inputs s0 s ms hcpu hpre hauxv ⟨img, hparse, hload⟩ hs his)⟩

/-! ## 5. Unconditional Monitored Lifting (`arm64ExclMonReady` / `arm64ExclMonNext`) -/

/-- Monitored single-threaded demonic reachability accumulating the emitted `Effect` trace prefix
    `tr` and tracking the local exclusive monitor occupancy bit `mon : Bool` (`ts.exclMon.isSome`):
    each running step proves `arm64ExclMonReady prog s mon` and advances `mon` via
    `arm64ExclMonNext prog s s' mon`. -/
inductive MonStepReachesTrace (prog : Program) (done : Bool → Arm64.State → List Effect → Prop) :
    Bool → Arm64.State → List Effect → Prop where
  | here {mon : Bool} {s : Arm64.State} {tr : List Effect} (hdone : done mon s tr) :
      MonStepReachesTrace prog done mon s tr
  | step {mon : Bool} {s : Arm64.State} {tr : List Effect}
      (hrun : s.status = .Running)
      (hready : arm64ExclMonReady prog s mon)
      (hprog : ∃ s', Arm64.Step prog s s')
      (hnext : ∀ s', Arm64.Step prog s s' →
        MonStepReachesTrace prog done (arm64ExclMonNext prog s s' mon) s'
          (tr ++ stepEffects prog s s')) :
      MonStepReachesTrace prog done mon s tr

/-- Upgrade an `Arm64.StepReachesTrace` with a monitored step-invariant `Inv` into
    `MonStepReachesTrace`. -/
theorem monStepReachesTrace_of_stepReachesTrace_inv {prog : Program}
    {done : Arm64.State → List Effect → Prop}
    {Inv : Bool → Arm64.State → List Effect → Prop}
    {mon0 : Bool} {s0 : Arm64.State} {tr0 : List Effect}
    (hreach : Arm64.StepReachesTrace prog done s0 tr0)
    (hinv0 : Inv mon0 s0 tr0)
    (hready : ∀ mon s tr, s.status = .Running → Inv mon s tr → arm64ExclMonReady prog s mon)
    (hstep : ∀ mon s s' tr, Inv mon s tr → Arm64.Step prog s s' →
      Inv (arm64ExclMonNext prog s s' mon) s' (tr ++ stepEffects prog s s')) :
    MonStepReachesTrace prog (fun mon s tr => done s tr ∧ Inv mon s tr) mon0 s0 tr0 := by
  induction hreach generalizing mon0 with
  | here hd => exact MonStepReachesTrace.here ⟨hd, hinv0⟩
  | step hrun hprog _ ih =>
    exact MonStepReachesTrace.step hrun (hready _ _ _ hrun hinv0) hprog fun s' hs' =>
      ih s' hs' (hstep _ _ _ _ hinv0 hs')

/-- Forget the tracked monitor bit `mon` from `MonStepReachesTrace` to recover
    `Arm64.StepReachesTrace`. -/
theorem stepReachesTrace_of_monStepReachesTrace {prog : Program}
    {done : Bool → Arm64.State → List Effect → Prop}
    {mon0 : Bool} {s0 : Arm64.State} {tr0 : List Effect}
    (h : MonStepReachesTrace prog done mon0 s0 tr0) :
    Arm64.StepReachesTrace prog (fun s tr => ∃ mon, done mon s tr) s0 tr0 := by
  induction h with
  | here hd => exact Arm64.StepReachesTrace.here ⟨_, hd⟩
  | step hrun _ hprog _ ih => exact Arm64.StepReachesTrace.step hrun hprog ih

private theorem mon_to_mt_stepReachesTrace_gen {prog : Program}
    {SInv : Arm64.State → Prop}
    {mon0 : Bool} {s0 : Arm64.State} {ms0 : MtState} {tr0 : List Effect}
    {doneSingle : Bool → Arm64.State → List Effect → Prop}
    {doneMt : MtState → List Effect → Prop}
    (his0 : IsSingleThreadMonOf ms0 s0 mon0)
    (hsinv0 : SInv s0)
    (hmon : MonStepReachesTrace prog doneSingle mon0 s0 tr0)
    (hprog_lift : ∀ {ms s}, IsSingleThreadOf ms s → (∃ s', Arm64.Step prog s s') →
      ∃ tid ms', MtStep prog ms tid ms')
    (hsim : ∀ {mon s ms ms' tid tr}, IsSingleThreadMonOf ms s mon → SInv s → arm64ExclMonReady prog s mon →
      (∀ s', Arm64.Step prog s s' → MonStepReachesTrace prog doneSingle (arm64ExclMonNext prog s s' mon) s'
        (tr ++ stepEffects prog s s')) →
      MtStep prog ms tid ms' →
      tid = mainTid ∧ ∃ s', Arm64.Step prog s s' ∧
        IsSingleThreadMonOf ms' s' (arm64ExclMonNext prog s s' mon) ∧ SInv s')
    (heff : ∀ {mon ms ms' s s'}, IsSingleThreadMonOf ms s mon → IsSingleThreadOf ms' s' →
      arm64ExclMonReady prog s mon → SInv s →
      mtStepEffects prog ms mainTid ms' = stepEffects prog s s')
    (hdone : ∀ mon s ms tr, IsSingleThreadMonOf ms s mon → doneSingle mon s tr → doneMt ms tr) :
    MtStepReachesTrace prog doneMt ms0 tr0 := by
  induction hmon generalizing ms0 with
  | here hd => exact MtStepReachesTrace.here (hdone _ _ _ _ his0 hd)
  | @step monCur sCur trCur hrun hready hprog hnext ih =>
    refine MtStepReachesTrace.step ((procStatus_of_isSingle his0.1).trans hrun)
      (hprog_lift his0.1 hprog) fun tid ms' hmt_step => ?_
    obtain ⟨htid, s', hs'_step, his', hsinv'⟩ := hsim his0 hsinv0 hready hnext hmt_step
    subst htid; rw [heff his0 his'.1 hready hsinv0]
    exact ih s' hs'_step his' hsinv'

/-- Lift `MonStepReachesTrace Program.pureMem` from any `IsSingleThreadMonOf ms0 s0 mon0` to
    `MtStepReachesTrace Program.pureMem` with zero external `ExclMonReady` side-condition. -/
theorem mon_to_mt_stepReachesTrace_of_isSingle_pureMem
    {mon0 : Bool} {s0 : Arm64.State} {ms0 : MtState} {tr0 : List Effect}
    {doneSingle : Bool → Arm64.State → List Effect → Prop}
    {doneMt : MtState → List Effect → Prop}
    (his0 : IsSingleThreadMonOf ms0 s0 mon0)
    (hmon : MonStepReachesTrace Program.pureMem doneSingle mon0 s0 tr0)
    (hno_ex : ∀ mon s tr msg, s.status = .Exception msg → ¬ doneSingle mon s tr)
    (hdone : ∀ mon s ms tr, IsSingleThreadMonOf ms s mon → doneSingle mon s tr → doneMt ms tr)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    MtStepReachesTrace Program.pureMem doneMt ms0 tr0 :=
  mon_to_mt_stepReachesTrace_gen (SInv := SingleSigInv) his0 hsig0 hmon mtStep_progress_of_single
    (fun his hsig hready hnext hmt => by
      obtain ⟨htid, s', hs', his'⟩ := mt_to_single_step_mon_pureMem his hready (fun s' msg hex htrap => by
        cases hnext s' htrap with
        | here hd => exact hno_ex _ s' _ msg hex hd
        | step hrun' _ _ _ => rw [hex] at hrun'; cases hrun') hmt hsig
      exact ⟨htid, s', hs', his', step_pureMem_singleSigInv hs' hsig⟩)
    (fun his his' hready hsig => single_to_mt_stepEffects_mon his his' hready (fun _ => hsig)) hdone

/-- Unconditional lifting of `MonStepReachesTrace Program.pureMem` from `MtState.ofSingle s0`
    (`mon0 = false`) with zero `ExclMonReady` side-condition. -/
theorem mon_to_mt_stepReachesTrace_pureMem
    {s0 : Arm64.State} {tr0 : List Effect}
    {doneSingle : Bool → Arm64.State → List Effect → Prop}
    {doneMt : MtState → List Effect → Prop}
    (hmon : MonStepReachesTrace Program.pureMem doneSingle false s0 tr0)
    (hno_ex : ∀ mon s tr msg, s.status = .Exception msg → ¬ doneSingle mon s tr)
    (hdone : ∀ mon s ms tr, IsSingleThreadMonOf ms s mon → doneSingle mon s tr → doneMt ms tr)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    MtStepReachesTrace Program.pureMem doneMt (MtState.ofSingle s0) tr0 :=
  mon_to_mt_stepReachesTrace_of_isSingle_pureMem (isSingleThreadMonOf_ofSingle s0) hmon hno_ex hdone hsig0

/-- Lift `MonStepReachesTrace prog` for any `prog` with `prog.threading = .singleThread` from any
    `IsSingleThreadMonOf ms0 s0 mon0` with zero external `ExclMonReady` side-condition. -/
theorem mon_to_mt_stepReachesTrace_of_isSingle_prog
    {prog : Program} (hallow : prog.threading = .singleThread)
    {mon0 : Bool} {s0 : Arm64.State} {ms0 : MtState} {tr0 : List Effect}
    {doneSingle : Bool → Arm64.State → List Effect → Prop}
    {doneMt : MtState → List Effect → Prop}
    (his0 : IsSingleThreadMonOf ms0 s0 mon0)
    (hmon : MonStepReachesTrace prog doneSingle mon0 s0 tr0)
    (hdone : ∀ mon s ms tr, IsSingleThreadMonOf ms s mon → doneSingle mon s tr → doneMt ms tr) :
    MtStepReachesTrace prog doneMt ms0 tr0 :=
  mon_to_mt_stepReachesTrace_gen (SInv := fun _ => True) his0 trivial hmon
    (mtStep_progress_of_single_prog hallow)
    (fun his _ hready _ hmt => by
      obtain ⟨htid, s', hs', his'⟩ := mt_to_single_step_mon_prog hallow his hready hmt
      exact ⟨htid, s', hs', his', trivial⟩)
    (fun his his' _ _ => single_to_mt_stepEffects_prog hallow his.1 his') hdone

/-- Unconditional lifting of `MonStepReachesTrace prog` (`prog.threading = .singleThread`) from
    `MtState.ofSingle s0` (`mon0 = false`) with zero `ExclMonReady` side-condition. -/
theorem mon_to_mt_stepReachesTrace_prog
    {prog : Program} (hallow : prog.threading = .singleThread)
    {s0 : Arm64.State} {tr0 : List Effect}
    {doneSingle : Bool → Arm64.State → List Effect → Prop}
    {doneMt : MtState → List Effect → Prop}
    (hmon : MonStepReachesTrace prog doneSingle false s0 tr0)
    (hdone : ∀ mon s ms tr, IsSingleThreadMonOf ms s mon → doneSingle mon s tr → doneMt ms tr) :
    MtStepReachesTrace prog doneMt (MtState.ofSingle s0) tr0 :=
  mon_to_mt_stepReachesTrace_of_isSingle_prog hallow (isSingleThreadMonOf_ofSingle s0) hmon hdone

private theorem single_status_running_of_mtStep {prog : Program} {ms ms' : MtState}
    {s : Arm64.State} {tid : Tid}
    (his : IsSingleThreadOf ms s) (hstep : MtStep prog ms tid ms') :
    s.status = .Running := by
  rcases his with ⟨ts, hmain, honly, _, hproj, _, _⟩
  have htid := mtStep_tid_eq_main honly hstep; subst htid
  cases hstep with
  | exec _ htid hrun _ _ _ _ | exec_svc _ htid hrun _ _ _ _ | exec_svc_movprfx _ htid hrun _ _ _
  | halt_unmapped _ htid hrun _ _ _ | deliver_sig _ _ htid hrun _ _ _ _
  | exec_rt_sigreturn_trampoline _ _ htid hrun _ _ _ _ | futex_signal_wake _ _ htid hrun _ _ _
  | futex_spurious_wake _ htid hrun _ _ _ | futex_deadlock_stutter _ htid hrun _ _ _ =>
    rw [hmain] at htid; cases htid; rw [← hproj]; exact hrun

private theorem mon_to_mt_stepsTrace_inv_aux {prog : Program}
    {Inv : Bool → Arm64.State → List Effect → Prop}
    {SInv : Arm64.State → Prop}
    {mon0 : Bool} {s0 : Arm64.State} {ms0 msf : MtState} {tr0 tr : List Effect}
    (his0 : IsSingleThreadMonOf ms0 s0 mon0)
    (hinv0 : Inv mon0 s0 tr0)
    (hsinv0 : SInv s0)
    (hready : ∀ mon s tr, s.status = .Running → Inv mon s tr →
      arm64ExclMonReady prog s mon)
    (hsim : ∀ {mon s ms ms' tid tr}, IsSingleThreadMonOf ms s mon → Inv mon s tr → SInv s →
      MtStep prog ms tid ms' →
      tid = mainTid ∧ ∃ s', Arm64.Step prog s s' ∧
        IsSingleThreadMonOf ms' s' (arm64ExclMonNext prog s s' mon) ∧ SInv s')
    (heff : ∀ {mon ms ms' s s'}, IsSingleThreadMonOf ms s mon → IsSingleThreadOf ms' s' →
      arm64ExclMonReady prog s mon → SInv s →
      mtStepEffects prog ms mainTid ms' = stepEffects prog s s')
    (hinv_step : ∀ mon s s' tr, Inv mon s tr → Arm64.Step prog s s' →
      Inv (arm64ExclMonNext prog s s' mon) s' (tr ++ stepEffects prog s s'))
    (hsteps : MtStepsTrace prog ms0 msf tr) :
    ∃ sf monf, IsSingleThreadMonOf msf sf monf ∧
      Arm64.StepsTrace prog s0 sf tr ∧ Inv monf sf (tr0 ++ tr) := by
  induction hsteps generalizing mon0 s0 tr0 with
  | refl _ => exact ⟨s0, mon0, his0, Arm64.StepsTrace.refl s0, by simpa using hinv0⟩
  | step h1 h2 ih =>
    have hready0 : arm64ExclMonReady prog s0 mon0 :=
      hready mon0 s0 tr0 (single_status_running_of_mtStep his0.1 h1) hinv0
    obtain ⟨htid, s1, hs1, his1, hsinv1⟩ := hsim his0 hinv0 hsinv0 h1
    subst htid
    obtain ⟨sf, monf, hisf, hrest, hinvf⟩ := ih his1 (hinv_step mon0 s0 s1 tr0 hinv0 hs1) hsinv1
    refine ⟨sf, monf, hisf, ?_, ?_⟩
    · rw [heff his0 his1.1 hready0 hsinv0]; exact Arm64.StepsTrace.step hs1 hrest
    · rw [heff his0 his1.1 hready0 hsinv0, ← List.append_assoc]; exact hinvf

/-- General monitored backward multi-step trace simulation for `Program.pureMem`: given an
    invariant `Inv mon s tr` implying `arm64ExclMonReady` (when running) and trap-freedom, and
    preserved across `Arm64.Step` via `arm64ExclMonNext`, every `MtStepsTrace` from
    `IsSingleThreadMonOf ms0 s0 mon0` matches an `Arm64.StepsTrace` preserving `Inv` with zero
    external `ExclMonReady` hypothesis. -/
theorem mon_to_mt_stepsTrace_inv_pureMem
    {Inv : Bool → Arm64.State → List Effect → Prop}
    {mon0 : Bool} {s0 : Arm64.State} {ms0 msf : MtState} {tr : List Effect}
    (his0 : IsSingleThreadMonOf ms0 s0 mon0)
    (hinv0 : Inv mon0 s0 [])
    (hready : ∀ mon s tr, s.status = .Running → Inv mon s tr →
      arm64ExclMonReady Program.pureMem s mon)
    (hno_trap : ∀ mon s s' tr msg, Inv mon s tr →
      s'.status = .Exception msg → ¬ Arm64.Step Program.pureMem s s')
    (hinv_step : ∀ mon s s' tr, Inv mon s tr → Arm64.Step Program.pureMem s s' →
      Inv (arm64ExclMonNext Program.pureMem s s' mon) s'
        (tr ++ stepEffects Program.pureMem s s'))
    (hsteps : MtStepsTrace Program.pureMem ms0 msf tr)
    (hsig0 : SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    ∃ sf monf, IsSingleThreadMonOf msf sf monf ∧
      Arm64.StepsTrace Program.pureMem s0 sf tr ∧ Inv monf sf tr :=
  mon_to_mt_stepsTrace_inv_aux (SInv := SingleSigInv) his0 hinv0 hsig0 hready
    (fun his hinv hsig hmt => by
      obtain ⟨htid, s', hs', his'⟩ :=
        mt_to_single_step_mon_pureMem his (hready _ _ _ (single_status_running_of_mtStep his.1 hmt) hinv)
          (fun s' msg hex => hno_trap _ _ s' _ msg hinv hex) hmt hsig
      exact ⟨htid, s', hs', his', step_pureMem_singleSigInv hs' hsig⟩)
    (fun his his' hready hsig => single_to_mt_stepEffects_mon his his' hready (fun _ => hsig))
    hinv_step hsteps

/-- General monitored backward multi-step trace simulation for any `prog : Program` with
    `prog.threading = .singleThread` (no trap side-condition required). -/
theorem mon_to_mt_stepsTrace_inv_prog
    {prog : Program} (hallow : prog.threading = .singleThread)
    {Inv : Bool → Arm64.State → List Effect → Prop}
    {mon0 : Bool} {s0 : Arm64.State} {ms0 msf : MtState} {tr : List Effect}
    (his0 : IsSingleThreadMonOf ms0 s0 mon0)
    (hinv0 : Inv mon0 s0 [])
    (hready : ∀ mon s tr, s.status = .Running → Inv mon s tr →
      arm64ExclMonReady prog s mon)
    (hinv_step : ∀ mon s s' tr, Inv mon s tr → Arm64.Step prog s s' →
      Inv (arm64ExclMonNext prog s s' mon) s' (tr ++ stepEffects prog s s'))
    (hsteps : MtStepsTrace prog ms0 msf tr) :
    ∃ sf monf, IsSingleThreadMonOf msf sf monf ∧
      Arm64.StepsTrace prog s0 sf tr ∧ Inv monf sf tr :=
  mon_to_mt_stepsTrace_inv_aux (SInv := fun _ => True) his0 hinv0 trivial hready
    (fun his hinv _ hmt => by
      obtain ⟨htid, s', hs', his'⟩ :=
        mt_to_single_step_mon_prog hallow his (hready _ _ _ (single_status_running_of_mtStep his.1 hmt) hinv) hmt
      exact ⟨htid, s', hs', his', trivial⟩)
    (fun his his' _ _ => single_to_mt_stepEffects_prog hallow his.1 his')
    hinv_step hsteps

end Arm64.Process
