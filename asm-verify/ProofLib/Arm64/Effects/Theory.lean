/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.Effects.TheoryCore
public import ProofLib.Arm64.Process.MtPhysMem
public import Arm64.Trusted.Process

/-!
# Algebraic Theory of AArch64 Execution Effect Traces (`ProofLib.Effects.Theory`)

- **Layer / Role**: Untrusted effect-trace theory (`ProofLib:Effects`, importing only
  `ProofLib.Effects.TheoryCore` and `Arm64.Trusted.Process` — zero separation-logic or `Iris`
  dependency).
- **Purpose**: AArch64 specializations of `ProofLib.Effects.TheoryCore` over
  `Arm64.Trusted.{Linux,Process}.Effects`:
  1. `StepsTrace` erasure/existence/transitivity, `MachineTraceLaws arm64Machine`,
     `ProcessTerminatedOutcome` uniqueness, `processExitsWith_iff_exists_trace`,
     `processRunsTo_mono`, `processRunsTo_exitsWithTrace_spec`, and `processRunsTo_exitsWith_spec`.
  2. AArch64 aliases (`CtRealizedObs`, `RealizesEffect`, `RealizesTrace`,
     `ctTraceEquiv_iff_demonic_realizations`) alongside polymorphic `ctTrace?`, `syscallTrace`,
     and `memAccessBytes` laws from `ProofLib.Effects.TheoryCore`.
  3. AArch64 instruction-level effect classification (`isCtPureNoEff`, `isZeroMemNoSvc`)
     giving one-line discharge of `instEffects`, `ctTrace?`, `syscallTrace`, and `memAccessBytes`
     on pure/branching/SIMD/crypto instructions.
  4. Whole-binary reduction theorems (`elfSyscallEquiv_of_runsTo`, `loadState_public_eq`)
     turning single-run `ProcessRunsTo` proofs into relational `ElfSyscallEquiv` theorems.
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open Arm64 Arm64.Process

/-! ## 1. `StepsTrace` & `ProcessRunsTo` Foundations -/

/-- Only `.Running` states can take a `Step`. -/
theorem step_status_running {prog : Program} {s s' : State}
    (h : Step prog s s') : s.status = .Running := by
  cases h <;> assumption

/-- Trace erasure: any `StepsTrace` derivation projects to `Arm64.Steps`. -/
theorem stepsTrace_to_steps {prog : Program} {s1 s2 : State} {tr : List Effect}
    (h : StepsTrace prog s1 s2 tr) : Steps prog s1 s2 := by
  induction h with
  | refl s => exact .refl s
  | step h1 _ ih => exact .step h1 ih

/-- Trace existence: any `Arm64.Steps` derivation lifts to some `StepsTrace`. -/
theorem steps_to_stepsTrace {prog : Program} {s1 s2 : State}
    (h : Steps prog s1 s2) : ∃ tr, StepsTrace prog s1 s2 tr := by
  induction h with
  | refl s => exact ⟨[], .refl s⟩
  | step h1 _ ih =>
    obtain ⟨tr, htr⟩ := ih
    exact ⟨_, .step h1 htr⟩

/-- Transitivity of `StepsTrace`, concatenating effect traces. -/
theorem stepsTrace_trans {prog : Program} {s1 s2 s3 : State} {tr1 tr2 : List Effect}
    (h1 : StepsTrace prog s1 s2 tr1) (h2 : StepsTrace prog s2 s3 tr2) :
    StepsTrace prog s1 s3 (tr1 ++ tr2) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    rw [List.append_assoc]
    exact .step hs (ih h2)

/-- A single `Step` lifts to a one-step `StepsTrace`. -/
theorem stepsTrace_single {prog : Program} {s1 s2 : State} (h : Step prog s1 s2) :
    StepsTrace prog s1 s2 (stepEffects prog s1 s2) := by
  simpa using StepsTrace.step h (.refl s2)

/-- Any `StepsTrace` starting from a non-`.Running` state is reflexive with an empty trace. -/
theorem stepsTrace_of_not_running {prog : Program} {s s' : State} {tr : List Effect}
    (h : StepsTrace prog s s' tr) (hnr : s.status ≠ .Running) :
    s' = s ∧ tr = [] := by
  cases h with
  | refl _ => exact ⟨rfl, rfl⟩
  | step h1 _ => exact absurd (step_status_running h1) hnr

/-- A terminated state (`ProcessTerminatedOutcome`) is not `.Running`. -/
theorem terminated_not_running {sf : MtState} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome sf out) : sf.procStatus ≠ .Running :=
  terminated_not_running_for h

/-- `ProcessTerminatedOutcome` uniquely determines `out`. -/
theorem terminated_outcome_unique {sf : MtState} {out1 out2 : ProcessOutcome}
    (h1 : ProcessTerminatedOutcome sf out1) (h2 : ProcessTerminatedOutcome sf out2) :
    out1 = out2 :=
  terminated_outcome_unique_for h1 h2

/-- Monotonicity of `StepReachesTrace` in its terminal predicate. -/
theorem stepReachesTrace_mono {prog : Program} {done1 done2 : State → List Effect → Prop}
    {s : State} {tr : List Effect}
    (h : StepReachesTrace prog done1 s tr)
    (himp : ∀ sf trf, done1 sf trf → done2 sf trf) :
    StepReachesTrace prog done2 s tr := by
  induction h with
  | here hdone => exact .here (himp _ _ hdone)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Unified `MachineTraceLaws` instance for `arm64Machine` (re-exported from `MtPhysMem`). -/
abbrev instMachineTraceLawsArm64 : MachineTraceLaws arm64Machine :=
  Arm64.Process.instMachineTraceLawsArm64Mt

/-- Monotonicity of `ProcessRunsTo` in its outcome, OOM, and trace postconditions. -/
theorem processRunsTo_mono {prog : Program} {s0 : MtState}
    {post1 post2 : ProcessOutcome → Prop}
    {oom1 oom2 : MtState → Prop}
    {tracePost1 tracePost2 : ProcessOutcome → List Effect → Prop}
    (h : ProcessRunsTo prog s0 post1 oom1 tracePost1)
    (hpost : ∀ out, post1 out → post2 out)
    (hoom : ∀ s, oom1 s → oom2 s)
    (htr : ∀ out tr, post1 out → tracePost1 out tr → tracePost2 out tr) :
    ProcessRunsTo prog s0 post2 oom2 tracePost2 :=
  processRunsTo_mono_for h hpost hoom htr

/-- `ProcessExitsWith` is equivalent to `∃ tr, ProcessExitsWithTrace`. -/
theorem processExitsWith_iff_exists_trace {prog : Program} {s0 : MtState} {out : ProcessOutcome} :
    ProcessExitsWith prog s0 out ↔ ∃ tr, ProcessExitsWithTrace prog s0 out tr :=
  processExitsWith_iff_exists_trace_for (M := arm64Machine)

/-- Every exiting trace `(out, tr)` of a process satisfying
    `ProcessRunsTo prog s0 post (fun _ => False) tracePost` satisfies `post out ∧ tracePost out tr`. -/
theorem processRunsTo_exitsWithTrace_spec {prog : Program} {s0 : MtState}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {out : ProcessOutcome} {tr : List Effect}
    (hrun : ProcessRunsTo prog s0 post (fun _ => False) tracePost)
    (hex : ProcessExitsWithTrace prog s0 out tr) :
    post out ∧ tracePost out tr :=
  processRunsTo_exitsWithTrace_spec_for hrun hex

/-- Every exiting outcome `out` of a process satisfying
    `ProcessRunsTo prog s0 post (fun _ => False) tracePost` satisfies `post out`. -/
theorem processRunsTo_exitsWith_spec {prog : Program} {s0 : MtState}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {out : ProcessOutcome}
    (hrun : ProcessRunsTo prog s0 post (fun _ => False) tracePost)
    (hex : ProcessExitsWith prog s0 out) :
    post out :=
  processRunsTo_exitsWith_spec_for (M := arm64Machine) hrun hex

/-! ## 2. AArch64 Demonic Realization Aliases -/

/-- Concrete hardware observation realizing one AArch64 `Effect` under demonic
    under-specification. -/
abbrev CtRealizedObs := CtRealizedObsFor RegWidth

/-- Relational realization of one AArch64 `Effect`. -/
abbrev RealizesEffect (e : Effect) (o : CtRealizedObs) : Prop :=
  RealizesEffectFor e o

/-- Pointwise AArch64 trace realization under demonic under-specified leakage. -/
abbrev RealizesTrace (tr : List Effect) (os : List CtRealizedObs) : Prop :=
  RealizesTraceFor tr os

/-- **Soundness equivalence**: the PER `ctTraceEquiv tr₁ tr₂` is logically equivalent to
    requiring equality across *all* demonic hardware realizations of `.varTime` execution. -/
theorem ctTraceEquiv_iff_demonic_realizations (tr₁ tr₂ : List Effect) :
    ctTraceEquiv tr₁ tr₂ ↔
      ∀ o₁ o₂, RealizesTrace tr₁ o₁ → RealizesTrace tr₂ o₂ → o₁ = o₂ :=
  ctTraceEquiv_iff_demonic_realizations_for tr₁ tr₂

/-! ## 3. Instruction-Level Effect Classification -/

/-- Decidable predicate characterizing instructions whose `instEffectsBase` is `[]` AND which are
    covered by Armv8.4-A `FEAT_DIT` (`isDitCovered inst = true`): no memory accesses, no syscalls,
    no variable-latency division or floating-point operations, and no non-DIT integer/SIMD ops.
    Under `PSTATE.DIT = 1`, these instructions emit only `[.pc pc]`. -/
@[expose] def isCtPureNoEff (inst : Instr) : Bool :=
  isDitCovered inst &&
  match inst with
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .br .. | .blr .. | .ret ..
  | .nop | .hint .. | .barrier ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .dataProc1 ..
  | .dataProc3 ..
  | .simdImmShift .. | .simdInsDup .. | .simdThreeSame .. | .simdTwoRegMisc ..
  | .simdAcrossLanes .. | .simdPermute .. | .simdExt .. | .simdTbl ..
  | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar ..
  | .simdThreeDiff .. => true
  | .simdPmull _ is64 .. => !is64
  | .dataProc2 _ .LSLV _ _ _ | .dataProc2 _ .LSRV _ _ _
  | .dataProc2 _ .ASRV _ _ _ | .dataProc2 _ .RORV _ _ _ => true
  | _ => false

/-- Extended `isCtPureNoEff` predicate that additionally includes optional-ISA pure instructions
    (`CRC32`, 64-bit `PMULL`/`PMULL2`, `FEAT_AES`, `FEAT_SHA1`/`FEAT_SHA256`/`FEAT_SHA512`/
    `FEAT_SHA3`, `FEAT_RDM`/`FEAT_DotProd` DIT-safe `simdElem`, and DIT-safe `simdScalar`).
    Under `PSTATE.DIT = 1` AND `instrSupportedBy s.cpu inst = true`, these emit only `[.pc pc]`. -/
@[expose] def isCtPureNoEffCpu (inst : Instr) : Bool :=
  isDitCovered inst &&
  match inst with
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .br .. | .blr .. | .ret ..
  | .nop | .hint .. | .barrier ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .dataProc1 ..
  | .dataProc3 .. | .crc32 ..
  | .simdImmShift .. | .simdInsDup .. | .simdThreeSame .. | .simdTwoRegMisc ..
  | .simdAcrossLanes .. | .simdPermute .. | .simdExt .. | .simdTbl ..
  | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar ..
  | .simdThreeDiff .. | .simdPmull ..
  | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg .. | .cryptoSha512Reg2 ..
  | .cryptoSha512Reg3 .. | .cryptoSha3FourReg .. | .cryptoXar ..
  | .simdElem .. | .simdScalar .. => true
  | .dataProc2 _ .LSLV _ _ _ | .dataProc2 _ .LSRV _ _ _
  | .dataProc2 _ .ASRV _ _ _ | .dataProc2 _ .RORV _ _ _ => true
  | _ => false

/-- Decidable predicate characterizing non-`SVC`, zero-memory-byte instructions (includes all
    `isCtPureNoEff` instructions as well as `MRS`/`MSR`, integer division, non-DIT SIMD ops, and
    floating-point ops). Regardless of `PSTATE.DIT`, these emit `memAccessBytes = 0` and
    `syscallTrace = []`. -/
@[expose] def isZeroMemNoSvc (inst : Instr) : Bool :=
  match inst with
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .nop | .hint .. | .barrier .. | .sysReg .. | .msrDitImm .. | .udf ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect .. | .dataProc1 ..
  | .dataProc2 .. | .dataProc3 .. | .crc32 ..
  | .simdImmShift .. | .simdInsDup .. | .simdThreeSame .. | .simdTwoRegMisc ..
  | .simdAcrossLanes .. | .simdPermute .. | .simdExt .. | .simdTbl ..
  | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar .. | .simdPmull ..
  | .simdThreeDiff .. | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg ..
  | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. | .cryptoSha3FourReg .. | .cryptoXar ..
  | .simdElem .. | .simdScalar ..
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpImm ..
  | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. => true
  | _ => false

theorem isZeroMemNoSvc_of_isCtPureNoEff {inst : Instr} (h : isCtPureNoEff inst = true) :
    isZeroMemNoSvc inst = true := by
  unfold isCtPureNoEff at h
  have h2 := (Bool.and_eq_true _ _ ▸ h).2
  cases inst <;> first | rfl | cases h2

theorem isDitCovered_of_isCtPureNoEff {inst : Instr} (h : isCtPureNoEff inst = true) :
    isDitCovered inst = true := by
  unfold isCtPureNoEff at h
  exact (Bool.and_eq_true _ _ ▸ h).1

theorem isCtPureNoEffCpu_of_isCtPureNoEff {inst : Instr} (h : isCtPureNoEff inst = true) :
    isCtPureNoEffCpu inst = true := by
  unfold isCtPureNoEff at h
  have h1 := (Bool.and_eq_true _ _ ▸ h).1
  have h2 := (Bool.and_eq_true _ _ ▸ h).2
  unfold isCtPureNoEffCpu
  rw [h1, Bool.true_and]
  cases inst with
  | dataProc2 _ op _ _ _ => cases op <;> first | rfl | cases h2
  | _ => first | rfl | cases h2

theorem isZeroMemNoSvc_of_isCtPureNoEffCpu {inst : Instr} (h : isCtPureNoEffCpu inst = true) :
    isZeroMemNoSvc inst = true := by
  unfold isCtPureNoEffCpu at h
  have h2 := (Bool.and_eq_true _ _ ▸ h).2
  cases inst <;> first | rfl | cases h2

theorem isDitCovered_of_isCtPureNoEffCpu {inst : Instr} (h : isCtPureNoEffCpu inst = true) :
    isDitCovered inst = true := by
  unfold isCtPureNoEffCpu at h
  exact (Bool.and_eq_true _ _ ▸ h).1

theorem instEffectsBase_eq_nil_of_isCtPureNoEff {s s' : State} {inst : Instr}
    (h : isCtPureNoEff inst = true) :
    instEffectsBase s s' inst = [] := by
  have hdit := isDitCovered_of_isCtPureNoEff h
  unfold isCtPureNoEff at h
  have h2 := (Bool.and_eq_true _ _ ▸ h).2
  cases inst with
  | dataProc2 w op rd rn rm =>
    cases op <;> first | rfl | cases h2
  | simdInsDup q op imm5 imm4 rn rd =>
    change simdInsDupIsValid q op imm5 imm4 = true at hdit
    change (if simdInsDupIsValid q op imm5 imm4 then ([] : List Effect) else [.varTime]) = []
    rw [hdit]; rfl
  | simdPermute q size rm opcode rn rd =>
    change simdPermuteIsValid q size opcode = true at hdit
    change (if simdPermuteIsValid q size opcode then ([] : List Effect) else [.varTime]) = []
    rw [hdit]; rfl
  | simdExt q rm imm4 rn rd =>
    change simdExtIsValid q imm4 = true at hdit
    change (if simdExtIsValid q imm4 then ([] : List Effect) else [.varTime]) = []
    rw [hdit]; rfl
  | simdImmShift q op immh immb opc rn rd =>
    change (simdImmShiftOpTiming q op immh opc == .ditSafe) = true at hdit
    change (if simdImmShiftOpTiming q op immh opc == .varTime then ([.varTime] : List Effect) else []) = []
    cases ht : simdImmShiftOpTiming q op immh opc <;> rw [ht] at hdit <;> first | rfl | cases hdit
  | simdThreeSame q u size rm opc rn rd =>
    change (simdThreeSameOpTiming q u size opc == .ditSafe) = true at hdit
    change (if simdThreeSameOpTiming q u size opc == .varTime then ([.varTime] : List Effect) else []) = []
    cases ht : simdThreeSameOpTiming q u size opc <;> rw [ht] at hdit <;> first | rfl | cases hdit
  | simdTwoRegMisc q u size opc rn rd =>
    change (simdTwoRegMiscOpTiming q u size opc == .ditSafe) = true at hdit
    change (if simdTwoRegMiscOpTiming q u size opc == .varTime then ([.varTime] : List Effect) else []) = []
    cases ht : simdTwoRegMiscOpTiming q u size opc <;> rw [ht] at hdit <;> first | rfl | cases hdit
  | simdAcrossLanes q u size opc rn rd =>
    change (simdAcrossLanesOpTiming q u size opc == .ditSafe) = true at hdit
    change (if simdAcrossLanesOpTiming q u size opc == .varTime then ([.varTime] : List Effect) else []) = []
    cases ht : simdAcrossLanesOpTiming q u size opc <;> rw [ht] at hdit <;> first | rfl | cases hdit
  | simdThreeDiff q u size rm opc rn rd =>
    change (simdThreeDiffOpTiming size opc == .ditSafe) = true at hdit
    change (if simdThreeDiffOpTiming size opc == .varTime then ([.varTime] : List Effect) else []) = []
    cases ht : simdThreeDiffOpTiming size opc <;> rw [ht] at hdit <;> first | rfl | cases hdit
  | hint imm =>
    change isPureNopHint imm = true at hdit
    change (if isPureNopHint imm then ([] : List Effect) else [.varTime]) = []
    rw [hdit]; rfl
  | simdPmull _ is64 _ _ _ =>
    cases is64
    · rfl
    · cases h2
  | _ =>
    first | rfl | cases h2

theorem instEffects_dit_eq_nil_of_isCtPureNoEff {s s' : State} {inst : Instr}
    (hdit : s.dit = true) (h : isCtPureNoEff inst = true) :
    instEffects s s' inst = [] := by
  unfold instEffects
  rw [instEffectsBase_eq_nil_of_isCtPureNoEff h, hdit, isDitCovered_of_isCtPureNoEff h]
  rfl

private theorem memAccessBytes_instEffects_eq_base (s s' : State) (inst : Instr) :
    memAccessBytes (instEffects s s' inst) = memAccessBytes (instEffectsBase s s' inst) := by
  unfold instEffects
  cases (s.dit && isDitCovered inst)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases nonDitDataVals s s' inst (instEffectsBase s s' inst) with
    | nil => rfl
    | cons v vs =>
      rw [memAccessBytes_append]
      simp [memAccessBytes]
  · simp only [↓reduceIte]

private theorem memAccessBytes_ite_varTime_l (b : Bool) :
    memAccessBytes (if b then ([.varTime] : List Effect) else []) = 0 := by cases b <;> rfl

private theorem memAccessBytes_ite_varTime_r (b : Bool) :
    memAccessBytes (if b then ([] : List Effect) else [.varTime]) = 0 := by cases b <;> rfl

theorem memAccessBytes_instEffects_zero_of_isZeroMemNoSvc {s s' : State} {inst : Instr}
    (h : isZeroMemNoSvc inst = true) :
    memAccessBytes (instEffects s s' inst) = 0 := by
  rw [memAccessBytes_instEffects_eq_base]
  cases inst with
  | dataProc2 w op rd rn rm =>
    cases op <;> rfl
  | sysReg isRead sysreg rt =>
    cases isRead
    · simp only [instEffectsBase, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · exact memAccessBytes_ite_varTime_r _
    · simp only [instEffectsBase, ↓reduceIte]
      exact memAccessBytes_ite_varTime_r _
  | hint _ | fmovGprVec _ _ _ _ _ _
  | simdInsDup _ _ _ _ _ _ | simdPermute _ _ _ _ _ _ | simdExt _ _ _ _ _
  | msrDitImm _ | crc32 _ _ _ _ _ | simdPmull _ _ _ _ _ | aes _ _ _
  | cryptoSha512Reg2 _ _ | cryptoSha3FourReg _ _ _ _ _ | cryptoXar _ _ _ _ =>
    exact memAccessBytes_ite_varTime_r _
  | cryptoSha2Reg _ _ _ | cryptoSha3Reg _ _ _ _ =>
    dsimp only [instEffectsBase]
    repeat (first | exact memAccessBytes_ite_varTime_l _ | (split; · rfl))
  | cryptoSha512Reg3 _ _ _ _ =>
    dsimp only [instEffectsBase]
    split <;> exact memAccessBytes_ite_varTime_r _
  | simdImmShift _ _ _ _ _ _ _
  | simdThreeSame _ _ _ _ _ _ _ | simdTwoRegMisc _ _ _ _ _ _
  | simdAcrossLanes _ _ _ _ _ _ | simdThreeDiff _ _ _ _ _ _ _
  | simdElem _ | simdScalar _ =>
    exact memAccessBytes_ite_varTime_l _
  | _ =>
    first | rfl | cases h

private theorem syscallTrace_instEffects_eq_base (s s' : State) (inst : Instr) :
    syscallTrace (instEffects s s' inst) = syscallTrace (instEffectsBase s s' inst) := by
  unfold instEffects
  cases (s.dit && isDitCovered inst)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases nonDitDataVals s s' inst (instEffectsBase s s' inst) with
    | nil => rfl
    | cons v vs =>
      rw [syscallTrace_append]
      simp [syscallTrace]
  · simp only [↓reduceIte]

private theorem syscallTrace_ite_varTime_l (b : Bool) :
    syscallTrace (if b then ([.varTime] : List Effect) else []) = [] := by cases b <;> rfl

private theorem syscallTrace_ite_varTime_r (b : Bool) :
    syscallTrace (if b then ([] : List Effect) else [.varTime]) = [] := by cases b <;> rfl

theorem syscallTrace_instEffects_nil_of_isZeroMemNoSvc {s s' : State} {inst : Instr}
    (h : isZeroMemNoSvc inst = true) :
    syscallTrace (instEffects s s' inst) = [] := by
  rw [syscallTrace_instEffects_eq_base]
  cases inst with
  | dataProc2 w op rd rn rm =>
    cases op <;> rfl
  | sysReg isRead sysreg rt =>
    cases isRead
    · simp only [instEffectsBase, Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · exact syscallTrace_ite_varTime_r _
    · simp only [instEffectsBase, ↓reduceIte]
      exact syscallTrace_ite_varTime_r _
  | hint _ | fmovGprVec _ _ _ _ _ _
  | simdInsDup _ _ _ _ _ _ | simdPermute _ _ _ _ _ _ | simdExt _ _ _ _ _
  | msrDitImm _ | crc32 _ _ _ _ _ | simdPmull _ _ _ _ _ | aes _ _ _
  | cryptoSha512Reg2 _ _ | cryptoSha3FourReg _ _ _ _ _ | cryptoXar _ _ _ _ =>
    exact syscallTrace_ite_varTime_r _
  | cryptoSha2Reg _ _ _ | cryptoSha3Reg _ _ _ _ =>
    dsimp only [instEffectsBase]
    repeat (first | exact syscallTrace_ite_varTime_l _ | (split; · rfl))
  | cryptoSha512Reg3 _ _ _ _ =>
    dsimp only [instEffectsBase]
    split <;> exact syscallTrace_ite_varTime_r _
  | simdImmShift _ _ _ _ _ _ _
  | simdThreeSame _ _ _ _ _ _ _ | simdTwoRegMisc _ _ _ _ _ _
  | simdAcrossLanes _ _ _ _ _ _ | simdThreeDiff _ _ _ _ _ _ _
  | simdElem _ | simdScalar _ =>
    exact syscallTrace_ite_varTime_l _
  | _ =>
    first | rfl | cases h

/-- `UDIV`/`SDIV` under `PSTATE.DIT = 1` emits `[.divOp w isSigned (s.readReg w rn) (s.readReg w rm)]`. -/
theorem instEffects_dit_divOp {s s' : State} {w : RegWidth} {op : DataProc2Op} {rd rn rm : Reg}
    (hdit : s.dit = true)
    (hdiv : op = .UDIV ∨ op = .SDIV) :
    instEffects s s' (.dataProc2 w op rd rn rm) =
      [.divOp w (op == .SDIV) (s.readReg w rn) (s.readReg w rm)] := by
  unfold instEffects
  rw [hdit]
  rcases hdiv with rfl | rfl <;> rfl

/-! ## 4. Whole-Binary Reduction Theorems (`ElfSyscallEquiv` & `loadState`) -/

/-- `buildInitialStack` depends only on `img` and `(argv, envp, execfn, init)` — never on secret
    `stdin`, `files`, or `dirs`. -/
theorem buildInitialStack_eq_of_public {img : ElfImage} {i₁ i₂ : ProcessInputs}
    (hargv : i₁.argv = i₂.argv) (henvp : i₁.envp = i₂.envp)
    (hexecfn : i₁.execfn = i₂.execfn) (hinit : i₁.init = i₂.init) :
    buildInitialStack img i₁ = buildInitialStack img i₂ :=
  buildInitialStackFor_eq_of_public hargv henvp hexecfn hinit

/-- Two `loadState` calls on `ProcessInputs` sharing `(argv, envp, execfn, init)` produce identical
    initial stack pointers `s0₁.sp = s0₂.sp` and identical initial memory `s0₁.mem = s0₂.mem`. -/
theorem loadState_public_eq {img : ElfImage} {i₁ i₂ : ProcessInputs} {s0₁ s0₂ : State}
    (hargv : i₁.argv = i₂.argv) (henvp : i₁.envp = i₂.envp)
    (hexecfn : i₁.execfn = i₂.execfn) (hinit : i₁.init = i₂.init)
    (h1 : img.loadState i₁ = .ok s0₁) (h2 : img.loadState i₂ = .ok s0₂) :
    s0₁.sp = s0₂.sp ∧ s0₁.mem = s0₂.mem ∧ s0₁.regs = s0₂.regs ∧ s0₁.pc = s0₂.pc := by
  have hstk := buildInitialStack_eq_of_public (img := img) hargv henvp hexecfn hinit
  unfold ElfImage.loadState at h1 h2
  dsimp only [bind, Except.bind, Pure.pure, Except.pure] at h1 h2
  split at h1; · cases h1
  split at h1; · cases h1
  split at h1; · cases h1
  split at h2; · cases h2
  split at h2; · cases h2
  split at h2; · cases h2
  cases hbis : buildInitialStack img i₁ with
  | error e => rw [hbis] at h1; cases h1
  | ok p =>
    rcases p with ⟨sp, reg⟩
    rw [hbis] at h1
    rw [← hstk, hbis] at h2
    dsimp only at h1 h2
    have hite : ∀ {α : Type} {c : Bool} {e : String} {x : Except String α} {y : α},
        (if c = true then Except.error e else x) = Except.ok y → x = Except.ok y := by
      intro _ c _ _ _ h; cases c <;> simp_all
    replace h1 := hite (hite h1)
    replace h2 := hite (hite h2)
    injection h1 with hs1
    injection h2 with hs2
    subst hs1; subst hs2
    simp [hargv, henvp, hexecfn, hinit, initialMappedStackBytes]

private theorem arm64_loadState_ok_iff (img : ElfImage) (inputs : ProcessInputs) (ms0 : MtState) :
    arm64Machine.loadState img inputs = .ok ms0 ↔
      ∃ s0, img.loadState inputs = .ok s0 ∧ ms0 = MtState.ofSingle s0 := by
  change (img.loadState inputs).map MtState.ofSingle = .ok ms0 ↔ _
  cases img.loadState inputs with
  | error e => simp [Except.map]
  | ok s0 => simp [Except.map, eq_comm]

/-- Whole-binary observational syscall-trace equivalence reduction: if two binaries both load and
    satisfy `ProcessRunsTo` producing the same logical `syscallTrace` (`syscOf inputs`) and
    identical observable outcomes (`outPost inputs`), then `ElfSyscallEquiv` holds. -/
theorem elfSyscallEquiv_of_runsTo
    {elf₁ elf₂ : List (BitVec 8)} {valid : ProcessInputs → Prop}
    {img₁ img₂ : ElfImage}
    {outPost : ProcessInputs → ProcessOutcome → Prop}
    {syscOf : ProcessInputs → List SyscallEvent}
    {cpuPre : CpuProfile → Prop}
    (hparse₁ : ElfImage.parse elf₁ = .ok img₁)
    (hparse₂ : ElfImage.parse elf₂ = .ok img₂)
    (hload₁ : ∀ cpu, cpuPre cpu → ∀ inputs, valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ s0, img₁.loadState inputs cpu = .ok s0)
    (hload₂ : ∀ cpu, cpuPre cpu → ∀ inputs, valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ s0, img₂.loadState inputs cpu = .ok s0)
    (hrun₁ : ∀ cpu, cpuPre cpu → ∀ inputs s0, valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      img₁.loadState inputs cpu = .ok s0 →
      ProcessRunsTo Program.pureMem (MtState.ofSingle s0) (outPost inputs) (fun _ => False)
        (fun _ tr => syscallTrace tr = syscOf inputs))
    (hrun₂ : ∀ cpu, cpuPre cpu → ∀ inputs s0, valid inputs → cpu.AuxvConsistent inputs.init.auxv →
      img₂.loadState inputs cpu = .ok s0 →
      ProcessRunsTo Program.pureMem (MtState.ofSingle s0) (outPost inputs) (fun _ => False)
        (fun _ tr => syscallTrace tr = syscOf inputs))
    (hobs_eq : ∀ inputs out₁ out₂, valid inputs → outPost inputs out₁ → outPost inputs out₂ →
      out₁.exitCode = out₂.exitCode ∧
      out₁.signal = out₂.signal ∧
      out₁.stdout = out₂.stdout ∧
      out₁.stderr = out₂.stderr ∧
      out₁.fs.entries = out₂.fs.entries) :
    ElfSyscallEquiv elf₁ elf₂ valid Program.pureMem cpuPre := by
  refine ⟨img₁, img₂, hparse₁, hparse₂, fun cpu hcpu inputs hv hauxv => ?_⟩
  obtain ⟨s₁, hs₁⟩ := hload₁ cpu hcpu inputs hv hauxv
  obtain ⟨s₂, hs₂⟩ := hload₂ cpu hcpu inputs hv hauxv
  have hr₁ := hrun₁ cpu hcpu inputs s₁ hv hauxv hs₁
  have hr₂ := hrun₂ cpu hcpu inputs s₂ hv hauxv hs₂
  refine ⟨s₁, s₂, hs₁, hs₂,
    processRunsTo_mono_for hr₁ (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial),
    processRunsTo_mono_for hr₂ (fun _ _ => trivial) (fun _ h => h) (fun _ _ _ _ => trivial),
    fun out₁ tr₁ out₂ tr₂ hex₁ hex₂ => ?_⟩
  obtain ⟨ho₁, hs₁'⟩ := processRunsTo_exitsWithTrace_spec_for hr₁ hex₁
  obtain ⟨ho₂, hs₂'⟩ := processRunsTo_exitsWithTrace_spec_for hr₂ hex₂
  obtain ⟨he, hsig, hout, herr, hfs⟩ := hobs_eq inputs out₁ out₂ hv ho₁ ho₂
  exact ⟨hs₁'.trans hs₂'.symm, he, hsig, hout, herr, hfs⟩

end AtomSep.Effects

end
