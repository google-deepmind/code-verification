/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

/-!
# Whole-Binary Multi-Threaded `MiniThreadRT` Specification (`CaseStudies.MiniThreadRT.Spec.Top`)

- **Role:** `Role::Spec` (trusted top-level specification, 0 theorems, 0 `sorry`; non-vacuity,
  postcondition rejection, and ELF parse checks live in `Testing/Audit.lean`,
  and the sealed top-level runtime Hoare-triple interface is audited in
  `Testing/RuntimeSpecs.lean`).
- **Binaries under verification:**
  10 concurrent freestanding static Linux AArch64 (`ET_EXEC`) C binaries
  (`Implementation/bin/<name>_c.elf`) backed by the minimal C concurrency runtime `MiniThreadRT`
  (`Implementation/mt/mt.{h,c}`: `mt_spawn`, `mt_mutex_t`, `mt_atomic_i64_t`, `mt_atomic_u64_t`,
  `mt_wg_t`, `mt_chan_t`, `mt_cond_t`, `mt_barrier_t`, `mt_once_t`), executed under unmodified
  multi-threaded AArch64 Linux semantics (`Program.pureMem`: `MtStep` + `Syscall.standard`, zero
  external hooks). Each program reads arbitrary `stdin` (capped at 64 KiB), runs a genuine
  multi-threaded workload, and calls `mt_panic(...)` (writing to `stderr` and calling
  `SYS_exit_group(2)`) on any self-check violation.
- **Precondition (`MtPre`, `MtCpuPre`):** standard Linux `execve(2)` validity (`inputs.Valid`) with
  completely unconstrained `stdin`, `argv`, `envp`, `auxv`, and stdio flags, executed on any valid
  AArch64 CPU profile with ARMv8.1 `FEAT_LSE` atomics enabled (`MtCpuPre`: `cpu.Valid ∧
  cpu.lse = true`, required for `CASAL`/`LDADDAL`/`SWPAL` in the runtime synchronization
  primitives).
- **Partial correctness & panic-freedom (`MtPanicFreeStmt`):** `Arm64.Process.ElfPartialRunsTo`
  with `MtPanicFreePost` (`out.exitCode = 0#64 ∧ out.signal = none ∧ out.stderr = []`) and
  `oom := fun _ _ => False`: across every reachable multi-threaded interleaving on every valid
  input, no thread faults, traps, OOMs, or invokes an unmodeled syscall, and every terminating run
  exits cleanly with status `0`, no signal, and empty `stderr`. This statement makes **no
  termination or deadlock-freedom claim**: non-terminating runs (including deadlocked `FUTEX_WAIT`
  stutter, spin-livelock, or `SYS_clone` `-EAGAIN`/`-ENOMEM` retry divergence) satisfy
  `ElfPartialRunsTo` vacuously as long as no reachable state faults or panics.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.MiniThreadRT

open Arm64 Arm64.Process

/-! ## Frozen Freestanding Concurrent AArch64 `ET_EXEC` Binaries -/

/-- Static AArch64 `ET_EXEC` binary for `goroutine_pipe`. -/
noncomputable def goroutinePipeBytes : List (BitVec 8) :=
  file_bytes% "../Implementation/bin/goroutine_pipe_c.elf" sha256 "291dce7d83ce44efacf5c2a8856504dae9fbf9f57a3207140f044290dc08575d"

/-- Static AArch64 `ET_EXEC` binary for `pipeline_reverse`. -/
noncomputable def pipelineReverseBytes : List (BitVec 8) :=
  file_bytes% "../Implementation/bin/pipeline_reverse_c.elf" sha256 "09bb77e272c93479d55f9dcb946b6f6bef1ecdb8279fa081d39cf2e4317b00aa"

/-- Static AArch64 `ET_EXEC` binary for `parallel_count`. -/
noncomputable def parallelCountBytes : List (BitVec 8) :=
  file_bytes% "../Implementation/bin/parallel_count_c.elf" sha256 "9b45ad8ef9e1b694e6ed94789eec0e811105e88f08e07fc4079fb61f78615bfe"

/-- Static AArch64 `ET_EXEC` binary for `fanout_crc32`. -/
noncomputable def fanoutCrc32Bytes : List (BitVec 8) :=
  file_bytes% "../Implementation/bin/fanout_crc32_c.elf" sha256 "d1367258a44d5b66ac7314c1f5d68ee82988027be111ab1e9ac2c35c21261b62"

/-- Static AArch64 `ET_EXEC` binary for `par_mergesort`. -/
noncomputable def parMergesortBytes : List (BitVec 8) :=
  file_bytes% "../Implementation/bin/par_mergesort_c.elf" sha256 "baca4317a38828d5e22854351d2cf04b060eef843a236b7c5e808a076ec74a95"

/-- Static AArch64 `ET_EXEC` binary for `prodcons_queue`. -/
noncomputable def prodconsQueueBytes : List (BitVec 8) :=
  file_bytes% "../Implementation/bin/prodcons_queue_c.elf" sha256 "e0c74e2ec07786b0c30c9ed048ad27b6b84d679026eebedf1b86788f9e003824"

/-- Static AArch64 `ET_EXEC` binary for `mutex_kv`. -/
noncomputable def mutexKvBytes : List (BitVec 8) :=
  file_bytes% "../Implementation/bin/mutex_kv_c.elf" sha256 "bace577abff69e2a06696207fec50f3c1fe04e89c2dc588ebd80bc0abe68c292"

/-- Static AArch64 `ET_EXEC` binary for `lazy_once_crc`. -/
noncomputable def lazyOnceCrcBytes : List (BitVec 8) :=
  file_bytes% "../Implementation/bin/lazy_once_crc_c.elf" sha256 "66eae50af93196e91d5e673ae947e1a483ae8d861464774937aa9602c712a28c"

/-- Static AArch64 `ET_EXEC` binary for `barrier_stencil`. -/
noncomputable def barrierStencilBytes : List (BitVec 8) :=
  file_bytes% "../Implementation/bin/barrier_stencil_c.elf" sha256 "9b7ba80ea97619fcbc6f01f3fb270943d11167e249f7a80fea90683cd9e87706"

/-- Static AArch64 `ET_EXEC` binary for `cas_treiber_stack`. -/
noncomputable def casTreiberStackBytes : List (BitVec 8) :=
  file_bytes% "../Implementation/bin/cas_treiber_stack_c.elf" sha256 "9afccff99d7142af827b8cb85be1ee55170619a2ad367adc1e16426977c6848d"

/-! ## Input Precondition, Postcondition & Panic-Freedom Statements -/

/-- Valid Linux `execve(2)` input precondition (`inputs.Valid`); `stdin`, `argv`, `envp`, `auxv`,
    and stdio flags are completely unconstrained. -/
def MtPre (inputs : ProcessInputs) : Prop :=
  inputs.Valid

/-- Clean panic-free termination postcondition: exit status `0`, no fatal signal, and empty
    `stderr` (ruling out `mt_panic`, traps, and non-zero exits). -/
def MtPanicFreePost (_inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  out.exitCode = 0#64 ∧ out.signal = none ∧ out.stderr = []

/-- Required AArch64 CPU hardware profile precondition: any valid profile supporting ARMv8.1
    `FEAT_LSE` atomics (`CASAL`/`LDADDAL`/`SWPAL` used in `mt_mutex`, `mt_atomic_*`, `mt_wg`,
    `mt_once`, `mt_cond`, and `mt_barrier`). -/
def MtCpuPre (cpu : CpuProfile) : Prop :=
  cpu.Valid ∧ cpu.lse = true

/-- Whole-binary multi-threaded panic-freedom statement for a freestanding static Linux AArch64
    (`ET_EXEC`) binary under `Program.pureMem` (`MtStep` + `Syscall.standard`, zero hooks) with
    `oom := fun _ _ => False` and `cpuPre := MtCpuPre`. -/
def MtPanicFreeStmt (elfBytes : List (BitVec 8)) : Prop :=
  ElfPartialRunsTo elfBytes MtPre MtPanicFreePost (oom := fun _ _ => False) (cpuPre := MtCpuPre)

/-- Whole-binary multi-threaded panic-freedom for `goroutine_pipe`. -/
def GoroutinePipePanicFreeStmt : Prop :=
  MtPanicFreeStmt goroutinePipeBytes

/-- Whole-binary multi-threaded panic-freedom for `pipeline_reverse`. -/
def PipelineReversePanicFreeStmt : Prop :=
  MtPanicFreeStmt pipelineReverseBytes

/-- Whole-binary multi-threaded panic-freedom for `parallel_count`. -/
def ParallelCountPanicFreeStmt : Prop :=
  MtPanicFreeStmt parallelCountBytes

/-- Whole-binary multi-threaded panic-freedom for `fanout_crc32`. -/
def FanoutCrc32PanicFreeStmt : Prop :=
  MtPanicFreeStmt fanoutCrc32Bytes

/-- Whole-binary multi-threaded panic-freedom for `par_mergesort`. -/
def ParMergesortPanicFreeStmt : Prop :=
  MtPanicFreeStmt parMergesortBytes

/-- Whole-binary multi-threaded panic-freedom for `prodcons_queue`. -/
def ProdconsQueuePanicFreeStmt : Prop :=
  MtPanicFreeStmt prodconsQueueBytes

/-- Whole-binary multi-threaded panic-freedom for `mutex_kv`. -/
def MutexKvPanicFreeStmt : Prop :=
  MtPanicFreeStmt mutexKvBytes

/-- Whole-binary multi-threaded panic-freedom for `lazy_once_crc`. -/
def LazyOnceCrcPanicFreeStmt : Prop :=
  MtPanicFreeStmt lazyOnceCrcBytes

/-- Whole-binary multi-threaded panic-freedom for `barrier_stencil`. -/
def BarrierStencilPanicFreeStmt : Prop :=
  MtPanicFreeStmt barrierStencilBytes

/-- Whole-binary multi-threaded panic-freedom for `cas_treiber_stack`. -/
def CasTreiberStackPanicFreeStmt : Prop :=
  MtPanicFreeStmt casTreiberStackBytes

/-- Combined whole-binary multi-threaded panic-freedom suite across all 10 concurrent programs. -/
def AllTenMtPanicFreeStmt : Prop :=
  GoroutinePipePanicFreeStmt ∧
  PipelineReversePanicFreeStmt ∧
  ParallelCountPanicFreeStmt ∧
  FanoutCrc32PanicFreeStmt ∧
  ParMergesortPanicFreeStmt ∧
  ProdconsQueuePanicFreeStmt ∧
  MutexKvPanicFreeStmt ∧
  LazyOnceCrcPanicFreeStmt ∧
  BarrierStencilPanicFreeStmt ∧
  CasTreiberStackPanicFreeStmt

end CaseStudies.MiniThreadRT
