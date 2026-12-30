/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Linux
public import Specs.Dsl.Abi

/-!
# Subroutine Constant-Time & Functional-Correctness Specs (`Specs.Dsl.Ct`, Experimental)

**Experimental:** Constant-time specifications (`Specs.Dsl.Ct`, `SpecsX86.Ct`, and
`constant_time c_spec`/`rust_spec`) and their hardware leakage models are **experimental** and
under active review; interfaces and leakage contracts may change without notice. (The core
functional Spec DSL in `Specs.Dsl` is **not** experimental.)

- **Role:** Opt-in library specification vocabulary (`Lib::Specs`, `Role::Spec`, `0` `ProofLib` /
  `Iris` imports, `0` theorems). Isolated via `LIBRARY_SPEC_MODULES` so whole-process packages
  incur zero TCB expansion.
- **Purpose:** Expresses combined functional correctness and constant-time execution for an AArch64
  subroutine or raw assembly slice across two explicit layers:
  1. **Hardware–software leakage contract (`DitPolicy`, `LeakageModel`):** mandatory (no default
     argument) choice between strict Armv8.4-A `FEAT_DIT` (`armFeatDit`), `FEAT_DIT` plus bitwise
     GPR↔SIMD `FMOV (general)` (`armFeatDitPlusFmov`), and classic sequential constant-time
     (`classicCt`: `pc`, `branch`, memory addresses/widths, `divOp`, syscall metadata, rejecting
     `.varTime`). `DitPolicy.Exit` preserves an active caller `PSTATE.DIT = 1` under both
     `.callerEnabled` and `.selfEnabled` so subroutines compose.
  2. **Environment nondeterminism (`EnvModel`, `AllocOracle`):** separates public environment
     nondeterminism (such as `SYS_mmap`/`SYS_mremap` placement, coupled across compared runs via
     `EnvModel.linuxAlloc` over `Program.alloc` or `EnvModel.linuxAllocRand` over
     `Program.allocRand` with zero duplicated syscall semantics and excluding I/O/network
     syscalls) from secret nondeterminism (such as `SYS_getrandom` bytes, kept inside demonic
     reachability or coupled to a secret tape via `EnvModel.withRandTape`).
  3. **Pure-function encoding & full-domain realizability (`FnEncoding`, `TotalOnSecrets`):**
     separates machine `Layout` (buffer pointers, alignment, aliasing, CPU capability globals)
     from logical public inputs `Pub` and dependent secret domain `Sec : Pub → Type`, and bundles
     `FnEncoding.TotalOnSecrets` inside `ComputesCT` / `ComputesCTDeclass` so `enc.pre` and
     `enc.validLayout` cannot empty the domain, pin `lr`/`dit`/`exclFails`, or split `Sec p` across
     disjoint `envPub` fibers.
  4. **Strict CT (`subroutine_ct_with`, `ComputesCT`):** framed total-correctness subroutine
     judgment with a single secret-independent projected trace, `ExitEnv`, and `ExecStatus`
     (`∀ oracle cenv envPub loc p, ∃ trace exitEnv exitStatus, ∀ s R s0, ...`).
  5. **Declassification via static breakpoint splicing (`Declass`, `CutMap`, `DeclassReaches`,
     `subroutine_ct_declass_with`, `ComputesCTDeclass`):** instead of information-theoretic
     delimited release (which becomes vacuous whenever a declassified value or 1-bit check pins
     the secret to a singleton fiber), requires a single static `CutMap` of binary declassification
     sites such that every real run matches `leak p s` at those sites and *every* dummy secret
     `s₀ : Sec p`, when spliced with `leak p s` at those sites, reproduces the exact same trace,
     exit status, and `ExitEnv`. This yields a 1×-runtime self-simulator from `(sites, s₀, leak p s)`
     with no internal PCs in the trusted theorem statement.
  6. **Disjoint negative witnesses (`HasTraceDivergence`, `HitsVarTime`):** separates genuine
     `.varTime`-free trace divergence (`some t₁`, `some t₂`, `t₁ ≠ t₂`) from unmodeled or
     variable-time execution (`ctTrace? tr = none`).
  7. **`ElfLib` symbol-level wrappers (`EntryInRx`):** `uniqueSubroutineCt`, `computesCt`,
     `computesCtDeclass`, `rustComputesCt`, `rustComputesCtDeclass`.
-/

set_option autoImplicit false

@[expose] public section

namespace Specs.Dsl

open Arm64 Arm64.Process
open scoped Specs.Dsl

/-! ## 1. Hardware–Software Leakage Contract (`DitPolicy`, `LeakageModel`) -/

/-- Explicit `PSTATE.DIT` contract for a constant-time subroutine:
    - `callerEnabled`: caller enters with `PSTATE.DIT = 1`; callee returns with `PSTATE.DIT = 1`.
    - `selfEnabled`: caller may enter with either `PSTATE.DIT = 0` or `1` (the entry bit is public
      via `CallEnv.dit`); callee must enable `DIT` before touching secret data and must not clear an
      already-active `PSTATE.DIT = 1` on normal return (allowing either leaving `DIT = 1` or
      saving and restoring the entry bit, so it composes inside `callerEnabled` callers). -/
inductive DitPolicy where
  | callerEnabled
  | selfEnabled
  deriving DecidableEq, Repr, BEq

/-- Entry obligation on the `PSTATE.DIT` bit imposed by `DitPolicy`. -/
def DitPolicy.entryBit : DitPolicy → Bool → Prop
  | .callerEnabled, d => d = true
  | .selfEnabled, _ => True

/-- Normal-return obligation on `PSTATE.DIT` between entry state `s0` and return state `sf`. -/
def DitPolicy.Exit : DitPolicy → State → State → Prop
  | .callerEnabled, _, sf => sf.dit = true
  | .selfEnabled, s0, sf => s0.dit = true → sf.dit = true

/-- Explicit sequential leakage contract (intentionally given no default value on CT judgments so
    every theorem statement visibly states its hardware timing assumption). Does not model
    speculative/transient execution, data-memory-dependent prefetchers, DVFS, or physical
    (power/EM) side channels. -/
inductive LeakageModel where
  /-- Exact Armv8.4-A `FEAT_DIT` contract: retains `pc`, `branch`, `memRead`/`memWrite` (address
      and width), `divOp` operands, syscall metadata, and `.nonDit` data observations whenever
      `PSTATE.DIT = 0` or the instruction is outside the `FEAT_DIT` allowlist (including bitwise
      GPR↔SIMD `FMOV (general)`). Rejects `.varTime`. -/
  | armFeatDit (dit : DitPolicy)
  /-- Same as `armFeatDit`, additionally assuming the six bitwise GPR↔SIMD `FMOV (general)` moves
      have data-independent timing while `PSTATE.DIT = 1`. -/
  | armFeatDitPlusFmov (dit : DitPolicy)
  /-- Classic sequential cryptographic constant-time contract: retains `pc`, `branch`,
      `memRead`/`memWrite` (address and width), `divOp` operands, and syscall metadata, and
      rejects `.varTime` (floating-point and unmodeled instructions/syscalls), while omitting
      `.nonDit` data observations. -/
  | classicCt
  deriving DecidableEq, Repr, BEq

/-- Predicate keeping every `Effect` except `.nonDit`. -/
def isNotNonDit : Effect → Bool
  | .nonDit _ => false
  | _ => true

/-- True when the instruction fetched at `s.pc` is one of the six bitwise GPR↔SIMD
    `FMOV (general)` encodings (not an FP↔integer conversion). -/
def isBitwiseFmovAt (prog : Program) (s : State) : Bool :=
  match prog.fetchState s with
  | some (.fmovGprVec sf ftype rmode opcode _ _) =>
      fmovGprVecIsBitwise sf ftype rmode opcode
  | _ => false

/-- Entry obligation on `PSTATE.DIT` for `model`. -/
def LeakageModel.entryDit : LeakageModel → Bool → Prop
  | .armFeatDit dit => dit.entryBit
  | .armFeatDitPlusFmov dit => dit.entryBit
  | .classicCt => fun _ => True

/-- Entry obligation on `CpuProfile` for `model`: always requires `cpu.Valid`, and additionally
    requires `FEAT_DIT` hardware support (`cpu.dit = true`) for `armFeatDit*` models. -/
def LeakageModel.entryCpu : LeakageModel → CpuProfile → Prop
  | .armFeatDit _ => fun cpu => cpu.Valid ∧ cpu.dit = true
  | .armFeatDitPlusFmov _ => fun cpu => cpu.Valid ∧ cpu.dit = true
  | .classicCt => fun cpu => cpu.Valid

/-- Entry obligation on machine state `s0` for `model`. -/
def LeakageModel.Entry (model : LeakageModel) (s0 : State) : Prop :=
  model.entryDit s0.dit ∧ model.entryCpu s0.cpu

/-- Normal-return obligation between entry state `s0` and return state `sf` for `model`. -/
def LeakageModel.Exit : LeakageModel → State → State → Prop
  | .armFeatDit dit => dit.Exit
  | .armFeatDitPlusFmov dit => dit.Exit
  | .classicCt => fun _ _ => True

/-- Single-step observable effects emitted by transition `s → s'` under `model`. -/
def LeakageModel.stepEffects (model : LeakageModel) (prog : Program) (s s' : State) :
    List Effect :=
  let effs := Arm64.stepEffects prog s s'
  match model with
  | .armFeatDit _ => effs
  | .armFeatDitPlusFmov _ =>
      if s.dit && isBitwiseFmovAt prog s then effs.filter isNotNonDit else effs
  | .classicCt => effs.filter isNotNonDit

/-! ## 2. Public Call/Exit Environment & Raw Code Loading -/

/-- Public calling-frame values that may legitimately influence a subroutine's effect trace:
    stack pointer (stack-slot addresses), link register (return target), thread pointer
    (`MRS TPIDR_EL0`), entry `PSTATE.DIT`, the exclusive-monitor spurious-failure schedule,
    `FPCR` (callee-saved FP control), and entry `FPSR` (cumulative FP status). Unlisted registers
    (`X19..X29`, `V8..V15`, `NZCV`) and caller frame memory are NOT fixed, so a subroutine cannot
    leak them either. -/
structure CallEnv where
  sp        : BitVec 64
  lr        : BitVec 64
  tpidrEl0  : BitVec 64
  dit       : Bool
  exclFails : List Bool
  fpcr      : BitVec 32 := 0#32
  fpsr      : BitVec 32 := 0#32
  cpu       : CpuProfile := CpuProfile.baseline
  deriving DecidableEq, Repr, BEq

/-- Extract the public `CallEnv` from a machine state. -/
def CallEnv.ofState (s : State) : CallEnv where
  sp        := s.sp
  lr        := s.readReg64 Reg.lr
  tpidrEl0  := s.tpidrEl0
  dit       := s.dit
  exclFails := s.exclFails
  fpcr      := s.fpcr
  fpsr      := s.fpsr
  cpu       := s.cpu

/-- Calling-frame compatibility with AAPCS64 stack alignment and `model`'s entry `DIT`/`CpuProfile`
    policy. -/
def LeakageModel.CallEnvOk (model : LeakageModel) (cenv : CallEnv) : Prop :=
  (cenv.sp &&& 0b1111#64) = 0#64 ∧ model.entryDit cenv.dit ∧ model.entryCpu cenv.cpu

/-- Public calling-frame fields pinned at normal return so sequential constant-time calls compose
    without carrying secret-dependent `PSTATE.DIT`, `TPIDR_EL0`, `exclFails`, `FPCR`, or `FPSR`
    state into the caller. (`sp` is already restored to `s0.sp` by `Returned`.) -/
structure ExitEnv where
  tpidrEl0  : BitVec 64
  dit       : Bool
  exclFails : List Bool
  fpcr      : BitVec 32
  fpsr      : BitVec 32
  deriving DecidableEq, Repr, BEq

/-- Extract the public `ExitEnv` from a machine state. -/
def ExitEnv.ofState (s : State) : ExitEnv where
  tpidrEl0  := s.tpidrEl0
  dit       := s.dit
  exclFails := s.exclFails
  fpcr      := s.fpcr
  fpsr      := s.fpsr

/-- Combined entry conditions for a constant-time subroutine call at `entry_pc` under `cenv`. -/
def CtEntryOk (model : LeakageModel) (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (entryInv : State → Prop) (cenv : CallEnv) (s0 : State) : Prop :=
  AapcsEntry s0 entry_pc ∧
  CallEnv.ofState s0 = cenv ∧
  model.Entry s0 ∧
  entryInv s0 ∧
  codeLoaded s0.mem ∧
  CodeIcacheSynced codeLoaded s0.icache

/-- Raw executable byte slice `bytes` is mapped read-execute (`Perm.rx`, not lazy-free) starting at
    `base`. Useful for specifying standalone assembly chunks without an ELF container. -/
def CodeBytesLoaded (base : BitVec 64) (bytes : List (BitVec 8)) (m : Memory) : Prop :=
  ∀ i : Nat, (hi : i < bytes.length) →
    let a := base + BitVec.ofNat 64 i
    m.perm a = some Perm.rx ∧ m.isLazyFree a = false ∧ m.read8 a = bytes[i]'hi

/-! ## 3. Environment Nondeterminism Model (`EnvModel`, `AllocOracle`) -/

/-- Public environment model separating *coupled* public nondeterminism (such as `SYS_mmap` /
    `SYS_mremap` address placement, resolved by a universally quantified `oracle : Oracle` shared
    across compared runs) from *secret* nondeterminism (such as `SYS_getrandom` bytes, which stay
    nondeterministic inside `step` so the trace cannot depend on them). -/
structure EnvModel where
  /-- Underlying AArch64 program (used for instruction fetch and effect extraction). -/
  prog     : Program
  /-- Type of public environment oracles (e.g. `Unit` for syscall-free kernels). -/
  Oracle   : Type
  /-- Validity predicate on `Oracle` (must be inhabited to avoid vacuity). -/
  Valid    : Oracle → Prop
  /-- Additional public entry state held equal across compared runs (e.g. VMA metadata for
      allocating code; `Unit` for non-allocating code). -/
  PubState : Type
  /-- Extract `PubState` from an entry state. -/
  pubState : State → PubState
  /-- History-indexed single-step transition relation refining `Step prog`. -/
  step     : Oracle → List Effect → State → State → Prop

/-- Lift an arbitrary `Program` with no coupled oracle (all remaining `Step` nondeterminism, such
    as `SYS_getrandom`, must yield the same trace). -/
def EnvModel.ofProgram (prog : Program) : EnvModel where
  prog     := prog
  Oracle   := Unit
  Valid    := fun _ => True
  PubState := Unit
  pubState := fun _ => ()
  step     := fun _ _ => Step prog

/-- Syscall-free environment model for pure assembly / stack-only kernels. -/
def EnvModel.noSyscalls : EnvModel :=
  EnvModel.ofProgram Program.noSyscalls

/-- Public CT-projected history passed to an allocator oracle (erases written output byte values
    via `ctEffect?` and drops `.varTime` markers). -/
def ctHistory (tr : List Effect) : List Effect :=
  tr.filterMap ctEffect?

/-- Public virtual-memory metadata coupled across compared runs of allocating Linux subroutines
    (permissions, anonymity bit, lazy-free state, physical-memory budget, program break, and
    soft resource limits / VM accounting; never byte contents). -/
structure LinuxVmPub where
  perm         : BitVec 64 → Option Perm
  isAnon       : BitVec 64 → Bool
  isLazyFree   : BitVec 64 → Bool
  physMemAvail : Nat
  brkStart     : BitVec 64
  brk          : BitVec 64
  rlimits      : ResourceLimits
  totalVm      : Nat
  dataVm       : Nat
  dataSegBytes : Nat
  isStackByte  : BitVec 64 → Bool

/-- Extract `LinuxVmPub` from a Linux machine state. -/
def LinuxVmPub.ofState (s : State) : LinuxVmPub where
  perm         := fun a => s.mem.perm a
  isAnon       := fun a => s.mem.isAnon a
  isLazyFree   := fun a => s.mem.isLazyFree a
  physMemAvail := s.os.physMemAvail
  brkStart     := s.os.brkStart
  brk          := s.os.brk
  rlimits      := s.os.rlimits
  totalVm      := s.os.totalVm
  dataVm       := s.os.dataVm
  dataSegBytes := s.os.dataSegBytes
  isStackByte  := s.os.isStackByte

/-- Public inputs visible to an allocator oracle at a `SYS_mmap` or `SYS_mremap` step (never
    memory byte contents or unrelated registers). -/
structure AllocQuery where
  hist         : List Effect
  perm         : BitVec 64 → Option Perm
  isAnon       : BitVec 64 → Bool
  physMemAvail : Nat
  rlimits      : ResourceLimits
  totalVm      : Nat
  dataVm       : Nat
  isStackByte  : BitVec 64 → Bool
  nr           : BitVec 64
  a0           : BitVec 64
  a1           : BitVec 64
  a2           : BitVec 64
  a3           : BitVec 64
  a4           : BitVec 64
  a5           : BitVec 64

/-- Build an `AllocQuery` from the accumulated effect trace and current syscall entry state.
    Unused argument registers (`a5` on `SYS_mremap`, `a4` on anonymous `SYS_mmap` and non-fixed
    `SYS_mremap`) are masked to `0#64` so an oracle cannot branch on dead scratch registers. -/
def AllocQuery.ofState (tr : List Effect) (s : State) : AllocQuery :=
  let nr := s.readReg64 Reg.x8
  let a3 := s.readReg64 Reg.x3
  { hist         := ctHistory tr
    perm         := fun a => s.mem.perm a
    isAnon       := fun a => s.mem.isAnon a
    physMemAvail := s.os.physMemAvail
    rlimits      := s.os.rlimits
    totalVm      := s.os.totalVm
    dataVm       := s.os.dataVm
    isStackByte  := s.os.isStackByte
    nr           := nr
    a0           := s.readReg64 Reg.x0
    a1           := s.readReg64 Reg.x1
    a2           := s.readReg64 Reg.x2
    a3           := a3
    a4           :=
      if (nr == SYS_MMAP && (a3 &&& 0x20#64) == 0#64) ||
         (nr == SYS_MREMAP && (a3 &&& 2#64) != 0#64) then
        s.readReg64 Reg.x4
      else 0#64
    a5           := if nr == SYS_MMAP then s.readReg64 Reg.x5 else 0#64 }

/-- Outcome selector pinning a single branch of `SYS_mmap` or `SYS_mremap` directly against
    `Step Program.alloc` without duplicating syscall semantics. -/
inductive AllocOutcome where
  | ret (x0 : BitVec 64)
  | oom
  | trap
  deriving DecidableEq, Repr, BEq

/-- Whether post-state `s'` matches the allocator outcome `o`. -/
def AllocOutcome.Matches : AllocOutcome → State → Prop
  | .ret x0, s' => s'.status = .Running ∧ s'.readReg64 Reg.x0 = x0
  | .oom,    s' => s'.status = .OutOfMemory
  | .trap,   s' => ∃ msg, s'.status = .Exception msg

/-- True when `s` is about to execute `SYS_mmap` or `SYS_mremap` via `SVC #0` (with no pending SVE
    `MOVPRFX`, which traps via `Step.exec_svc_movprfx` rather than entering a syscall). -/
def isAllocSvc (prog : Program) (s : State) : Bool :=
  match prog.fetchState s with
  | some (.system false 0#16) =>
      let nr := s.readReg64 Reg.x8
      s.sve.pendingMovprfx.isNone && (nr == SYS_MMAP || nr == SYS_MREMAP)
  | _ => false

/-- History-indexed deterministic allocator oracle for `SYS_mmap` and `SYS_mremap`. -/
abbrev AllocOracle : Type := AllocQuery → AllocOutcome

/-- An `AllocOracle` is valid if, at every running `SYS_mmap` / `SYS_mremap` state, it selects an
    outcome actually enabled by `Step Program.alloc`. -/
def AllocOracle.Valid (oracle : AllocOracle) : Prop :=
  ∀ (tr : List Effect) (s : State),
    s.status = .Running →
    isAllocSvc Program.alloc s = true →
    ∃ s', Step Program.alloc s s' ∧ (oracle (AllocQuery.ofState tr s)).Matches s'

/-- Linux virtual-memory allocator environment model (`Program.alloc`: `brk`, `munmap`, `mremap`,
    `mmap`, `mprotect`, `madvise` — excluding `write`, `writev`, filesystem, network, and
    `getrandom` syscalls) coupling `SYS_mmap` and `SYS_mremap` placement across compared runs via
    an `AllocOracle`. -/
def EnvModel.linuxAlloc : EnvModel where
  prog     := Program.alloc
  Oracle   := AllocOracle
  Valid    := AllocOracle.Valid
  PubState := LinuxVmPub
  pubState := LinuxVmPub.ofState
  step     := fun oracle tr s s' =>
    Step Program.alloc s s' ∧
    (isAllocSvc Program.alloc s = true → (oracle (AllocQuery.ofState tr s)).Matches s')

/-- Linux virtual-memory allocator plus kernel randomness environment model (`Program.allocRand`:
    `brk`, `munmap`, `mremap`, `mmap`, `mprotect`, `madvise`, and `getrandom` — excluding `write`,
    `writev`, filesystem, and network syscalls). `SYS_mmap` and `SYS_mremap` placement are coupled
    via `AllocOracle`, while `SYS_getrandom` remains strictly demonic (or coupled to a secret tape
    via `EnvModel.withRandTape`). -/
def EnvModel.linuxAllocRand : EnvModel where
  prog     := Program.allocRand
  Oracle   := AllocOracle
  Valid    := AllocOracle.Valid
  PubState := LinuxVmPub
  pubState := LinuxVmPub.ofState
  step     := fun oracle tr s s' =>
    Step Program.allocRand s s' ∧
    (isAllocSvc Program.allocRand s = true → (oracle (AllocQuery.ofState tr s)).Matches s')

/-- True when `s` is about to execute `SYS_getrandom` (`278`) via `SVC #0`. -/
def isGetrandomSvc (prog : Program) (s : State) : Bool :=
  match prog.fetchMem s.mem s.pc with
  | some (.system false 0#16) => s.readReg64 Reg.x8 == SYS_GETRANDOM
  | _ => false

/-- Total number of random bytes already drawn by successful `SYS_getrandom` syscalls in `tr`
    (negative errno returns have `ret.msb = true` and contribute `0`). -/
def getrandomBytesDrawn (tr : List Effect) : Nat :=
  tr.foldl (fun acc e =>
    match e with
    | .syscall (.getrandom _ _ ret) =>
        if ret.msb then acc else acc + ret.toNat
    | _ => acc) 0

/-- Constrains a successful `SYS_getrandom` transition `s → s'` to write the next `ret.toNat`
    bytes from secret randomness tape `tape` (starting at offset `getrandomBytesDrawn tr`) into
    `[x0, x0 + ret.toNat)`. Error/trap outcomes (`ret.msb = true` or `s'.status ≠ .Running`) are
    left unconstrained; if `tape` lacks enough bytes, the constraint is `False`. -/
def getrandomMatchesTape (tape : List (BitVec 8)) (tr : List Effect) (s s' : State) : Prop :=
  let buf := s.readReg64 Reg.x0
  let ret := s'.readReg64 Reg.x0
  s'.status = .Running → ret.msb = false →
    let off := getrandomBytesDrawn tr
    let n   := ret.toNat
    off + n ≤ tape.length ∧
    s'.mem.readBytes buf n = (tape.drop off).take n

/-- Refine an `EnvModel` by feeding a **secret** randomness tape `tape` to every successful
    `SYS_getrandom` call without duplicating syscall semantics. Because `tape` is NOT part of
    `Oracle` or `PubState`, `ComputesCTRand` and `ComputesCTDeclassRand` keep `tape` hidden
    from the attacker (except where explicitly declassified via a static `CutMap`). -/
def EnvModel.withRandTape (envM : EnvModel) (tape : List (BitVec 8)) : EnvModel where
  prog     := envM.prog
  Oracle   := envM.Oracle
  Valid    := envM.Valid
  PubState := envM.PubState
  pubState := envM.pubState
  step     := fun oracle tr s s' =>
    envM.step oracle tr s s' ∧
    (isGetrandomSvc envM.prog s = true → getrandomMatchesTape tape tr s s')

/-! ## 4. Traced Demonic Reachability & Strict Constant-Time Judgments -/

/-- Inductive demonic reachability (`AF done` with step-totality along every branch) under
    `model` and `envM`, accumulating `model.stepEffects`. -/
inductive ModelStepReaches (model : LeakageModel) (envM : EnvModel) (oracle : envM.Oracle)
    (done : State → List Effect → Prop) : State → List Effect → Prop where
  | here {s : State} {tr : List Effect} (hdone : done s tr) :
      ModelStepReaches model envM oracle done s tr
  | step {s : State} {tr : List Effect}
      (hrun : s.status = .Running)
      (hprog : ∃ s', envM.step oracle tr s s')
      (hnext : ∀ s', envM.step oracle tr s s' →
        ModelStepReaches model envM oracle done s'
          (tr ++ model.stepEffects envM.prog s s')) :
      ModelStepReaches model envM oracle done s tr

/-- Framed total-correctness and strict constant-time subroutine judgment (zero declassification).

    For every valid environment oracle, public calling frame `cenv`, public environment state
    `envPub`, valid machine layout `loc` (constrained only by `cenv.sp`), and logical public input
    `p`, there exist a single projected trace `trace`, normal-return `exitEnv`, and terminal
    `exitStatus` shared by *every* secret `s : Sec p`, every caller frame `R`, every matching entry
    state `s0`, and every remaining nondeterministic choice (such as `SYS_getrandom` bytes), with
    zero `.varTime` events. -/
def subroutine_ct_with {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.sp loc p →
    ∃ (trace : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus),
      ∀ (s : Sec p) (R : SepProp) (s0 : State),
        CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
        envM.pubState s0 = envPub →
        (s0.mem ⊨ spec.pre (loc, ⟨p, s⟩) s0 ∗ R) →
        ModelStepReaches model envM oracle
          (fun sf tr =>
            SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R s0 sf ∧
            sf.status = exitStatus ∧
            (Returned s0 sf → model.Exit s0 sf ∧ ExitEnv.ofState sf = exitEnv) ∧
            ctTrace? tr = some trace)
          s0 []

/-- Standard Linux AAPCS64 strict constant-time subroutine judgment under
    `AbiPolicy.sysvPreserveTpidr` and `WellFormedEntry`. -/
def subroutine_ct {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec)) : Prop :=
  subroutine_ct_with model envM .sysvPreserveTpidr codeLoaded entry_pc validLayout spec WellFormedEntry

/-! ## 5. Pure-Function Encoding (`TotalOnSecrets` & `ComputesCT`)

`FnEncoding` and `FnEncoding.toSpec` are defined in `Specs.Dsl.Linux` and can be authored directly
using `constant_time c_spec` / `constant_time rust_spec` (`Specs.Dsl.Abi`) with `pub` / `secret` /
`output` and `valid_layout`. -/

/-- Full-domain realizability (non-vacuity) for `enc`:
    1. Non-emptiness: `Pub` is nonempty, every secret fiber `Sec p` is nonempty, and `envM.Valid`
       is inhabited by at least one oracle.
    2. Every public input `p : Pub` admits a 16-byte-aligned stack pointer `sp` and layout `loc`
       satisfying `enc.validLayout sp loc p`.
    3. For every such `(sp, loc, p)`, there exist a thread pointer `tpidrEl0` and public
       environment state `envPub` under which every return address `lr`, every `dit` permitted by
       `model.entryDit`, every exclusive-monitor failure schedule `exclFails`, and every secret
       `s : Sec p` have a realizable entry state satisfying `enc.pre`.
    4. Fiber uniformity: for every `(cenv, envPub, loc, p)` realizing some secret `s₁ : Sec p`,
       every secret `s₂ : Sec p` is realizable under the same `(cenv, envPub, loc, p)`.

    This ensures `Pub`, `Sec p`, `envM.Valid`, `enc.pre`, and `enc.validLayout` cannot empty the
    domain, pin `lr`/`dit`/`exclFails`, or split `Sec p` across disjoint `envPub` fibers. -/
def FnEncoding.TotalOnSecrets {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (enc : FnEncoding Layout Pub Sec Out)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  Nonempty Pub ∧
  (∀ p : Pub, Nonempty (Sec p)) ∧
  (∃ oracle : envM.Oracle, envM.Valid oracle) ∧
  (∀ p : Pub, ∃ sp loc, (sp &&& 0b1111#64) = 0#64 ∧ enc.validLayout sp loc p) ∧
  (∀ sp loc p, (sp &&& 0b1111#64) = 0#64 → enc.validLayout sp loc p →
    ∃ (tpidrEl0 : BitVec 64) (fpcr : BitVec 32) (cpu : CpuProfile) (envPub : envM.PubState),
      ∀ (lr : BitVec 64) (dit : Bool) (exclFails : List Bool) (fpsr : BitVec 32),
        model.entryDit dit →
        ∀ (s : Sec p), ∃ (s0 : State) (R : SepProp),
          CtEntryOk model codeLoaded entry_pc entryInv
            { sp, lr, tpidrEl0, dit, exclFails, fpcr, fpsr, cpu } s0 ∧
          envM.pubState s0 = envPub ∧
          (s0.mem ⊨ enc.pre loc p s s0 ∗ R)) ∧
  (∀ cenv envPub loc p (s₁ : Sec p) R₁ s0₁,
    enc.validLayout cenv.sp loc p →
    CtEntryOk model codeLoaded entry_pc entryInv cenv s0₁ →
    envM.pubState s0₁ = envPub →
    (s0₁.mem ⊨ enc.pre loc p s₁ s0₁ ∗ R₁) →
    ∀ (s₂ : Sec p), ∃ (s0₂ : State) (R₂ : SepProp),
      CtEntryOk model codeLoaded entry_pc entryInv cenv s0₂ ∧
      envM.pubState s0₂ = envPub ∧
      (s0₂.mem ⊨ enc.pre loc p s₂ s0₂ ∗ R₂))

/-- The subroutine at `entry_pc` (with `codeLoaded`) is non-vacuously realizable (`TotalOnSecrets`),
    always returns normally, computes the pure function `f : (p : Pub) → Sec p → Out p` under `enc`,
    preserves `abi` and any disjoint caller frame, and executes in strict constant time with respect
    to `Sec p` under `model` and `envM`. -/
def ComputesCT {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv ∧
  subroutine_ct_with model envM abi codeLoaded entry_pc enc.validLayout (enc.toSpec f) entryInv

/-! ## 6. Declassification via Static Breakpoint Splicing (`ComputesCTDeclass`) -/

/-- Specification-level declassified value permitted to influence subsequent control flow or
    memory addresses. -/
inductive Declass where
  | bit   (b : Bool)
  | bytes (bs : List (BitVec 8))
  deriving DecidableEq, Repr, BEq

/-- Concrete data location holding a declassified byte slice: a general-purpose register `X0..X29`
    (never `LR`, `SP`, or `XZR`), a 128-bit SIMD register `V0..V31`, or a readable and writable
    (non-executable) memory range `[s.readReg64 base + off, +len)`. -/
inductive ByteLoc where
  | gpr    (idx : BitVec 5)
  | vreg   (idx : BitVec 5)
  | memReg (base : Reg) (off : BitVec 64)
  deriving DecidableEq, Repr, BEq

/-- Extract the low `len` bytes of a bitvector in little-endian order. -/
def bvToLeBytes {w : Nat} (v : BitVec w) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => v.truncate 8 :: bvToLeBytes (v >>> 8) n

/-- Overwrite the low `bs.length` bytes of `v` with `bs` (little-endian), preserving upper bits. -/
def bvWriteLeBytes {w : Nat} (v : BitVec w) : List (BitVec 8) → BitVec w
  | [] => v
  | b :: rest => (bvWriteLeBytes (v >>> 8) rest <<< 8) ||| b.zeroExtend w

/-- Read `len` bytes from `loc` in `s`, failing closed (`none`) on invalid register (`LR`, `SP`,
    `XZR`), width overflow, or non-read-write memory. -/
def ByteLoc.read? (s : State) (loc : ByteLoc) (len : Nat) : Option (List (BitVec 8)) :=
  match loc with
  | .gpr idx =>
      if idx.toNat < 30 && len ≤ 8 then some (bvToLeBytes (s.readReg64 (.gpr idx)) len) else none
  | .vreg idx =>
      if len ≤ 16 then some (bvToLeBytes (s.readVReg128 idx) len) else none
  | .memReg base off =>
      let addr := s.readReg64 base + off
      if s.mem.canRead addr len && s.mem.canWrite addr len then
        some (s.mem.readBytes addr len)
      else none

/-- Overwrite `loc` in `s` with `bs`, resolving `ByteLoc.memReg` base addresses from `addrState`,
    failing closed (`none`) on invalid register (`LR`, `SP`, `XZR`), width overflow, or
    non-read-write (including executable) memory. Never modifies `pc`, `sp`, or `status`. -/
def ByteLoc.writeAt? (addrState s : State) (loc : ByteLoc) (bs : List (BitVec 8)) : Option State :=
  match loc with
  | .gpr idx =>
      if idx.toNat < 30 && bs.length ≤ 8 then
        some (s.writeReg64 (.gpr idx) (bvWriteLeBytes (s.readReg64 (.gpr idx)) bs))
      else none
  | .vreg idx =>
      if bs.length ≤ 16 then
        some (s.writeVReg128 idx (bvWriteLeBytes (s.readVReg128 idx) bs))
      else none
  | .memReg base off =>
      let addr := addrState.readReg64 base + off
      if s.mem.canRead addr bs.length && s.mem.canWrite addr bs.length then
        some (s.setMem (s.mem.writeBytes addr bs))
      else none

/-- Overwrite `loc` in `s` with `bs`, failing closed (`none`) on invalid register (`LR`, `SP`,
    `XZR`), width overflow, or non-read-write (including executable) memory. -/
def ByteLoc.write? (s : State) (loc : ByteLoc) (bs : List (BitVec 8)) : Option State :=
  ByteLoc.writeAt? s s loc bs

/-- One literal slice `[srcOff, srcOff + len)` of a `Declass.bytes` payload placed at `loc`. -/
structure SliceCopy where
  srcOff : Nat
  len    : Nat
  loc    : ByteLoc
  deriving DecidableEq, Repr, BEq

/-- Check that `copies` is non-empty and every entry has non-zero length, is in bounds, and
    currently holds the exact corresponding slice of `bs` in `s`. -/
def checkCopies (s : State) (copies : List SliceCopy) (bs : List (BitVec 8)) : Bool :=
  !copies.isEmpty &&
  copies.all fun c =>
    0 < c.len &&
    c.srcOff + c.len ≤ bs.length &&
    c.loc.read? s c.len == some ((bs.drop c.srcOff).take c.len)

/-- Splice every slice in non-empty `copies` (each with non-zero length) from `bs` into `s`,
    resolving all `ByteLoc.memReg` addresses from the pre-splice state `s` and leaving all other
    state untouched. -/
def spliceCopies? (s : State) (copies : List SliceCopy) (bs : List (BitVec 8)) : Option State :=
  if copies.isEmpty then none
  else
    copies.foldlM (fun acc c =>
      if 0 < c.len && c.srcOff + c.len ≤ bs.length then
        c.loc.writeAt? s acc ((bs.drop c.srcOff).take c.len)
      else none) s

/-- Static declassification action attached to an instruction address in a `CutMap`. -/
inductive CutTarget where
  /-- Conditional branch (`B.<cond>`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`): declassifies only the 1-bit
      branch outcome (`taken = (b != invert)`), without exposing the full tested register. -/
  | branch (invert : Bool)
  /-- Literal byte-slice copies of a `Declass.bytes` value (handles a value simultaneously live in
      multiple locations, e.g. a stack slot and a register). -/
  | value (copies : List SliceCopy)
  deriving DecidableEq, Repr, BEq

/-- Static table of declassification breakpoints for a binary (fixed once per subroutine, outside
    all public inputs, secrets, and declassified values). -/
abbrev CutMap := List (BitVec 64 × CutTarget)

/-- Look up the first `CutTarget` registered at `pc`. -/
def CutMap.lookup (sites : CutMap) (pc : BitVec 64) : Option CutTarget :=
  (sites.find? fun entry => entry.1 == pc).map Prod.snd

/-- For a conditional branch instruction (`B.<cond>`, `CBZ`/`CBNZ`, `TBZ`/`TBNZ`) executing with no
    pending SVE `MOVPRFX` (which traps via `execInst` instead of branching), return
    `(actualTaken, takenOffset)`. Returns `none` for all other instructions or pending `MOVPRFX`. -/
def condBranchInfo? (s : State) (inst : Instr) : Option (Bool × BitVec 64) :=
  if s.sve.pendingMovprfx.isSome then none
  else
    match inst with
    | .bCond cond offset =>
        some (ConditionHolds cond s.pstate, offset)
    | .cbz w isNonZero rt offset =>
        let val := s.readReg w rt
        some (if isNonZero then (val == 0#64) != true else val == 0#64, offset)
    | .tbz _ isNonZero rt bitPos offset =>
        some ((s.readReg64 rt).getLsbD bitPos == isNonZero, offset)
    | _ => none

/-- Effects emitted by a conditional branch instruction with outcome `taken` under `model`.
    Agrees with `model.stepEffects` whenever `taken` equals the actual branch condition, and still
    emits `.nonDit` operand values when `PSTATE.DIT = 0` under a `FEAT_DIT` model. -/
def forcedBranchEffects (model : LeakageModel) (s s' : State) (inst : Instr) (taken : Bool) :
    List Effect :=
  let base := [Effect.pc s.pc, Effect.branch taken]
  match model with
  | .classicCt => base
  | .armFeatDit _ | .armFeatDitPlusFmov _ =>
      if s.dit then base
      else
        match nonDitDataVals s s' inst [Effect.branch taken] with
        | [] => base
        | vals => base ++ [Effect.nonDit vals]

/-- Demonic traced reachability with static declassification breakpoints `sites`:
    - `splice = false` (real run): each visit to a `pc` in `sites` checks that the machine holds
      (or branches according to) the head of `leaks`, consumes it, and executes the real step.
    - `splice = true` (self-simulated dummy run): each visit to a `pc` in `sites` consumes the head
      of `leaks`, splices its literal bytes (or forces the conditional branch outcome), and resumes
      execution with all other registers and memory bytes left untouched.
    - `here` requires the entire `leaks` sequence to have been consumed (`[]`). -/
inductive DeclassReaches (model : LeakageModel) (envM : EnvModel) (oracle : envM.Oracle)
    (sites : CutMap) (splice : Bool) (done : State → List Effect → Prop) :
    List Declass → State → List Effect → Prop where
  | here {s : State} {tr : List Effect} (hdone : done s tr) :
      DeclassReaches model envM oracle sites splice done [] s tr
  | stepNormal {leaks : List Declass} {s : State} {tr : List Effect}
      (hrun : s.status = .Running)
      (hnoCut : sites.lookup s.pc = none)
      (hprog : ∃ s', envM.step oracle tr s s')
      (hnext : ∀ s', envM.step oracle tr s s' →
        DeclassReaches model envM oracle sites splice done leaks s'
          (tr ++ model.stepEffects envM.prog s s')) :
      DeclassReaches model envM oracle sites splice done leaks s tr
  | stepValue {bs : List (BitVec 8)} {rest : List Declass} {s sCut : State} {tr : List Effect}
      {copies : List SliceCopy}
      (hrun : s.status = .Running)
      (hcut : sites.lookup s.pc = some (.value copies))
      (hact : if splice then spliceCopies? s copies bs = some sCut
              else checkCopies s copies bs = true ∧ sCut = s)
      (hprog : ∃ s', envM.step oracle tr sCut s')
      (hnext : ∀ s', envM.step oracle tr sCut s' →
        DeclassReaches model envM oracle sites splice done rest s'
          (tr ++ model.stepEffects envM.prog sCut s')) :
      DeclassReaches model envM oracle sites splice done (.bytes bs :: rest) s tr
  | stepBranch {b : Bool} {rest : List Declass} {s : State} {tr : List Effect}
      {invert actual : Bool} {inst : Instr} {offset : BitVec 64}
      (hrun : s.status = .Running)
      (hcut : sites.lookup s.pc = some (.branch invert))
      (hfetch : envM.prog.fetchState s = some inst)
      (hbr : condBranchInfo? s inst = some (actual, offset))
      (hchk : splice = false → actual = (b != invert))
      (hnext :
        let taken := b != invert
        let s' := if taken then s.setPC (s.pc + offset) else s.advancePC
        DeclassReaches model envM oracle sites splice done rest s'
          (tr ++ forcedBranchEffects model s s' inst taken)) :
      DeclassReaches model envM oracle sites splice done (.bit b :: rest) s tr

/-- Framed total-correctness and constant-time subroutine judgment with explicit declassification
    via static breakpoint splicing.

    There exists a single static `sites : CutMap` (independent of `oracle`, `cenv`, `loc`, `p`, and
    `s`) such that for every realized declassification sequence `vs = leak p s`, there is a single
    projected trace `trace`, `exitEnv`, and `exitStatus` where:
    1. Every real run on any `s` with `leak p s = vs` satisfies `spec`, finishes with `exitStatus`,
       matches `vs` at `sites`, and emits `trace` (with zero `.varTime` events).
    2. Every dummy secret `s₀ : Sec p` (regardless of `leak p s₀`), when executed with `vs` spliced
       in at `sites`, stops at `SubroutineStop` with the exact same `exitStatus`, `model.Exit`,
       `ExitEnv`, and `trace`.

    Because `sites` is static and `s₀` is universally quantified, a post-cut branch on a secret or
    `ExitEnv` smuggling fails even when `leak p s = vs` uniquely determines `s` (such as a hash
    output or a 1-bit verification check on a fixed public tag). -/
def subroutine_ct_declass_with {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (leak : (p : Pub) → Sec p → List Declass)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ (sites : CutMap),
    ∀ (oracle : envM.Oracle), envM.Valid oracle →
    ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
      validLayout cenv.sp loc p →
      ∀ (vs : List Declass), (∃ s : Sec p, leak p s = vs) →
        ∃ (trace : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus),
          (∀ (s : Sec p) (R : SepProp) (st : State),
            leak p s = vs →
            CtEntryOk model codeLoaded entry_pc entryInv cenv st →
            envM.pubState st = envPub →
            (st.mem ⊨ spec.pre (loc, ⟨p, s⟩) st ∗ R) →
            DeclassReaches model envM oracle sites false
              (fun sf tr =>
                SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R st sf ∧
                sf.status = exitStatus ∧
                (Returned st sf → model.Exit st sf ∧ ExitEnv.ofState sf = exitEnv) ∧
                ctTrace? tr = some trace)
              vs st []) ∧
          (∀ (s₀ : Sec p) (R₀ : SepProp) (st₀ : State),
            CtEntryOk model codeLoaded entry_pc entryInv cenv st₀ →
            envM.pubState st₀ = envPub →
            (st₀.mem ⊨ spec.pre (loc, ⟨p, s₀⟩) st₀ ∗ R₀) →
            DeclassReaches model envM oracle sites true
              (fun sf₀ tr₀ =>
                SubroutineStop st₀ sf₀ ∧
                sf₀.status = exitStatus ∧
                (Returned st₀ sf₀ → model.Exit st₀ sf₀ ∧ ExitEnv.ofState sf₀ = exitEnv) ∧
                ctTrace? tr₀ = some trace)
              vs st₀ [])

/-- The subroutine at `entry_pc` is non-vacuously realizable (`TotalOnSecrets`), computes `f` under
    `enc`, and is constant-time in `Sec p` up to explicitly declassifying the sequence `leak p s`
    at a static set of binary cut sites. -/
def ComputesCTDeclass {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (leak : (p : Pub) → Sec p → List Declass)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv ∧
  subroutine_ct_declass_with model envM abi codeLoaded entry_pc enc.validLayout
    (enc.toSpec f) leak entryInv

/-! ## 6b. Secret Randomness Tapes (`ComputesCTRand`, `ComputesCTDeclassRand`) -/

/-- Strict constant-time subroutine judgment for probabilistic/randomized functions drawing secret
    coins via `SYS_getrandom` from a secret randomness tape `randBytes p r`:
    for every valid public oracle, `cenv`, `envPub`, `loc`, and `p`, there is a single projected
    trace `trace`, `exitEnv`, and `exitStatus` shared across *every* secret input `s : Sec p` and
    *every* secret randomness `r : Rand p`. -/
def subroutine_ct_rand_with {Layout Pub : Type} {Sec Rand : Pub → Type}
    (model : LeakageModel) (envM : EnvModel) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (spec : Spec (Layout × (p : Pub) × Sec p × Rand p))
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.sp loc p →
    ∃ (trace : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus),
      ∀ (s : Sec p) (r : Rand p) (R : SepProp) (s0 : State),
        CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
        envM.pubState s0 = envPub →
        (s0.mem ⊨ spec.pre (loc, ⟨p, s, r⟩) s0 ∗ R) →
        ModelStepReaches model (envM.withRandTape (randBytes p r)) oracle
          (fun sf tr =>
            SubroutineOutcomeWith abi spec (loc, ⟨p, s, r⟩) R s0 sf ∧
            sf.status = exitStatus ∧
            (Returned s0 sf → model.Exit s0 sf ∧ ExitEnv.ofState sf = exitEnv) ∧
            ctTrace? tr = some trace)
          s0 []

/-- Convert a randomized pure function `f : (p : Pub) → Sec p → Rand p → Out p` and its machine
    encoding `enc` into a total, normally-returning `Spec` whose precondition does not depend on
    `r : Rand p` (since `r` is supplied via `SYS_getrandom`). -/
def FnEncoding.toRandSpec {Layout Pub : Type} {Sec Rand Out : Pub → Type}
    (f : (p : Pub) → Sec p → Rand p → Out p)
    (enc : FnEncoding Layout Pub Sec Out) :
    Spec (Layout × (p : Pub) × Sec p × Rand p) where
  pre  := fun x s0 => enc.pre x.1 x.2.1 x.2.2.1 s0
  post := fun x s0 sf => enc.post x.1 x.2.1 x.2.2.1 (f x.2.1 x.2.2.1 x.2.2.2) s0 sf

/-- Non-vacuous strict constant-time judgment for a randomized subroutine computing `f p s r`
    using secret randomness `randBytes p r` from `SYS_getrandom`. Requires `∀ p, Nonempty (Rand p)`
    alongside `enc.TotalOnSecrets` so the secret-randomness domain cannot be empty. -/
def ComputesCTRand {Layout Pub : Type} {Sec Rand Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (f : (p : Pub) → Sec p → Rand p → Out p)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  (∀ p : Pub, Nonempty (Rand p)) ∧
  enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv ∧
  subroutine_ct_rand_with model envM abi codeLoaded entry_pc enc.validLayout
    randBytes (enc.toRandSpec f) entryInv

/-- Constant-time subroutine judgment with static breakpoint-splicing declassification for
    probabilistic / hedged operations (e.g. hedged ML-DSA signing with rejection sampling, CSPRNG
    ECDSA) drawing secret randomness `randBytes p r` from `SYS_getrandom`.

    Both the real secret `s : Sec p` AND the randomness `r : Rand p` are secret:
    1. Every real run on `(s, r)` with `leak p s r = vs` executes under
       `envM.withRandTape (randBytes p r)`, satisfies `spec`, matches `vs` at `sites`, and emits
       `trace`.
    2. Every dummy pair `(s₀ : Sec p, r₀ : Rand p)` (regardless of `leak p s₀ r₀`), when executed
       under `envM.withRandTape (randBytes p r₀)` with `vs` spliced in at `sites`, stops at
       `SubroutineStop` with the exact same `exitStatus`, `model.Exit`, `ExitEnv`, and `trace`. -/
def subroutine_ct_declass_rand_with {Layout Pub : Type} {Sec Rand : Pub → Type}
    (model : LeakageModel) (envM : EnvModel) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (spec : Spec (Layout × (p : Pub) × Sec p × Rand p))
    (leak : (p : Pub) → Sec p → Rand p → List Declass)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ (sites : CutMap),
    ∀ (oracle : envM.Oracle), envM.Valid oracle →
    ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
      validLayout cenv.sp loc p →
      ∀ (vs : List Declass), (∃ (s : Sec p) (r : Rand p), leak p s r = vs) →
        ∃ (trace : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus),
          (∀ (s : Sec p) (r : Rand p) (R : SepProp) (st : State),
            leak p s r = vs →
            CtEntryOk model codeLoaded entry_pc entryInv cenv st →
            envM.pubState st = envPub →
            (st.mem ⊨ spec.pre (loc, ⟨p, s, r⟩) st ∗ R) →
            DeclassReaches model (envM.withRandTape (randBytes p r)) oracle sites false
              (fun sf tr =>
                SubroutineOutcomeWith abi spec (loc, ⟨p, s, r⟩) R st sf ∧
                sf.status = exitStatus ∧
                (Returned st sf → model.Exit st sf ∧ ExitEnv.ofState sf = exitEnv) ∧
                ctTrace? tr = some trace)
              vs st []) ∧
          (∀ (s₀ : Sec p) (r₀ : Rand p) (R₀ : SepProp) (st₀ : State),
            CtEntryOk model codeLoaded entry_pc entryInv cenv st₀ →
            envM.pubState st₀ = envPub →
            (st₀.mem ⊨ spec.pre (loc, ⟨p, s₀, r₀⟩) st₀ ∗ R₀) →
            DeclassReaches model (envM.withRandTape (randBytes p r₀)) oracle sites true
              (fun sf₀ tr₀ =>
                SubroutineStop st₀ sf₀ ∧
                sf₀.status = exitStatus ∧
                (Returned st₀ sf₀ → model.Exit st₀ sf₀ ∧ ExitEnv.ofState sf₀ = exitEnv) ∧
                ctTrace? tr₀ = some trace)
              vs st₀ [])

/-- Non-vacuous constant-time judgment with static breakpoint-splicing declassification for a
    probabilistic / hedged subroutine computing `f p s r` and declassifying `leak p s r` using
    secret randomness `randBytes p r` from `SYS_getrandom`. -/
def ComputesCTDeclassRand {Layout Pub : Type} {Sec Rand Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (f : (p : Pub) → Sec p → Rand p → Out p)
    (leak : (p : Pub) → Sec p → Rand p → List Declass)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  (∀ p : Pub, Nonempty (Rand p)) ∧
  enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv ∧
  subroutine_ct_declass_rand_with model envM abi codeLoaded entry_pc enc.validLayout
    randBytes (enc.toRandSpec f) leak entryInv

/-! ## 6c. Opt-in Register & Stack Scrubbing (`ScrubPolicy`, `ZeroScrubbed`, `ComputesCTNoResidue`) -/

/-- Opt-in post-return scrubbing policy specifying which caller-saved registers, condition flags,
    and dead stack scratch bytes below entry `sp` must carry no secret residue on normal return.
    Callee-saved registers (`X19..X29`, `D8..D15`, `sp`, and `X18` under `.reserved`) are already
    restored to their entry values by `CallingConventionPreservedWith`. -/
structure ScrubPolicy where
  /-- Caller-saved GPRs that carry return values and are exempt from scrubbing (e.g. `[Reg.x0]`). -/
  retGprs    : List Reg := []
  /-- SIMD registers `V0..V31` that carry return values and are exempt from scrubbing. -/
  retVRegs   : List (BitVec 5) := []
  /-- When `true`, require condition flags (`PSTATE.NZCV`) to be scrubbed / secret-independent. -/
  scrubFlags : Bool := false
  /-- Number of scratch stack bytes below entry `sp` (`[s0.sp - stackBytes, s0.sp)`) to scrub
      (`0` disables stack-scratch checking). -/
  stackBytes : Nat := 0
  deriving DecidableEq, Repr, BEq

/-- Caller-saved GPRs under AAPCS64 (`X0..X17`, plus `X18` when `abi.x18 = .callerClobbered`). -/
def callerSavedGprs (abi : AbiPolicy) : List Reg :=
  let base := (List.range 18).map fun i => Reg.gpr (BitVec.ofNat 5 i)
  match abi.x18 with
  | .callerClobbered => base ++ [Reg.gpr 18#5]
  | .reserved => base

/-- Concrete 1-run zeroization predicate: on normal return from `s0` to `sf`, every non-return
    caller-saved GPR is `0`, `X30` (`lr`) equals the public entry link register `s0.readReg64 Reg.lr`,
    every non-return caller-saved SIMD register is `0` (and for callee-saved `V8..V15` not in
    `retVRegs`, the caller-saved upper 64 bits `[127:64]` are `0`), `FPCR` and `FPSR` are `0`,
    SVE upper `Z` lanes (`[2047:128]` for non-return `Z0..Z31`), predicates `P0..P15`, and `FFR`
    are `0`, flags are `PState.zero` when `scrubFlags = true`, and `[s0.sp - stackBytes, s0.sp)`
    is all zero bytes when `stackBytes > 0`. -/
def ScrubPolicy.ZeroScrubbed (pol : ScrubPolicy) (abi : AbiPolicy) (s0 sf : State) : Prop :=
  (∀ r ∈ callerSavedGprs abi, r ∉ pol.retGprs → sf.readReg64 r = 0#64) ∧
  sf.readReg64 Reg.lr = s0.readReg64 Reg.lr ∧
  (∀ i : Nat, i < 32 →
    let v := BitVec.ofNat 5 i
    v ∉ pol.retVRegs →
      if 8 ≤ i ∧ i ≤ 15 then (sf.readVReg128 v >>> 64) = 0#128
      else sf.readVReg128 v = 0#128) ∧
  sf.fpcr = 0#32 ∧
  sf.fpsr = 0#32 ∧
  (∀ i : Nat, i < 32 →
    let v := BitVec.ofNat 5 i
    v ∉ pol.retVRegs → sf.sve.zHigh.read v = 0#1920) ∧
  (∀ i : Nat, i < 16 → sf.sve.readPReg (BitVec.ofNat 4 i) = 0#256) ∧
  sf.sve.readFfr = 0#256 ∧
  (pol.scrubFlags = true → sf.pstate = PState.zero) ∧
  (pol.stackBytes > 0 →
    sf.mem.readBytes (s0.sp - BitVec.ofNat 64 pol.stackBytes) pol.stackBytes =
      List.replicate pol.stackBytes 0#8)

/-- Strengthen an `FnEncoding` with opt-in `ZeroScrubbed` post-return scrubbing so it composes
    directly with `ComputesCT`, `ComputesCTDeclass`, `ComputesCTRand`, `ComputesCTDeclassRand`,
    and all `ElfLib.*` wrappers without changing `pre` or `TotalOnSecrets`. -/
def FnEncoding.withZeroScrub {Layout Pub : Type} {Sec Out : Pub → Type}
    (pol : ScrubPolicy) (abi : AbiPolicy := .sysvPreserveTpidr)
    (enc : FnEncoding Layout Pub Sec Out) : FnEncoding Layout Pub Sec Out where
  validLayout := enc.validLayout
  pre         := enc.pre
  post        := fun loc p s out s0 sf =>
    enc.post loc p s out s0 sf ∗ ⌜pol.ZeroScrubbed abi s0 sf⌝

/-- Snapshot of all architectural state covered by `pol` at normal return, used for relational
    secret-independence (`ComputesCTNoResidue`) when a routine leaves public non-zero constants
    in scratch registers, `X30`, `FPCR`/`FPSR`, SVE state, or stack slots. -/
structure ResidueSnapshot where
  gprs       : List (BitVec 64)
  lr         : BitVec 64
  vregs      : List (BitVec 128)
  fpcr       : BitVec 32
  fpsr       : BitVec 32
  zHigh      : List (BitVec 1920)
  pregs      : List (BitVec 256)
  ffr        : BitVec 256
  flags      : Option PState
  stackBytes : List (BitVec 8)
  deriving DecidableEq, Repr, BEq

/-- Extract the `ResidueSnapshot` covered by `pol` and `abi` at return state `sf` from entry
    state `s0` (masking out return registers and callee-saved `D8..D15`). -/
def ScrubPolicy.snapshot (pol : ScrubPolicy) (abi : AbiPolicy) (s0 sf : State) :
    ResidueSnapshot where
  gprs := (callerSavedGprs abi).map fun r =>
    if pol.retGprs.contains r then 0#64 else sf.readReg64 r
  lr := sf.readReg64 Reg.lr
  vregs := (List.range 32).map fun i =>
    let v := BitVec.ofNat 5 i
    if pol.retVRegs.contains v then 0#128
    else if 8 ≤ i ∧ i ≤ 15 then sf.readVReg128 v >>> 64
    else sf.readVReg128 v
  fpcr := sf.fpcr
  fpsr := sf.fpsr
  zHigh := (List.range 32).map fun i =>
    let v := BitVec.ofNat 5 i
    if pol.retVRegs.contains v then 0#1920 else sf.sve.zHigh.read v
  pregs := (List.range 16).map fun i => sf.sve.readPReg (BitVec.ofNat 4 i)
  ffr := sf.sve.readFfr
  flags := if pol.scrubFlags then some sf.pstate else none
  stackBytes := if pol.stackBytes > 0 then
      sf.mem.readBytes (s0.sp - BitVec.ofNat 64 pol.stackBytes) pol.stackBytes
    else []

/-- Framed total-correctness, strict constant-time, and relational no-secret-residue subroutine
    judgment: in addition to `subroutine_ct_with`, requires a single secret-independent
    `exitResidue : ResidueSnapshot` shared across all secrets `s : Sec p` on normal return. -/
def subroutine_ct_no_residue_with {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel) (abi : AbiPolicy)
    (pol : ScrubPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.sp loc p →
    ∃ (trace : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus)
      (exitResidue : ResidueSnapshot),
      ∀ (s : Sec p) (R : SepProp) (s0 : State),
        CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
        envM.pubState s0 = envPub →
        (s0.mem ⊨ spec.pre (loc, ⟨p, s⟩) s0 ∗ R) →
        ModelStepReaches model envM oracle
          (fun sf tr =>
            SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R s0 sf ∧
            sf.status = exitStatus ∧
            (Returned s0 sf →
              model.Exit s0 sf ∧
              ExitEnv.ofState sf = exitEnv ∧
              pol.snapshot abi s0 sf = exitResidue) ∧
            ctTrace? tr = some trace)
          s0 []

/-- Non-vacuous strict constant-time and relational no-secret-residue judgment for a pure function
    `f` under `enc` and scrubbing policy `pol`. -/
def ComputesCTNoResidue {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (pol : ScrubPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv ∧
  subroutine_ct_no_residue_with model envM abi pol codeLoaded entry_pc enc.validLayout
    (enc.toSpec f) entryInv

/-! ## 7. Disjoint Negative Witnesses (`HasTraceDivergence`, `HitsVarTime`) -/

/-- First-stop traced execution under `model` and `envM`: steps while `¬ stop s` until reaching a
    state satisfying `stop`, accumulating `model.stepEffects` from prior history `hist`. -/
inductive StepsUntilTrace (model : LeakageModel) (envM : EnvModel) (oracle : envM.Oracle)
    (stop : State → Prop) : List Effect → State → State → List Effect → Prop where
  | done {hist : List Effect} {s : State} (hstop : stop s) :
      StepsUntilTrace model envM oracle stop hist s s []
  | step {hist : List Effect} {s1 s2 s3 : State} {tr : List Effect}
      (hnot : ¬ stop s1) (h1 : envM.step oracle hist s1 s2)
      (h2 : StepsUntilTrace model envM oracle stop
              (hist ++ model.stepEffects envM.prog s1 s2) s2 s3 tr) :
      StepsUntilTrace model envM oracle stop hist s1 s3
        (model.stepEffects envM.prog s1 s2 ++ tr)

/-- Negative witness for genuine trace divergence (excluding `.varTime`): two valid runs sharing a
    valid `oracle`, `CallEnv`, `envPub`, `Layout`, and `Pub` both reach their first
    `SubroutineStop` (at a non-executable return address when returning) with `.varTime`-free
    projected traces `t₁ ≠ t₂`. -/
def HasTraceDivergence {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (pre : Layout → (p : Pub) → Sec p → State → SepProp)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ (oracle : envM.Oracle) (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub)
    (s₁ s₂ : Sec p) (R₁ R₂ : SepProp) (st₁ st₂ sf₁ sf₂ : State)
    (tr₁ tr₂ t₁ t₂ : List Effect),
    envM.Valid oracle ∧
    validLayout cenv.sp loc p ∧
    CtEntryOk model codeLoaded entry_pc entryInv cenv st₁ ∧
    envM.pubState st₁ = envPub ∧
    (st₁.mem ⊨ pre loc p s₁ st₁ ∗ R₁) ∧
    CtEntryOk model codeLoaded entry_pc entryInv cenv st₂ ∧
    envM.pubState st₂ = envPub ∧
    (st₂.mem ⊨ pre loc p s₂ st₂ ∗ R₂) ∧
    StepsUntilTrace model envM oracle (SubroutineStop st₁) [] st₁ sf₁ tr₁ ∧
    StepsUntilTrace model envM oracle (SubroutineStop st₂) [] st₂ sf₂ tr₂ ∧
    (Returned st₁ sf₁ → envM.prog.fetchState sf₁ = none) ∧
    (Returned st₂ sf₂ → envM.prog.fetchState sf₂ = none) ∧
    ctTrace? tr₁ = some t₁ ∧ ctTrace? tr₂ = some t₂ ∧ t₁ ≠ t₂

/-- Negative witness for unmodeled / variable-time execution (`.varTime`): a single valid run
    reaches its first `SubroutineStop` (at a non-executable return address when returning) with
    `ctTrace? tr = none`. Kept separate from `HasTraceDivergence` so unmodeled instructions or
    syscalls are never conflated with secret-dependent trace differences. -/
def HitsVarTime {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (pre : Layout → (p : Pub) → Sec p → State → SepProp)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ (oracle : envM.Oracle) (cenv : CallEnv) (loc : Layout) (p : Pub)
    (s : Sec p) (R : SepProp) (st sf : State) (tr : List Effect),
    envM.Valid oracle ∧
    validLayout cenv.sp loc p ∧
    CtEntryOk model codeLoaded entry_pc entryInv cenv st ∧
    (st.mem ⊨ pre loc p s st ∗ R) ∧
    StepsUntilTrace model envM oracle (SubroutineStop st) [] st sf tr ∧
    (Returned st sf → envM.prog.fetchState sf = none) ∧
    ctTrace? tr = none

/-! ## 8. `ElfLib` Symbol-Level Constant-Time Wrappers -/

/-- `entry` is 4-byte aligned and its 4-byte instruction word `[entry, entry + 4)` lies inside a
    read-execute (`Perm.rx`) `PT_LOAD` segment of `img`. Prevents symbol-table entries pointing
    outside loaded code segments from being satisfied via synthetic caller-framed code. -/
def EntryInRx (img : ElfImage) (entry : BitVec 64) : Prop :=
  (entry &&& 3#64) = 0#64 ∧
  ∃ reg ∈ img.segments,
    reg.perm = Perm.rx ∧
    reg.start.toNat ≤ entry.toNat ∧
    entry.toNat + 4 ≤ reg.start.toNat + reg.bytes.length

namespace ElfLib

/-- Unique raw-name symbol `sym` across all `.symtab` entries in `lib` lies in a `Perm.rx` segment
    and satisfies `spec` in strict constant time. Fails closed if `sym` is missing or ambiguous. -/
def uniqueSubroutineCt {Layout Pub : Type} {Sec : Pub → Type}
    (lib : ElfLib) (model : LeakageModel) (envM : EnvModel) (sym : String)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findUniqueSymAddr? lib.bytes sym = some entry ∧
    EntryInRx img entry ∧
    subroutine_ct_with model envM abi (ElfCodeLoaded img) entry validLayout spec entryInv

/-- Unique raw-name symbol `sym` in `lib` lies in a `Perm.rx` segment and computes `f` under `enc`
    in strict constant time. -/
def computesCt {Layout Pub : Type} {Sec Out : Pub → Type}
    (lib : ElfLib) (model : LeakageModel) (envM : EnvModel) (sym : String)
    (f : (p : Pub) → Sec p → Out p) (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findUniqueSymAddr? lib.bytes sym = some entry ∧
    EntryInRx img entry ∧
    ComputesCT model envM (ElfCodeLoaded img) entry f enc abi entryInv

/-- Unique raw-name symbol `sym` in `lib` lies in a `Perm.rx` segment and computes `f` under `enc`
    in constant time up to static breakpoint-spliced declassification `leak`. -/
def computesCtDeclass {Layout Pub : Type} {Sec Out : Pub → Type}
    (lib : ElfLib) (model : LeakageModel) (envM : EnvModel) (sym : String)
    (f : (p : Pub) → Sec p → Out p)
    (leak : (p : Pub) → Sec p → List Declass)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findUniqueSymAddr? lib.bytes sym = some entry ∧
    EntryInRx img entry ∧
    ComputesCTDeclass model envM (ElfCodeLoaded img) entry f leak enc abi entryInv

/-- Unique raw-name symbol `sym` in `lib` lies in a `Perm.rx` segment and computes randomized
    `f p s r` using secret randomness `randBytes p r` from `SYS_getrandom` in strict constant
    time. -/
def computesCtRand {Layout Pub : Type} {Sec Rand Out : Pub → Type}
    (lib : ElfLib) (model : LeakageModel) (envM : EnvModel) (sym : String)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (f : (p : Pub) → Sec p → Rand p → Out p)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findUniqueSymAddr? lib.bytes sym = some entry ∧
    EntryInRx img entry ∧
    ComputesCTRand model envM (ElfCodeLoaded img) entry randBytes f enc abi entryInv

/-- Unique raw-name symbol `sym` in `lib` lies in a `Perm.rx` segment and computes randomized
    `f p s r` using secret randomness `randBytes p r` from `SYS_getrandom` in constant time up to
    static breakpoint-spliced declassification `leak p s r`. -/
def computesCtDeclassRand {Layout Pub : Type} {Sec Rand Out : Pub → Type}
    (lib : ElfLib) (model : LeakageModel) (envM : EnvModel) (sym : String)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (f : (p : Pub) → Sec p → Rand p → Out p)
    (leak : (p : Pub) → Sec p → Rand p → List Declass)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findUniqueSymAddr? lib.bytes sym = some entry ∧
    EntryInRx img entry ∧
    ComputesCTDeclassRand model envM (ElfCodeLoaded img) entry randBytes f leak enc abi entryInv

/-- Unique Rust v0 symbol with canonical `{:#}` demangled path `rustPath` in `lib` lies in a
    `Perm.rx` segment and computes `f` under `enc` in strict constant time. -/
def rustComputesCt {Layout Pub : Type} {Sec Out : Pub → Type}
    (lib : ElfLib) (model : LeakageModel) (envM : EnvModel) (rustPath : String)
    (f : (p : Pub) → Sec p → Out p) (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findRustSymAddr? lib.bytes rustPath = some entry ∧
    EntryInRx img entry ∧
    ComputesCT model envM (ElfCodeLoaded img) entry f enc abi entryInv

/-- Unique Rust v0 symbol with canonical `{:#}` demangled path `rustPath` in `lib` lies in a
    `Perm.rx` segment and computes `f` under `enc` in constant time up to static breakpoint-spliced
    declassification `leak`. -/
def rustComputesCtDeclass {Layout Pub : Type} {Sec Out : Pub → Type}
    (lib : ElfLib) (model : LeakageModel) (envM : EnvModel) (rustPath : String)
    (f : (p : Pub) → Sec p → Out p)
    (leak : (p : Pub) → Sec p → List Declass)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findRustSymAddr? lib.bytes rustPath = some entry ∧
    EntryInRx img entry ∧
    ComputesCTDeclass model envM (ElfCodeLoaded img) entry f leak enc abi entryInv

/-- Unique Rust v0 symbol with canonical `{:#}` demangled path `rustPath` in `lib` lies in a
    `Perm.rx` segment and computes randomized `f p s r` using secret randomness `randBytes p r`
    from `SYS_getrandom` in strict constant time. -/
def rustComputesCtRand {Layout Pub : Type} {Sec Rand Out : Pub → Type}
    (lib : ElfLib) (model : LeakageModel) (envM : EnvModel) (rustPath : String)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (f : (p : Pub) → Sec p → Rand p → Out p)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findRustSymAddr? lib.bytes rustPath = some entry ∧
    EntryInRx img entry ∧
    ComputesCTRand model envM (ElfCodeLoaded img) entry randBytes f enc abi entryInv

/-- Unique Rust v0 symbol with canonical `{:#}` demangled path `rustPath` in `lib` lies in a
    `Perm.rx` segment and computes randomized `f p s r` using secret randomness `randBytes p r`
    from `SYS_getrandom` in constant time up to static breakpoint-spliced declassification
    `leak p s r`. -/
def rustComputesCtDeclassRand {Layout Pub : Type} {Sec Rand Out : Pub → Type}
    (lib : ElfLib) (model : LeakageModel) (envM : EnvModel) (rustPath : String)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (f : (p : Pub) → Sec p → Rand p → Out p)
    (leak : (p : Pub) → Sec p → Rand p → List Declass)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysvPreserveTpidr)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findRustSymAddr? lib.bytes rustPath = some entry ∧
    EntryInRx img entry ∧
    ComputesCTDeclassRand model envM (ElfCodeLoaded img) entry randBytes f leak enc abi entryInv

end ElfLib

end Specs.Dsl

end
