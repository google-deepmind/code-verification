/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Linux.Effects
public import SpecsX86.Linux

/-!
# x86-64 Subroutine Constant-Time & Functional-Correctness Specs (`SpecsX86.Ct`, Experimental)

**Experimental:** Both Linux x86-64 (`EM_X86_64`) support and constant-time specifications
(`SpecsX86.Ct`, `Specs.Dsl.Ct`) are **experimental** and under active review; leakage contracts and
interfaces may change without notice. (The AArch64 core functional Spec DSL in `Specs.Dsl` is not
experimental.)

- **Role:** Opt-in x86-64 library specification vocabulary (`Lib::SpecsX86`, `Role::Spec`,
  `TrustCategory::CaseStudiesTcb`, `0` `Arm64` / `Specs` / `ProofLib` / `Iris` imports,
  `0` theorems). Isolated via `LIBRARY_SPEC_MODULES` so whole-process packages incur zero TCB
  expansion.
- **Purpose:** Expresses combined functional correctness and constant-time execution for an x86-64
  (System V AMD64) subroutine or raw assembly slice across explicit, vendor-neutral layers:
  1. **Hardware–software leakage contract (`LeakageModel`):** mandatory (no default argument)
     explicit choice starting with `.classicCt` (`LeakageModel.stepEffects .classicCt :=
     X86.stepEffects`), keeping the enum open for additive future hardware contracts (e.g.
     `.intelDoitOsEnabled`) without breaking callers. Does not model speculative/transient
     execution, data-memory-dependent prefetchers, DVFS, or physical (power/EM) side channels.
  2. **System V AMD64 call/exit frame & exclusive return-slot framing (`CallEnv`, `ExitEnv`,
     `CtEntryOk`):** enforces `(rsp &&& 0xF#64) = 8#64`, `rflags.df = false`,
     `(mxcsr &&& 0xFFFF0000#32) = 0#32`, preserves `fsBase`, `gsBase`, `rflags.df = false`, and
     `mxcsrCtrl := mxcsr &&& 0xFFC0#32` (excluding caller-saved `CF..OF` and sticky `MXCSR[5:0]`),
     and frames the caller return-address slot `(cenv.rsp ↦₆₄ cenv.retAddr)` exclusively via `∗`
     on entry and on normal return (`Returned`).
  3. **Environment nondeterminism (`EnvModel`, `AllocOracle`, `EnvModel.linuxAlloc`,
     `EnvModel.linuxAllocRand`):** couples public `SYS_mmap` (`9`) / `SYS_mremap` (`25`) placement
     across compared runs via Linux x86-64 syscall registers (`rax`, `rdi, rsi, rdx, r10, r8, r9`,
     masking unused `r8`/`r9` to `0#64`) over `Program.alloc` (or `Program.allocRand` when
     `SYS_getrandom` is also permitted), excluding I/O and filesystem syscalls while leaving
     `SYS_getrandom` strictly demonic inside `Step` (or secret-tape-coupled via `withRandTape`).
  4. **Pure-function encoding & full-domain realizability (`FnEncoding`, `TotalOnSecrets`):**
     enforces `(rsp &&& 0xF#64) = 8#64`, universally quantifies `retAddr` and `mxcsrCtrl` guarded
     by `(mxcsrCtrl &&& 0xFFC0#32) = mxcsrCtrl` (zeroing both `[31:16]` and `[5:0]` so
     `CallEnv.ofState s0 = cenv` is always satisfiable), and witnesses realizability disjoint
     from the return-address slot `[rsp, rsp + 8)`.
  5. **Strict CT (`subroutine_ct_with`, `subroutine_ct`, `ComputesCT`)** and **static
     breakpoint-splicing declassification (`Declass`, `ByteLoc`, `CutMap`, `DeclassReaches`,
     `subroutine_ct_declass_with`, `ComputesCTDeclass`):** `ByteLoc.read?`/`writeAt?` reject
     `.gpr .rsp`, `ByteLoc.writeAt?` and `DeclassReaches` carry call-entry `entryRsp` and reject
     any write overlapping `[entryRsp, entryRsp + 8)` mod `2^64`, and `condBranchInfo?` computes
     variable-length `nextRip := s.rip + BitVec.ofNat 64 insnLen` and `takenTarget := nextRip + disp`.
  6. **Disjoint negative witnesses (`HasTraceDivergence`, `HitsVarTime`)** and **`ElfLib`
     symbol-level wrappers (`EntryInRx` with 1-byte alignment)**.
-/

set_option autoImplicit false

@[expose] public section

namespace SpecsX86

open AsmCore (Perm ExecStatus)
open AsmCore.Process X86 X86.Process
open scoped SpecsX86

/-! ## 1. Hardware–Software Leakage Contract (`LeakageModel`) -/

/-- Explicit sequential x86-64 leakage contract (intentionally given no default value on CT
    judgments so every theorem statement visibly states its hardware timing assumption). Does not
    model speculative/transient execution, data-memory-dependent prefetchers, DVFS, or physical
    (power/EM) side channels. -/
inductive LeakageModel where
  /-- Vendor-neutral (Intel + AMD), stock-Linux classic sequential cryptographic constant-time
      contract backed directly by `X86.stepEffects`: retains `rip`, conditional branch outcomes,
      memory read/write addresses and widths, integer division operands (`.divOp`), timing-relevant
      data-dependent operands (`.nonDit`), and syscall metadata (`.svcObs` / `.syscall`), while
      failing closed on `.varTime` (scalar FP, `STMXCSR`/`LDMXCSR`, and unmodeled instructions or
      syscalls). -/
  | classicCt
  deriving DecidableEq, Repr, BEq

/-- Entry obligation on machine state `s0` for `model`. -/
def LeakageModel.Entry (model : LeakageModel) (_s0 : State) : Prop :=
  match model with
  | .classicCt => True

/-- Normal-return obligation between entry state `s0` and return state `sf` for `model`. -/
def LeakageModel.Exit (model : LeakageModel) (_s0 _sf : State) : Prop :=
  match model with
  | .classicCt => True

/-- Single-step observable effects emitted by transition `s → s'` under `model`. -/
def LeakageModel.stepEffects (model : LeakageModel) (prog : Program) (s s' : State) :
    List Effect :=
  match model with
  | .classicCt => X86.stepEffects prog s s'

/-! ## 2. Public Call/Exit Environment & Raw Code Loading -/

/-- Public System V AMD64 calling-frame values that may legitimately influence a subroutine's
    effect trace: stack pointer `rsp` (stack-slot addresses), caller return address `retAddr`
    stored at `[rsp, rsp + 8)`, TLS/segment bases `fsBase` and `gsBase`, `MXCSR` control bits
    `mxcsrCtrl = mxcsr &&& 0xFFC0#32`, and the hardware/OS CPU feature profile `cpu`. Unlisted
    registers (`rbx, rbp, r12..r15`, `xmm0..xmm15`, status flags `CF..OF`, sticky `MXCSR[5:0]`)
    and caller frame memory are NOT fixed, so a subroutine cannot leak them either. -/
structure CallEnv where
  rsp       : BitVec 64
  retAddr   : BitVec 64
  fsBase    : BitVec 64
  gsBase    : BitVec 64
  mxcsrCtrl : BitVec 32
  cpu       : CpuProfile := CpuProfile.baseline
  deriving DecidableEq, Repr, BEq

/-- Extract the public `CallEnv` from a machine state (`retAddr` is read from `[rsp, rsp + 8)`). -/
def CallEnv.ofState (s : State) : CallEnv where
  rsp       := s.readReg64 .rsp
  retAddr   := s.mem.read64 (s.readReg64 .rsp)
  fsBase    := s.fsBase
  gsBase    := s.gsBase
  mxcsrCtrl := s.mxcsr &&& mxcsrCtrlMask
  cpu       := s.cpu

/-- Calling-frame compatibility with System V AMD64 entry alignment (`rsp % 16 = 8`), valid
    `MXCSR` control bits (`(mxcsrCtrl &&& 0xFFC0#32) = mxcsrCtrl`, ensuring both reserved
    `[31:16]` and sticky `[5:0]` bits are zero), and valid CPU feature profile (`cpu.Valid`). -/
def LeakageModel.CallEnvOk (_model : LeakageModel) (cenv : CallEnv) : Prop :=
  (cenv.rsp &&& 0xF#64) = 8#64 ∧
  (cenv.mxcsrCtrl &&& mxcsrCtrlMask) = cenv.mxcsrCtrl ∧
  cenv.cpu.Valid

/-- Public calling-frame fields pinned at normal return so sequential constant-time calls compose
    without carrying secret-dependent `fsBase`, `gsBase`, `DF`, or `MXCSR[15:6]` control state into
    the caller. (`rip` and `rsp = s0.rsp + 8` are already pinned by `Returned`, and caller-saved
    arithmetic flags `CF..OF` and sticky `MXCSR[5:0]` are excluded.) -/
structure ExitEnv where
  fsBase    : BitVec 64
  gsBase    : BitVec 64
  df        : Bool
  mxcsrCtrl : BitVec 32
  deriving DecidableEq, Repr, BEq

/-- Extract the public `ExitEnv` from a machine state. -/
def ExitEnv.ofState (s : State) : ExitEnv where
  fsBase    := s.fsBase
  gsBase    := s.gsBase
  df        := s.rflags.df
  mxcsrCtrl := s.mxcsr &&& mxcsrCtrlMask

/-- Combined entry conditions for a constant-time x86-64 subroutine call at `entry_rip` under
    `cenv`. -/
def CtEntryOk (model : LeakageModel) (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (entryInv : State → Prop) (cenv : CallEnv) (s0 : State) : Prop :=
  SysvEntry s0 entry_rip ∧
  CallEnv.ofState s0 = cenv ∧
  model.Entry s0 ∧
  entryInv s0 ∧
  codeLoaded s0.mem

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
  /-- Underlying x86-64 program (used for instruction fetch and effect extraction). -/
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

/-- Extract `LinuxVmPub` from a Linux x86-64 machine state. -/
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

/-- Public inputs visible to an allocator oracle at a Linux x86-64 `SYS_mmap` (`9`) or
    `SYS_mremap` (`25`) step (never memory byte contents or unrelated registers). -/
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

/-- Build an `AllocQuery` from the accumulated effect trace and current Linux x86-64 syscall entry
    state (`rax` = nr, `rdi, rsi, rdx, r10, r8, r9` = args). Unused argument registers (`r9` on
    `SYS_mremap`, `r8` on anonymous `SYS_mmap` and non-fixed `SYS_mremap`) are masked to `0#64` so
    an oracle cannot branch on dead scratch registers (matching `X86.linuxSvcEffects`). -/
def AllocQuery.ofState (tr : List Effect) (s : State) : AllocQuery :=
  let nr := s.readReg64 .rax
  let a3 := s.readReg64 .r10
  { hist         := ctHistory tr
    perm         := fun a => s.mem.perm a
    isAnon       := fun a => s.mem.isAnon a
    physMemAvail := s.os.physMemAvail
    rlimits      := s.os.rlimits
    totalVm      := s.os.totalVm
    dataVm       := s.os.dataVm
    isStackByte  := s.os.isStackByte
    nr           := nr
    a0           := s.readReg64 .rdi
    a1           := s.readReg64 .rsi
    a2           := s.readReg64 .rdx
    a3           := a3
    a4           :=
      if (nr == __NR_mmap && (a3 &&& 0x20#64) == 0#64) ||
         (nr == __NR_mremap && (a3 &&& 2#64) != 0#64) then
        s.readReg64 .r8
      else 0#64
    a5           := if nr == __NR_mmap then s.readReg64 .r9 else 0#64 }

/-- Outcome selector pinning a single branch of `SYS_mmap` or `SYS_mremap` directly against
    `Step Program.alloc` without duplicating syscall semantics. -/
inductive AllocOutcome where
  | ret (rax : BitVec 64)
  | oom
  | trap
  deriving DecidableEq, Repr, BEq

/-- Whether post-state `s'` matches the allocator outcome `o`. -/
def AllocOutcome.Matches : AllocOutcome → State → Prop
  | .ret rax, s' => s'.status = .Running ∧ s'.readReg64 .rax = rax
  | .oom,     s' => s'.status = .OutOfMemory
  | .trap,    s' => ∃ msg, s'.status = .Exception msg

/-- True when `s` is about to execute `SYS_mmap` (`9`) or `SYS_mremap` (`25`) via `SYSCALL`. -/
def isAllocSvc (prog : Program) (s : State) : Bool :=
  match prog.fetchMem s.mem s.rip with
  | some (.syscall, _) =>
      let nr := s.readReg64 .rax
      nr == __NR_mmap || nr == __NR_mremap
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

/-- Linux x86-64 virtual-memory allocator environment model (`Program.alloc`: `brk`, `mmap`,
    `munmap`, `mprotect`, `mremap`, `madvise` — excluding `write`, `writev`, filesystem, and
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

/-- Linux x86-64 virtual-memory allocator plus kernel randomness environment model
    (`Program.allocRand`: `brk`, `mmap`, `munmap`, `mprotect`, `mremap`, `madvise`, and
    `getrandom` — excluding `write`, `writev`, and filesystem syscalls). `SYS_mmap` and
    `SYS_mremap` placement are coupled via `AllocOracle`, while `SYS_getrandom` remains strictly
    demonic (or coupled to a secret tape via `EnvModel.withRandTape`). -/
def EnvModel.linuxAllocRand : EnvModel where
  prog     := Program.allocRand
  Oracle   := AllocOracle
  Valid    := AllocOracle.Valid
  PubState := LinuxVmPub
  pubState := LinuxVmPub.ofState
  step     := fun oracle tr s s' =>
    Step Program.allocRand s s' ∧
    (isAllocSvc Program.allocRand s = true → (oracle (AllocQuery.ofState tr s)).Matches s')

/-- True when `s` is about to execute `SYS_getrandom` (`318`) via `SYSCALL`. -/
def isGetrandomSvc (prog : Program) (s : State) : Bool :=
  match prog.fetchMem s.mem s.rip with
  | some (.syscall, _) => s.readReg64 .rax == __NR_getrandom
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
    `[rdi, rdi + ret.toNat)`. Error/trap outcomes (`ret.msb = true` or `s'.status ≠ .Running`) are
    left unconstrained; if `tape` lacks enough bytes, the constraint is `False`. -/
def getrandomMatchesTape (tape : List (BitVec 8)) (tr : List Effect) (s s' : State) : Prop :=
  let buf := s.readReg64 .rdi
  let ret := s'.readReg64 .rax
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

/-- Framed total-correctness and strict constant-time x86-64 subroutine judgment (zero
    declassification).

    For every valid environment oracle, public calling frame `cenv`, public environment state
    `envPub`, valid machine layout `loc` (constrained only by `cenv.rsp`), and logical public input
    `p`, there exist a single projected trace `trace`, normal-return `exitEnv`, and terminal
    `exitStatus` shared by *every* secret `s : Sec p`, every caller frame `R`, every matching entry
    state `s0` (with exclusive return-slot framing `(cenv.rsp ↦₆₄ cenv.retAddr)`), and every
    remaining nondeterministic choice (such as `SYS_getrandom` bytes), with zero `.varTime`
    events. -/
def subroutine_ct_with {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.rsp loc p →
    ∃ (trace : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus),
      ∀ (s : Sec p) (R : SepProp) (s0 : State),
        CtEntryOk model codeLoaded entry_rip entryInv cenv s0 →
        envM.pubState s0 = envPub →
        (s0.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ spec.pre (loc, ⟨p, s⟩) s0 ∗ R) →
        ModelStepReaches model envM oracle
          (fun sf tr =>
            SubroutineOutcomeWith abi spec cenv.retAddr (loc, ⟨p, s⟩) R s0 sf ∧
            sf.status = exitStatus ∧
            (Returned cenv.retAddr s0 sf → model.Exit s0 sf ∧ ExitEnv.ofState sf = exitEnv) ∧
            ctTrace? tr = some trace)
          s0 []

/-- Standard Linux System V AMD64 strict constant-time subroutine judgment under `AbiPolicy.sysv`
    and `WellFormedEntry`. -/
def subroutine_ct {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec)) : Prop :=
  subroutine_ct_with model envM .sysv codeLoaded entry_rip validLayout spec WellFormedEntry

/-! ## 5. Pure-Function Encoding, `TotalOnSecrets`, & `ComputesCT` -/

/-- Encoding of a pure Lean function `f : (p : Pub) → Sec p → Out p` into x86-64 registers and
    memory, separating machine-level `Layout` (buffer pointers, alignment, aliasing mode) from the
    logical public input `Pub` so `f` stays free of machine details. `validLayout` receives only
    the entry stack pointer `rsp` (for stack-headroom/disjointness bounds) and cannot constrain
    `retAddr`, `fsBase`, `gsBase`, or `mxcsrCtrl`. -/
structure FnEncoding (Layout Pub : Type) (Sec Out : Pub → Type) where
  validLayout : BitVec 64 → Layout → Pub → Prop := fun _ _ _ => True
  pre         : Layout → (p : Pub) → Sec p → State → SepProp
  post        : Layout → (p : Pub) → Sec p → Out p → State → State → SepProp

/-- Convert a pure function `f` and its machine encoding `enc` into a total, normally-returning
    `Spec (Layout × Sigma Sec)` (`onPanic`, `onExit`, and `onOom` are all `⌜False⌝`). -/
def FnEncoding.toSpec {Layout Pub : Type} {Sec Out : Pub → Type}
    (f : (p : Pub) → Sec p → Out p)
    (enc : FnEncoding Layout Pub Sec Out) : Spec (Layout × Sigma Sec) where
  pre  := fun x s0 => enc.pre x.1 x.2.1 x.2.2 s0
  post := fun x s0 sf => enc.post x.1 x.2.1 x.2.2 (f x.2.1 x.2.2) s0 sf

/-- Full-domain realizability (non-vacuity) for `enc`:
    1. Non-emptiness: `Pub` is nonempty, every secret fiber `Sec p` is nonempty, and `envM.Valid`
       is inhabited by at least one oracle.
    2. Every public input `p : Pub` admits a SysV-aligned entry stack pointer `rsp`
       (`(rsp &&& 0xF#64) = 8#64`) and layout `loc` satisfying `enc.validLayout rsp loc p`.
    3. For every such `(rsp, loc, p)`, there exist TLS/segment bases `fsBase`, `gsBase` and a
       public environment state `envPub` under which every return address `retAddr`, every valid
       `MXCSR` control mask `mxcsrCtrl` (`(mxcsrCtrl &&& 0xFFC0#32) = mxcsrCtrl`, zeroing both
       reserved `[31:16]` and sticky `[5:0]` bits so `CallEnv.ofState s0 = cenv` is always
       satisfiable), and every secret `s : Sec p` have a realizable entry state whose `enc.pre` is
       disjoint from the caller return-address slot `[rsp, rsp + 8)`.
    4. Fiber uniformity: for every `(cenv, envPub, loc, p)` realizing some secret `s₁ : Sec p`,
       every secret `s₂ : Sec p` is realizable under the same `(cenv, envPub, loc, p)`. -/
def FnEncoding.TotalOnSecrets {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (enc : FnEncoding Layout Pub Sec Out)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  Nonempty Pub ∧
  (∀ p : Pub, Nonempty (Sec p)) ∧
  (∃ oracle : envM.Oracle, envM.Valid oracle) ∧
  (∀ p : Pub, ∃ rsp loc, (rsp &&& 0xF#64) = 8#64 ∧ enc.validLayout rsp loc p) ∧
  (∀ rsp loc p, (rsp &&& 0xF#64) = 8#64 → enc.validLayout rsp loc p →
    ∃ (fsBase gsBase : BitVec 64) (cpu : CpuProfile) (envPub : envM.PubState),
      cpu.Valid ∧
      ∀ (retAddr : BitVec 64) (mxcsrCtrl : BitVec 32),
        (mxcsrCtrl &&& mxcsrCtrlMask) = mxcsrCtrl →
        ∀ (s : Sec p), ∃ (s0 : State) (R : SepProp),
          CtEntryOk model codeLoaded entry_rip entryInv
            ⟨rsp, retAddr, fsBase, gsBase, mxcsrCtrl, cpu⟩ s0 ∧
          envM.pubState s0 = envPub ∧
          (s0.mem ⊨ (rsp ↦₆₄ retAddr) ∗ enc.pre loc p s s0 ∗ R)) ∧
  (∀ cenv envPub loc p (s₁ : Sec p) R₁ s0₁,
    enc.validLayout cenv.rsp loc p →
    CtEntryOk model codeLoaded entry_rip entryInv cenv s0₁ →
    envM.pubState s0₁ = envPub →
    (s0₁.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ enc.pre loc p s₁ s0₁ ∗ R₁) →
    ∀ (s₂ : Sec p), ∃ (s0₂ : State) (R₂ : SepProp),
      CtEntryOk model codeLoaded entry_rip entryInv cenv s0₂ ∧
      envM.pubState s0₂ = envPub ∧
      (s0₂.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ enc.pre loc p s₂ s0₂ ∗ R₂))

/-- The x86-64 subroutine at `entry_rip` (with `codeLoaded`) is non-vacuously realizable
    (`TotalOnSecrets`), always returns normally, computes the pure function
    `f : (p : Pub) → Sec p → Out p` under `enc`, preserves `abi` and any disjoint caller frame,
    and executes in strict constant time with respect to `Sec p` under `model` and `envM`. -/
def ComputesCT {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysv)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  enc.TotalOnSecrets model envM codeLoaded entry_rip entryInv ∧
  subroutine_ct_with model envM abi codeLoaded entry_rip enc.validLayout (enc.toSpec f) entryInv

/-! ## 6. Declassification via Static Breakpoint Splicing (`ComputesCTDeclass`) -/

/-- Specification-level declassified value permitted to influence subsequent control flow or
    memory addresses. -/
inductive Declass where
  | bit   (b : Bool)
  | bytes (bs : List (BitVec 8))
  deriving DecidableEq, Repr, BEq

/-- Concrete x86-64 data location holding a declassified byte slice: a general-purpose register
    (never `.rsp`), a 128-bit XMM register `xmm0..xmm15`, or a readable and writable
    (non-executable) memory range `[s.readReg64 base + off, +len)`. -/
inductive ByteLoc where
  | gpr    (r : Reg64)
  | xmm    (r : XmmReg)
  | memReg (base : Reg64) (off : BitVec 64)
  deriving DecidableEq, Repr, BEq

/-- Extract the low `len` bytes of a bitvector in little-endian order. -/
def bvToLeBytes {w : Nat} (v : BitVec w) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => v.truncate 8 :: bvToLeBytes (v >>> 8) n

/-- Overwrite the low `bs.length` bytes of `v` with `bs` (little-endian), preserving upper bits. -/
def bvWriteLeBytes {w : Nat} (v : BitVec w) : List (BitVec 8) → BitVec w
  | [] => v
  | b :: rest => (bvWriteLeBytes (v >>> 8) rest <<< 8) ||| b.zeroExtend w

/-- True when the byte range `[addr, addr + len)` (wrapping modulo `2^64`) overlaps the 8-byte
    call-entry return-address slot `[entryRsp, entryRsp + 8)` (modulo `2^64`). -/
def overlapsReturnSlot (entryRsp addr : BitVec 64) (len : Nat) : Bool :=
  (List.range 8).any fun k =>
    ((entryRsp + BitVec.ofNat 64 k) - addr).toNat < len

/-- Read `len` bytes from `loc` in `s`, failing closed (`none`) on `.gpr .rsp`, width overflow,
    or non-read-write memory. -/
def ByteLoc.read? (s : State) (loc : ByteLoc) (len : Nat) : Option (List (BitVec 8)) :=
  match loc with
  | .gpr r =>
      if r != .rsp && len ≤ 8 then some (bvToLeBytes (s.readReg64 r) len) else none
  | .xmm r =>
      if len ≤ 16 then some (bvToLeBytes (s.readXmm r) len) else none
  | .memReg base off =>
      let addr := s.readReg64 base + off
      if s.mem.canRead addr len && s.mem.canWrite addr len then
        some (s.mem.readBytes addr len)
      else none

/-- Overwrite `loc` in `s` with `bs`, resolving `ByteLoc.memReg` base addresses from `addrState`,
    failing closed (`none`) on `.gpr .rsp`, width overflow, non-read-write (including executable)
    memory, or any memory write overlapping the call-entry return-address slot
    `[entryRsp, entryRsp + 8)` modulo `2^64` (regardless of base register). Never modifies `rip`,
    `rsp`, or `status`. -/
def ByteLoc.writeAt? (entryRsp : BitVec 64) (addrState s : State)
    (loc : ByteLoc) (bs : List (BitVec 8)) : Option State :=
  match loc with
  | .gpr r =>
      if r != .rsp && bs.length ≤ 8 then
        some (s.writeReg64 r (bvWriteLeBytes (s.readReg64 r) bs))
      else none
  | .xmm r =>
      if bs.length ≤ 16 then
        some (s.writeXmm r (bvWriteLeBytes (s.readXmm r) bs))
      else none
  | .memReg base off =>
      let addr := addrState.readReg64 base + off
      if !overlapsReturnSlot entryRsp addr bs.length &&
         s.mem.canRead addr bs.length && s.mem.canWrite addr bs.length then
        some (s.setMem (s.mem.writeBytes addr bs))
      else none

/-- Overwrite `loc` in `s` with `bs`, rejecting `.gpr .rsp`, width overflow, non-read-write
    memory, and any write overlapping `[entryRsp, entryRsp + 8)` modulo `2^64`. -/
def ByteLoc.write? (entryRsp : BitVec 64) (s : State) (loc : ByteLoc) (bs : List (BitVec 8)) :
    Option State :=
  ByteLoc.writeAt? entryRsp s s loc bs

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
    resolving all `ByteLoc.memReg` addresses from the pre-splice state `s`, rejecting writes that
    touch `.gpr .rsp` or overlap `[entryRsp, entryRsp + 8)` modulo `2^64`, and leaving all other
    state untouched. -/
def spliceCopies? (entryRsp : BitVec 64) (s : State) (copies : List SliceCopy)
    (bs : List (BitVec 8)) : Option State :=
  if copies.isEmpty then none
  else
    copies.foldlM (fun acc c =>
      if 0 < c.len && c.srcOff + c.len ≤ bs.length then
        c.loc.writeAt? entryRsp s acc ((bs.drop c.srcOff).take c.len)
      else none) s

/-- Static declassification action attached to an instruction address in a `CutMap`. -/
inductive CutTarget where
  /-- Conditional branch (`Jcc rel8/rel32`): declassifies only the 1-bit branch outcome
      (`taken = (b != invert)`), without exposing the full `RFLAGS` register. -/
  | branch (invert : Bool)
  /-- Literal byte-slice copies of a `Declass.bytes` value (handles a value simultaneously live in
      multiple locations, e.g. a stack slot and a register). -/
  | value (copies : List SliceCopy)
  deriving DecidableEq, Repr, BEq

/-- Static table of declassification breakpoints for a binary (fixed once per subroutine, outside
    all public inputs, secrets, and declassified values). -/
abbrev CutMap := List (BitVec 64 × CutTarget)

/-- Look up the first `CutTarget` registered at `rip`. -/
def CutMap.lookup (sites : CutMap) (rip : BitVec 64) : Option CutTarget :=
  (sites.find? fun entry => entry.1 == rip).map Prod.snd

/-- For a conditional branch instruction (`Jcc rel8/rel32`), return
    `(actualTaken, nextRip, takenTarget)` where `nextRip = s.rip + BitVec.ofNat 64 insnLen` and
    `takenTarget = nextRip + disp`. Returns `none` for all other instructions. -/
def condBranchInfo? (s : State) (inst : Instr) (insnLen : Nat) :
    Option (Bool × BitVec 64 × BitVec 64) :=
  match inst with
  | .jccRel cc disp =>
      let nextRip := s.rip + BitVec.ofNat 64 insnLen
      some (evalCond cc s.rflags, nextRip, nextRip + disp)
  | _ => none

/-- Effects emitted by a conditional branch instruction with outcome `taken` under `model`.
    Agrees with `model.stepEffects` on `.jccRel` whenever `taken` equals the actual branch
    condition. -/
def forcedBranchEffects (model : LeakageModel) (s : State) (taken : Bool) : List Effect :=
  match model with
  | .classicCt => [Effect.pc s.rip, Effect.branch taken]

/-- Demonic traced reachability with static declassification breakpoints `sites` and call-entry
    stack pointer `entryRsp` (fixed from call entry `s0.readReg64 .rsp`, never updated as `s.rsp`
    moves):
    - `splice = false` (real run): each visit to a `rip` in `sites` checks that the machine holds
      (or branches according to) the head of `leaks`, consumes it, and executes the real step.
    - `splice = true` (self-simulated dummy run): each visit to a `rip` in `sites` consumes the
      head of `leaks`, splices its literal bytes (rejecting `.gpr .rsp` and writes overlapping
      `[entryRsp, entryRsp + 8)`) or forces the conditional branch outcome, and resumes execution
      with all other registers and memory bytes left untouched.
    - `here` requires the entire `leaks` sequence to have been consumed (`[]`). -/
inductive DeclassReaches (model : LeakageModel) (envM : EnvModel) (oracle : envM.Oracle)
    (entryRsp : BitVec 64) (sites : CutMap) (splice : Bool) (done : State → List Effect → Prop) :
    List Declass → State → List Effect → Prop where
  | here {s : State} {tr : List Effect} (hdone : done s tr) :
      DeclassReaches model envM oracle entryRsp sites splice done [] s tr
  | stepNormal {leaks : List Declass} {s : State} {tr : List Effect}
      (hrun : s.status = .Running)
      (hnoCut : sites.lookup s.rip = none)
      (hprog : ∃ s', envM.step oracle tr s s')
      (hnext : ∀ s', envM.step oracle tr s s' →
        DeclassReaches model envM oracle entryRsp sites splice done leaks s'
          (tr ++ model.stepEffects envM.prog s s')) :
      DeclassReaches model envM oracle entryRsp sites splice done leaks s tr
  | stepValue {bs : List (BitVec 8)} {rest : List Declass} {s sCut : State} {tr : List Effect}
      {copies : List SliceCopy}
      (hrun : s.status = .Running)
      (hcut : sites.lookup s.rip = some (.value copies))
      (hact : if splice then spliceCopies? entryRsp s copies bs = some sCut
              else checkCopies s copies bs = true ∧ sCut = s)
      (hprog : ∃ s', envM.step oracle tr sCut s')
      (hnext : ∀ s', envM.step oracle tr sCut s' →
        DeclassReaches model envM oracle entryRsp sites splice done rest s'
          (tr ++ model.stepEffects envM.prog sCut s')) :
      DeclassReaches model envM oracle entryRsp sites splice done (.bytes bs :: rest) s tr
  | stepBranch {b : Bool} {rest : List Declass} {s : State} {tr : List Effect}
      {invert actual : Bool} {inst : Instr} {insnLen : Nat} {nextRip takenTarget : BitVec 64}
      (hrun : s.status = .Running)
      (hcut : sites.lookup s.rip = some (.branch invert))
      (hfetch : envM.prog.fetchMem s.mem s.rip = some (inst, insnLen))
      (hbr : condBranchInfo? s inst insnLen = some (actual, nextRip, takenTarget))
      (hchk : splice = false → actual = (b != invert))
      (hnext :
        let taken := b != invert
        let s' := s.setRip (if taken then takenTarget else nextRip)
        DeclassReaches model envM oracle entryRsp sites splice done rest s'
          (tr ++ forcedBranchEffects model s taken)) :
      DeclassReaches model envM oracle entryRsp sites splice done (.bit b :: rest) s tr

/-- Framed total-correctness and constant-time x86-64 subroutine judgment with explicit
    declassification via static breakpoint splicing.

    There exists a single static `sites : CutMap` (independent of `oracle`, `cenv`, `loc`, `p`, and
    `s`) such that for every realized declassification sequence `vs = leak p s`, there is a single
    projected trace `trace`, `exitEnv`, and `exitStatus` where:
    1. Every real run on any `s` with `leak p s = vs` satisfies `spec` (with exclusive return-slot
       framing `(cenv.rsp ↦₆₄ cenv.retAddr)`), finishes with `exitStatus`, matches `vs` at `sites`,
       and emits `trace` (with zero `.varTime` events).
    2. Every dummy secret `s₀ : Sec p` (regardless of `leak p s₀`), when executed with `vs` spliced
       in at `sites` (guarded against overwriting `.gpr .rsp` or `[cenv.rsp, cenv.rsp + 8)`),
       stops at `SubroutineStop cenv.retAddr` with the exact same `exitStatus`, `model.Exit`,
       `ExitEnv`, and `trace`. -/
def subroutine_ct_declass_with {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (leak : (p : Pub) → Sec p → List Declass)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ (sites : CutMap),
    ∀ (oracle : envM.Oracle), envM.Valid oracle →
    ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
      validLayout cenv.rsp loc p →
      ∀ (vs : List Declass), (∃ s : Sec p, leak p s = vs) →
        ∃ (trace : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus),
          (∀ (s : Sec p) (R : SepProp) (st : State),
            leak p s = vs →
            CtEntryOk model codeLoaded entry_rip entryInv cenv st →
            envM.pubState st = envPub →
            (st.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ spec.pre (loc, ⟨p, s⟩) st ∗ R) →
            DeclassReaches model envM oracle cenv.rsp sites false
              (fun sf tr =>
                SubroutineOutcomeWith abi spec cenv.retAddr (loc, ⟨p, s⟩) R st sf ∧
                sf.status = exitStatus ∧
                (Returned cenv.retAddr st sf → model.Exit st sf ∧ ExitEnv.ofState sf = exitEnv) ∧
                ctTrace? tr = some trace)
              vs st []) ∧
          (∀ (s₀ : Sec p) (R₀ : SepProp) (st₀ : State),
            CtEntryOk model codeLoaded entry_rip entryInv cenv st₀ →
            envM.pubState st₀ = envPub →
            (st₀.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ spec.pre (loc, ⟨p, s₀⟩) st₀ ∗ R₀) →
            DeclassReaches model envM oracle cenv.rsp sites true
              (fun sf₀ tr₀ =>
                SubroutineStop cenv.retAddr st₀ sf₀ ∧
                sf₀.status = exitStatus ∧
                (Returned cenv.retAddr st₀ sf₀ →
                  model.Exit st₀ sf₀ ∧ ExitEnv.ofState sf₀ = exitEnv) ∧
                ctTrace? tr₀ = some trace)
              vs st₀ [])

/-- The x86-64 subroutine at `entry_rip` is non-vacuously realizable (`TotalOnSecrets`), computes
    `f` under `enc`, and is constant-time in `Sec p` up to explicitly declassifying the sequence
    `leak p s` at a static set of binary cut sites. -/
def ComputesCTDeclass {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (leak : (p : Pub) → Sec p → List Declass)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysv)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  enc.TotalOnSecrets model envM codeLoaded entry_rip entryInv ∧
  subroutine_ct_declass_with model envM abi codeLoaded entry_rip enc.validLayout
    (enc.toSpec f) leak entryInv

/-! ## 6b. Secret Randomness Tapes (`ComputesCTRand`, `ComputesCTDeclassRand`) -/

/-- Strict constant-time x86-64 subroutine judgment for probabilistic/randomized functions drawing
    secret coins via `SYS_getrandom` from a secret randomness tape `randBytes p r`:
    for every valid public oracle, `cenv`, `envPub`, `loc`, and `p`, there is a single projected
    trace `trace`, `exitEnv`, and `exitStatus` shared across *every* secret input `s : Sec p` and
    *every* secret randomness `r : Rand p`. -/
def subroutine_ct_rand_with {Layout Pub : Type} {Sec Rand : Pub → Type}
    (model : LeakageModel) (envM : EnvModel) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (spec : Spec (Layout × (p : Pub) × Sec p × Rand p))
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.rsp loc p →
    ∃ (trace : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus),
      ∀ (s : Sec p) (r : Rand p) (R : SepProp) (s0 : State),
        CtEntryOk model codeLoaded entry_rip entryInv cenv s0 →
        envM.pubState s0 = envPub →
        (s0.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ spec.pre (loc, ⟨p, s, r⟩) s0 ∗ R) →
        ModelStepReaches model (envM.withRandTape (randBytes p r)) oracle
          (fun sf tr =>
            SubroutineOutcomeWith abi spec cenv.retAddr (loc, ⟨p, s, r⟩) R s0 sf ∧
            sf.status = exitStatus ∧
            (Returned cenv.retAddr s0 sf → model.Exit s0 sf ∧ ExitEnv.ofState sf = exitEnv) ∧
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

/-- Non-vacuous strict constant-time judgment for a randomized x86-64 subroutine computing `f p s r`
    using secret randomness `randBytes p r` from `SYS_getrandom`. Requires `∀ p, Nonempty (Rand p)`
    alongside `enc.TotalOnSecrets` so the secret-randomness domain cannot be empty. -/
def ComputesCTRand {Layout Pub : Type} {Sec Rand Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (f : (p : Pub) → Sec p → Rand p → Out p)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysv)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  (∀ p : Pub, Nonempty (Rand p)) ∧
  enc.TotalOnSecrets model envM codeLoaded entry_rip entryInv ∧
  subroutine_ct_rand_with model envM abi codeLoaded entry_rip enc.validLayout
    randBytes (enc.toRandSpec f) entryInv

/-- Constant-time x86-64 subroutine judgment with static breakpoint-splicing declassification for
    probabilistic / hedged operations (e.g. hedged ML-DSA signing with rejection sampling, CSPRNG
    ECDSA) drawing secret randomness `randBytes p r` from `SYS_getrandom`.

    Both the real secret `s : Sec p` AND the randomness `r : Rand p` are secret:
    1. Every real run on `(s, r)` with `leak p s r = vs` executes under
       `envM.withRandTape (randBytes p r)`, satisfies `spec`, matches `vs` at `sites`, and emits
       `trace`.
    2. Every dummy pair `(s₀ : Sec p, r₀ : Rand p)` (regardless of `leak p s₀ r₀`), when executed
       under `envM.withRandTape (randBytes p r₀)` with `vs` spliced in at `sites`, stops at
       `SubroutineStop cenv.retAddr` with the exact same `exitStatus`, `model.Exit`, `ExitEnv`,
       and `trace`. -/
def subroutine_ct_declass_rand_with {Layout Pub : Type} {Sec Rand : Pub → Type}
    (model : LeakageModel) (envM : EnvModel) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (spec : Spec (Layout × (p : Pub) × Sec p × Rand p))
    (leak : (p : Pub) → Sec p → Rand p → List Declass)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ (sites : CutMap),
    ∀ (oracle : envM.Oracle), envM.Valid oracle →
    ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
      validLayout cenv.rsp loc p →
      ∀ (vs : List Declass), (∃ (s : Sec p) (r : Rand p), leak p s r = vs) →
        ∃ (trace : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus),
          (∀ (s : Sec p) (r : Rand p) (R : SepProp) (st : State),
            leak p s r = vs →
            CtEntryOk model codeLoaded entry_rip entryInv cenv st →
            envM.pubState st = envPub →
            (st.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ spec.pre (loc, ⟨p, s, r⟩) st ∗ R) →
            DeclassReaches model (envM.withRandTape (randBytes p r)) oracle cenv.rsp sites false
              (fun sf tr =>
                SubroutineOutcomeWith abi spec cenv.retAddr (loc, ⟨p, s, r⟩) R st sf ∧
                sf.status = exitStatus ∧
                (Returned cenv.retAddr st sf → model.Exit st sf ∧ ExitEnv.ofState sf = exitEnv) ∧
                ctTrace? tr = some trace)
              vs st []) ∧
          (∀ (s₀ : Sec p) (r₀ : Rand p) (R₀ : SepProp) (st₀ : State),
            CtEntryOk model codeLoaded entry_rip entryInv cenv st₀ →
            envM.pubState st₀ = envPub →
            (st₀.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ spec.pre (loc, ⟨p, s₀, r₀⟩) st₀ ∗ R₀) →
            DeclassReaches model (envM.withRandTape (randBytes p r₀)) oracle cenv.rsp sites true
              (fun sf₀ tr₀ =>
                SubroutineStop cenv.retAddr st₀ sf₀ ∧
                sf₀.status = exitStatus ∧
                (Returned cenv.retAddr st₀ sf₀ →
                  model.Exit st₀ sf₀ ∧ ExitEnv.ofState sf₀ = exitEnv) ∧
                ctTrace? tr₀ = some trace)
              vs st₀ [])

/-- Non-vacuous constant-time x86-64 judgment with static breakpoint-splicing declassification for
    a probabilistic / hedged subroutine computing `f p s r` and declassifying `leak p s r` using
    secret randomness `randBytes p r` from `SYS_getrandom`. -/
def ComputesCTDeclassRand {Layout Pub : Type} {Sec Rand Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (randBytes : (p : Pub) → Rand p → List (BitVec 8))
    (f : (p : Pub) → Sec p → Rand p → Out p)
    (leak : (p : Pub) → Sec p → Rand p → List Declass)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysv)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  (∀ p : Pub, Nonempty (Rand p)) ∧
  enc.TotalOnSecrets model envM codeLoaded entry_rip entryInv ∧
  subroutine_ct_declass_rand_with model envM abi codeLoaded entry_rip enc.validLayout
    randBytes (enc.toRandSpec f) leak entryInv

/-! ## 6c. Opt-in Register & Stack Scrubbing (`ScrubPolicy`, `ZeroScrubbed`, `ComputesCTNoResidue`) -/

/-- Opt-in post-return scrubbing policy specifying which caller-saved registers, arithmetic status
    flags, and dead stack scratch bytes below entry `rsp` (`[s0.rsp - stackBytes, s0.rsp)`) must
    carry no secret residue on normal return. Callee-saved GPRs (`rbx, rbp, r12..r15`), `rsp`,
    `fsBase`, `gsBase`, `DF`, and `MXCSR[15:6]` are already restored by
    `CallingConventionPreservedWith`. -/
structure ScrubPolicy where
  /-- Caller-saved GPRs that carry return values and are exempt from scrubbing (e.g. `[.rax]`). -/
  retGprs    : List Reg64 := []
  /-- Caller-saved XMM registers that carry return values and are exempt from scrubbing. -/
  retXmms    : List XmmReg := []
  /-- When `true`, require arithmetic status flags (`CF, PF, AF, ZF, SF, OF`) to be scrubbed /
      secret-independent (`DF` is already forced `false` by `CallingConventionPreserved`). -/
  scrubFlags : Bool := false
  /-- Number of scratch stack bytes strictly below entry `rsp` (`[s0.rsp - stackBytes, s0.rsp)`)
      to scrub (`0` disables stack-scratch checking). -/
  stackBytes : Nat := 0
  deriving DecidableEq, Repr, BEq

/-- The nine caller-saved general-purpose registers under System V AMD64. -/
def callerSavedGprs : List Reg64 :=
  [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- All sixteen caller-saved XMM registers under System V AMD64. -/
def allXmmRegs : List XmmReg :=
  [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7,
   .xmm8, .xmm9, .xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

/-- Concrete 1-run zeroization predicate: on normal return from `s0` to `sf`, every non-return
    caller-saved GPR is `0`, every non-return XMM register is `0`, arithmetic status flags are
    cleared when `scrubFlags = true`, and `[s0.rsp - stackBytes, s0.rsp)` is all zero bytes when
    `stackBytes > 0`. -/
def ScrubPolicy.ZeroScrubbed (pol : ScrubPolicy) (s0 sf : State) : Prop :=
  (∀ r ∈ callerSavedGprs, r ∉ pol.retGprs → sf.readReg64 r = 0#64) ∧
  (∀ x ∈ allXmmRegs, x ∉ pol.retXmms → sf.readXmm x = 0#128) ∧
  (pol.scrubFlags = true →
    sf.rflags.cf = false ∧ sf.rflags.pf = false ∧ sf.rflags.af = false ∧
    sf.rflags.zf = false ∧ sf.rflags.sf = false ∧ sf.rflags.of = false) ∧
  (pol.stackBytes > 0 →
    sf.mem.readBytes (s0.readReg64 .rsp - BitVec.ofNat 64 pol.stackBytes) pol.stackBytes =
      List.replicate pol.stackBytes 0#8)

/-- Strengthen an `FnEncoding` with opt-in `ZeroScrubbed` post-return scrubbing so it composes
    directly with `ComputesCT`, `ComputesCTDeclass`, `ComputesCTRand`, `ComputesCTDeclassRand`,
    and all `ElfLib.*` wrappers without changing `pre` or `TotalOnSecrets`. -/
def FnEncoding.withZeroScrub {Layout Pub : Type} {Sec Out : Pub → Type}
    (pol : ScrubPolicy) (enc : FnEncoding Layout Pub Sec Out) :
    FnEncoding Layout Pub Sec Out where
  validLayout := enc.validLayout
  pre         := enc.pre
  post        := fun loc p s out s0 sf =>
    enc.post loc p s out s0 sf ∗ ⌜pol.ZeroScrubbed s0 sf⌝

/-- Snapshot of all architectural state covered by `pol` at normal return, used for relational
    secret-independence (`ComputesCTNoResidue`) when a routine leaves public non-zero constants
    in scratch registers or stack slots. -/
structure ResidueSnapshot where
  gprs       : List (BitVec 64)
  xmms       : List (BitVec 128)
  flags      : Option (Bool × Bool × Bool × Bool × Bool × Bool)
  stackBytes : List (BitVec 8)
  deriving DecidableEq, Repr, BEq

/-- Extract the `ResidueSnapshot` covered by `pol` at return state `sf` from entry state `s0`
    (masking out return registers). -/
def ScrubPolicy.snapshot (pol : ScrubPolicy) (s0 sf : State) : ResidueSnapshot where
  gprs := callerSavedGprs.map fun r =>
    if pol.retGprs.contains r then 0#64 else sf.readReg64 r
  xmms := allXmmRegs.map fun x =>
    if pol.retXmms.contains x then 0#128 else sf.readXmm x
  flags := if pol.scrubFlags then
      some (sf.rflags.cf, sf.rflags.pf, sf.rflags.af, sf.rflags.zf, sf.rflags.sf, sf.rflags.of)
    else none
  stackBytes := if pol.stackBytes > 0 then
      sf.mem.readBytes (s0.readReg64 .rsp - BitVec.ofNat 64 pol.stackBytes) pol.stackBytes
    else []

/-- Framed total-correctness, strict constant-time, and relational no-secret-residue x86-64
    subroutine judgment: in addition to `subroutine_ct_with`, requires a single
    secret-independent `exitResidue : ResidueSnapshot` shared across all secrets `s : Sec p` on
    normal return. -/
def subroutine_ct_no_residue_with {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel) (abi : AbiPolicy)
    (pol : ScrubPolicy)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.rsp loc p →
    ∃ (trace : List Effect) (exitEnv : ExitEnv) (exitStatus : ExecStatus)
      (exitResidue : ResidueSnapshot),
      ∀ (s : Sec p) (R : SepProp) (s0 : State),
        CtEntryOk model codeLoaded entry_rip entryInv cenv s0 →
        envM.pubState s0 = envPub →
        (s0.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ spec.pre (loc, ⟨p, s⟩) s0 ∗ R) →
        ModelStepReaches model envM oracle
          (fun sf tr =>
            SubroutineOutcomeWith abi spec cenv.retAddr (loc, ⟨p, s⟩) R s0 sf ∧
            sf.status = exitStatus ∧
            (Returned cenv.retAddr s0 sf →
              model.Exit s0 sf ∧
              ExitEnv.ofState sf = exitEnv ∧
              pol.snapshot s0 sf = exitResidue) ∧
            ctTrace? tr = some trace)
          s0 []

/-- Non-vacuous strict constant-time and relational no-secret-residue x86-64 judgment for a pure
    function `f` under `enc` and scrubbing policy `pol`. -/
def ComputesCTNoResidue {Layout Pub : Type} {Sec Out : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (pol : ScrubPolicy)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (f : (p : Pub) → Sec p → Out p)
    (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysv)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  enc.TotalOnSecrets model envM codeLoaded entry_rip entryInv ∧
  subroutine_ct_no_residue_with model envM abi pol codeLoaded entry_rip enc.validLayout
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
    valid `oracle`, `CallEnv`, `envPub`, `Layout`, and `Pub` (with exclusive return-slot framing
    `(cenv.rsp ↦₆₄ cenv.retAddr)`) both reach their first `SubroutineStop cenv.retAddr` (at a
    non-executable return address when returning) with `.varTime`-free projected traces `t₁ ≠ t₂`. -/
def HasTraceDivergence {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (pre : Layout → (p : Pub) → Sec p → State → SepProp)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ (oracle : envM.Oracle) (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub)
    (s₁ s₂ : Sec p) (R₁ R₂ : SepProp) (st₁ st₂ sf₁ sf₂ : State)
    (tr₁ tr₂ t₁ t₂ : List Effect),
    envM.Valid oracle ∧
    validLayout cenv.rsp loc p ∧
    CtEntryOk model codeLoaded entry_rip entryInv cenv st₁ ∧
    envM.pubState st₁ = envPub ∧
    (st₁.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ pre loc p s₁ st₁ ∗ R₁) ∧
    CtEntryOk model codeLoaded entry_rip entryInv cenv st₂ ∧
    envM.pubState st₂ = envPub ∧
    (st₂.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ pre loc p s₂ st₂ ∗ R₂) ∧
    StepsUntilTrace model envM oracle (SubroutineStop cenv.retAddr st₁) [] st₁ sf₁ tr₁ ∧
    StepsUntilTrace model envM oracle (SubroutineStop cenv.retAddr st₂) [] st₂ sf₂ tr₂ ∧
    (Returned cenv.retAddr st₁ sf₁ → envM.prog.fetchMem sf₁.mem sf₁.rip = none) ∧
    (Returned cenv.retAddr st₂ sf₂ → envM.prog.fetchMem sf₂.mem sf₂.rip = none) ∧
    ctTrace? tr₁ = some t₁ ∧ ctTrace? tr₂ = some t₂ ∧ t₁ ≠ t₂

/-- Negative witness for unmodeled / variable-time execution (`.varTime`): a single valid run
    (with exclusive return-slot framing `(cenv.rsp ↦₆₄ cenv.retAddr)`) reaches its first
    `SubroutineStop cenv.retAddr` (at a non-executable return address when returning) with
    `ctTrace? tr = none`. Kept separate from `HasTraceDivergence` so unmodeled instructions or
    syscalls are never conflated with secret-dependent trace differences. -/
def HitsVarTime {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel)
    (codeLoaded : Memory → Prop) (entry_rip : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (pre : Layout → (p : Pub) → Sec p → State → SepProp)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ (oracle : envM.Oracle) (cenv : CallEnv) (loc : Layout) (p : Pub)
    (s : Sec p) (R : SepProp) (st sf : State) (tr : List Effect),
    envM.Valid oracle ∧
    validLayout cenv.rsp loc p ∧
    CtEntryOk model codeLoaded entry_rip entryInv cenv st ∧
    (st.mem ⊨ (cenv.rsp ↦₆₄ cenv.retAddr) ∗ pre loc p s st ∗ R) ∧
    StepsUntilTrace model envM oracle (SubroutineStop cenv.retAddr st) [] st sf tr ∧
    (Returned cenv.retAddr st sf → envM.prog.fetchMem sf.mem sf.rip = none) ∧
    ctTrace? tr = none

/-! ## 8. `ElfLib` Symbol-Level Constant-Time Wrappers -/

/-- The 1-byte instruction start `[entry, entry + 1)` lies inside a read-execute (`Perm.rx`)
    `PT_LOAD` segment of `img` (1-byte entry alignment on x86-64, matching
    `X86.Process.x86ElfCfg`). Prevents symbol-table entries pointing outside loaded code segments
    from being satisfied via synthetic caller-framed code. -/
def EntryInRx (img : ElfImage) (entry : BitVec 64) : Prop :=
  ∃ reg ∈ img.segments,
    reg.perm = Perm.rx ∧
    reg.start.toNat ≤ entry.toNat ∧
    entry.toNat + 1 ≤ reg.start.toNat + reg.bytes.length

namespace ElfLib

/-- Unique raw-name symbol `sym` across all `.symtab` entries in `lib` lies in a `Perm.rx` segment
    and satisfies `spec` in strict constant time. Fails closed if `sym` is missing or ambiguous. -/
def uniqueSubroutineCt {Layout Pub : Type} {Sec : Pub → Type}
    (lib : ElfLib) (model : LeakageModel) (envM : EnvModel) (sym : String)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (abi : AbiPolicy := .sysv)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    parseElf lib.bytes = .ok img ∧
    findUniqueSymAddr? lib.bytes sym = some entry ∧
    EntryInRx img entry ∧
    subroutine_ct_with model envM abi (ElfCodeLoaded img) entry validLayout spec entryInv

/-- Unique raw-name symbol `sym` in `lib` lies in a `Perm.rx` segment and computes `f` under `enc`
    in strict constant time. -/
def computesCt {Layout Pub : Type} {Sec Out : Pub → Type}
    (lib : ElfLib) (model : LeakageModel) (envM : EnvModel) (sym : String)
    (f : (p : Pub) → Sec p → Out p) (enc : FnEncoding Layout Pub Sec Out)
    (abi : AbiPolicy := .sysv)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    parseElf lib.bytes = .ok img ∧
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
    (abi : AbiPolicy := .sysv)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    parseElf lib.bytes = .ok img ∧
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
    (abi : AbiPolicy := .sysv)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    parseElf lib.bytes = .ok img ∧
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
    (abi : AbiPolicy := .sysv)
    (entryInv : State → Prop := WellFormedEntry) : Prop :=
  ∃ img entry,
    parseElf lib.bytes = .ok img ∧
    findUniqueSymAddr? lib.bytes sym = some entry ∧
    EntryInRx img entry ∧
    ComputesCTDeclassRand model envM (ElfCodeLoaded img) entry randBytes f leak enc abi entryInv

end ElfLib

end SpecsX86

end
