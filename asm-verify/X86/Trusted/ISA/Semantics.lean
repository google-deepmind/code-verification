/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.ISA.Syntax
public import X86.Trusted.ISA.State
public import X86.Trusted.ISA.Memory
public import X86.Trusted.ISA.Decode
public import X86.Trusted.ISA.Eval

/-!
# x86-64 Small-Step Operational Semantics (`X86.Trusted.ISA.Semantics`)

Defines the OS-parametric code image (`CpuProgram OsExt VmExt`), variable-length executable-memory
instruction fetch (`fetchInst`, `CpuProgram.fetchMem`), architectural undefined-output agreement
(`EvalResult.Agrees`), relational supervisor-call transitions (`SvcRel`, `evalSvcRel`,
`syscallPreState`), and the small-step transition relation (`Step`, `Steps`, `StepsUntil`,
`StepReaches`).

Any status flag in `EvalResult.undefFlags` and any general-purpose register bit in
`EvalResult.undefGpr` may take arbitrary values in `Step.exec`, keeping `Step` sound across
both Intel and AMD silicon.
-/

@[expose] public section

namespace X86

/-- Supervisor-call (`SYSCALL`) transition relation over architectural + OS state. -/
abbrev SvcRel (OsExt VmExt : Type) :=
  CpuState OsExt VmExt → CpuState OsExt VmExt → Prop

/-- Lift a deterministic supervisor-call handler function to a relational `SvcRel`. -/
def SvcRel.ofFn {OsExt VmExt : Type}
    (f : CpuState OsExt VmExt → CpuState OsExt VmExt) : SvcRel OsExt VmExt :=
  fun s s' => s' = f s

/-- Wrap a raw supervisor-call post-state `sRaw` to preserve frozen memory (`Perm.frozen`).
    Unlike read-only code segments, `fsBase` and `gsBase` may be updated by `svc`
    (for example by Linux `arch_prctl`). -/
def wrapSvcState {OsExt VmExt : Type}
    (s sRaw : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  { sRaw with
    mem := ⟨fun a =>
      let cell := s.mem.cells a
      match cell with
      | some (some (p, _), _) => if p.frozen then cell else sRaw.mem.cells a
      | _ => sRaw.mem.cells a⟩ }

/-- Apply deterministic supervisor-call handler `svc` while preserving frozen memory
    (`Perm.frozen`). -/
def evalSvc {OsExt VmExt : Type}
    (svc : CpuState OsExt VmExt → CpuState OsExt VmExt)
    (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  wrapSvcState s (svc s)

/-- Relational supervisor-call application: `s` transitions under `svc` to a raw post-state `sRaw`,
    wrapped to preserve frozen memory (`Perm.frozen`), while nondeterministically
    havocing `RCX` and `R11` on return per the Linux x86-64 `syscall(2)` ABI (which clobbers
    `RCX` and `R11`, and where `R11` carries unmodeled `RFLAGS` bits such as `ID` bit 21 and
    vendor-divergent `RF` bit 16). -/
def evalSvcRel {OsExt VmExt : Type}
    (svc : SvcRel OsExt VmExt)
    (s s' : CpuState OsExt VmExt) : Prop :=
  ∃ (sRaw : CpuState OsExt VmExt) (rcx' r11' : BitVec 64), svc s sRaw ∧
    s' = ((wrapSvcState s sRaw).writeReg64 .rcx rcx').writeReg64 .r11 r11'

/-- Architectural pre-`SYSCALL` register state: saves `RCX := s.rip + insnLen` and
    `R11 := s.rflags.toBitVec64` before entering the OS `svc` transition relation. -/
def syscallPreState {OsExt VmExt : Type}
    (insnLen : Nat) (s : CpuState OsExt VmExt) : CpuState OsExt VmExt :=
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  (s.writeReg64 .rcx nextRip).writeReg64 .r11 s.rflags.toBitVec64

/-- Execute a single non-`SYSCALL` x86-64 instruction (`execInstWithSvc noSyscalls`).
    Supervisor calls (`Instr.syscall`) are dispatched relationally via `Step.exec_svc`. -/
def execInstPure {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (inst : Instr) (insnLen : Nat) (s : CpuState OsExt VmExt) : EvalResult OsExt VmExt :=
  execInstWithSvc noSyscalls inst insnLen s

/-- Read up to `n` contiguous mapped executable bytes starting at `rip`, stopping at the first
    non-executable byte so instructions near a page boundary decode without spuriously reading
    past the mapped page. -/
def readExecBytes {VmExt : Type} (mem : AsmCore.Mem VmExt) (rip : BitVec 64) :
    Nat → List (BitVec 8)
  | 0 => []
  | n + 1 =>
    if (mem.perm rip).x then
      mem.read8 rip :: readExecBytes mem (rip + 1#64) n
    else
      []

/-- Fetch and decode one variable-length x86-64 instruction (`1..15` bytes) from executable memory
    at `rip`, checking `mem.canExec rip len` for the exact decoded byte length `len`. -/
def fetchInst {VmExt : Type} (mem : AsmCore.Mem VmExt) (rip : BitVec 64) :
    Option (Instr × Nat) :=
  let bytes := readExecBytes mem rip 15
  match decode bytes with
  | some (inst, len) =>
    if len ≥ 1 && mem.canExec rip len then some (inst, len) else none
  | none => none

/-- Post-state agreement relation for `EvalResult`: `s'` equals `res.state` on every architectural
    component except that:
    - `s'.rflags` may take arbitrary values on status flags set in `res.undefFlags`;
    - `s'.regs` may take arbitrary 64-bit values on registers in `res.undefGpr`, and arbitrary upper
      32-bit values (`[63:32]`, preserving `[31:0]`) on registers in `res.undefGprHi32`. -/
def EvalResult.Agrees {OsExt VmExt : Type} (res : EvalResult OsExt VmExt)
    (s' : CpuState OsExt VmExt) : Prop :=
  RegFile.agreeExceptMask res.undefGpr res.undefGprHi32 res.state.regs s'.regs ∧
  s'.xmms = res.state.xmms ∧
  s'.vecHi = res.state.vecHi ∧
  s'.kmasks = res.state.kmasks ∧
  s'.rip = res.state.rip ∧
  RFlags.agreeExcept res.undefFlags res.state.rflags s'.rflags ∧
  s'.mxcsr = res.state.mxcsr ∧
  s'.fsBase = res.state.fsBase ∧
  s'.gsBase = res.state.gsBase ∧
  s'.mem = res.state.mem ∧
  s'.status = res.state.status ∧
  s'.cpu = res.state.cpu ∧
  s'.os = res.state.os

/-- Whether `SYSCALL` threading syscalls (`clone`, `futex`, thread-local `exit`, `exit_group`,
    `gettid`, `set_tid_address`, `sched_yield`) are handled natively on `MtState` (`.multiThread`,
    default for `Program.pureMem`) or delegated directly to the single-thread `svc` table
    (`.singleThread`, for restricted minimal syscall bundles). -/
inductive ThreadingMode where
  | singleThread
  | multiThread
  deriving DecidableEq, Repr, Inhabited

/-- A read-only x86-64 code image parameterized by OS state extension `OsExt` and per-byte VM
    metadata `VmExt`. -/
structure CpuProgram (OsExt : Type := Unit) (VmExt : Type := Unit) where
  base      : BitVec 64 := 0#64
  code      : List (BitVec 8) := []
  symbols   : List (String × Nat) := []
  stubs     : List (String × Nat) := []
  externs   : String → Option (CpuState OsExt VmExt → CpuState OsExt VmExt) := fun _ => none
  overrides : String → Option (CpuState OsExt VmExt → CpuState OsExt VmExt) := fun _ => none
  svc       : SvcRel OsExt VmExt := SvcRel.ofFn noSyscalls
  threading : ThreadingMode := .singleThread

namespace CpuProgram

instance {OsExt VmExt : Type} : Inhabited (CpuProgram OsExt VmExt) := ⟨{}⟩

/-- Empty code/hook `CpuProgram` configured with explicit supervisor-call relation `svc`. -/
def ofSvc {OsExt VmExt : Type}
    (svc : SvcRel OsExt VmExt) (threading : ThreadingMode := .singleThread) :
    CpuProgram OsExt VmExt :=
  { base := 0#64, code := [], symbols := [], stubs := [],
    externs := fun _ => none, overrides := fun _ => none, svc := svc, threading := threading }

/-- Replace the supervisor-call relation of `prog` with `svc`. -/
def withSvc {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt)
    (svc : SvcRel OsExt VmExt) : CpuProgram OsExt VmExt :=
  { prog with svc := svc }

/-- Offset of the defined symbol or extern stub `name`, or `none` if absent. -/
def findSymbol? {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt) (name : String) :
    Option Nat :=
  ((prog.symbols.find? (·.1 == name)).orElse fun _ => prog.stubs.find? (·.1 == name)).map (·.2)

/-- Offset of symbol or stub `name` (`0` if absent). -/
def fnOff {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt) (name : String) : Nat :=
  (prog.findSymbol? name).getD 0

/-- Address of symbol or stub `name` (`prog.base` if absent). -/
def fnAddr {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt) (name : String) : BitVec 64 :=
  prog.base + BitVec.ofNat 64 (prog.fnOff name)

/-- `prog` relocated to base `b` with extern hooks `X` and override hooks `O`. -/
def rebase {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt) (b : BitVec 64)
    (X : String → Option (CpuState OsExt VmExt → CpuState OsExt VmExt) := fun _ => none)
    (O : String → Option (CpuState OsExt VmExt → CpuState OsExt VmExt) := fun _ => none) :
    CpuProgram OsExt VmExt :=
  { prog with base := b, externs := X, overrides := O }

/-- The hook at offset `off`: an extern at a stub, or an override at a defined symbol. -/
def hookAtOff? {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt) (off : Nat) :
    Option (CpuState OsExt VmExt → CpuState OsExt VmExt) :=
  (prog.stubs.findSome? fun (n, o) => if o == off then prog.externs n else none).or
    (prog.symbols.findSome? fun (n, o) => if o == off then prog.overrides n else none)

/-- The hook, if any, whose entry point is `rip`. -/
def externAt? {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt) (rip : BitVec 64) :
    Option (CpuState OsExt VmExt → CpuState OsExt VmExt) :=
  prog.hookAtOff? (rip - prog.base).toNat

/-- Fetch and decode the instruction at `rip` from `prog.code`. Returns `none` at a hooked entry
    point so `Step.extern` handles the call in one step. -/
def fetch {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt) (rip : BitVec 64) :
    Option (Instr × Nat) :=
  if (prog.externAt? rip).isSome then none
  else
    let off := (rip - prog.base).toNat
    decode ((prog.code.drop off).take 15)

/-- Fetch and decode the instruction at `rip` from executable memory `m`. Returns `none` at a
    hooked entry point so `Step.extern` handles the call in one step. -/
def fetchMem {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt) (m : AsmCore.Mem VmExt)
    (rip : BitVec 64) : Option (Instr × Nat) :=
  if (prog.externAt? rip).isSome then none
  else fetchInst m rip

/-- The code of `prog` is loaded in memory `m`: byte `i` of `prog.code` sits at `prog.base + i`,
    mapped read-execute (`Perm.rx`) with `metaReadable = true`. -/
@[irreducible] def CodeLoaded {OsExt VmExt : Type} [AsmCore.VmMeta VmExt]
    (prog : CpuProgram OsExt VmExt) (m : AsmCore.Mem VmExt) : Prop :=
  prog.base.toNat + prog.code.length ≤ 2 ^ 64 ∧
  ∀ (i : Nat) (hi : i < prog.code.length),
    m.read8 (prog.base + BitVec.ofNat 64 i) = prog.code[i] ∧
    m.perm (prog.base + BitVec.ofNat 64 i) = some AsmCore.Perm.rx ∧
    m.metaReadable (prog.base + BitVec.ofNat 64 i) = true

/-- No hook has its entry point in `[off, off + len)`. -/
def hookFree {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt) (off len : Nat) : Prop :=
  (prog.stubs.all fun (n, o) => !(off ≤ o && o < off + len) || (prog.externs n).isNone) = true ∧
  (prog.symbols.all fun (n, o) => !(off ≤ o && o < off + len) || (prog.overrides n).isNone) = true

instance {OsExt VmExt : Type} (prog : CpuProgram OsExt VmExt) (off len : Nat) :
    Decidable (prog.hookFree off len) :=
  inferInstanceAs (Decidable (_ = true ∧ _ = true))

end CpuProgram

/-- Relational post-state transition for enabled hardware-nondeterministic instructions
    (`RDRAND`, `RDSEED`, `RDTSC`, `RDTSCP`, `CPUID`, `XGETBV`):
    - `RDRAND`/`RDSEED`: either retry (`CF = false`, destination zeroed at width `sz`) or valid
      hardware sample (`∃ v, CF = true`, destination set to `v &&& opSizeMask sz`), clearing
      `OF/SF/ZF/AF/PF` and preserving `DF`.
    - `RDTSC`: arbitrary 64-bit counter written to zero-extended `EDX:EAX`.
    - `RDTSCP`: arbitrary 64-bit counter and 32-bit `IA32_TSC_AUX` written to zero-extended
      `EDX:EAX` and `ECX`.
    - `CPUID`: any `(EAX, EBX, ECX, EDX)` satisfying `s.cpu.cpuidAgrees` for `(EAX, ECX)`, written
      zero-extended to `RAX..RDX` (leaf `0` assumes max basic leaf `≥ 7` and leaf `0x80000000`
      assumes max extended leaf `≥ 0x80000001`).
    - `XGETBV` (`ECX = 0` with `xsave && osxsave`): any 64-bit `xcr0` satisfying `s.cpu.xcr0Agrees`,
      written zero-extended to `EDX:EAX`. -/
def NondetHwStep {OsExt VmExt : Type} (inst : Instr) (insnLen : Nat)
    (s s' : CpuState OsExt VmExt) : Prop :=
  let nextRip := s.rip + BitVec.ofNat 64 insnLen
  match inst with
  | .rdrand sz dst =>
    s.cpu.rdrand = true ∧
    let flags0 : RFlags :=
      { cf := false, pf := false, af := false, zf := false, sf := false, of := false,
        df := s.rflags.df }
    let flags1 : RFlags := { flags0 with cf := true }
    (s' = ((s.writeRegSize sz dst 0#64).setRFlags flags0).setRip nextRip) ∨
    (∃ v : BitVec 64,
      s' = ((s.writeRegSize sz dst (v &&& opSizeMask sz)).setRFlags flags1).setRip nextRip)
  | .rdseed sz dst =>
    s.cpu.rdseed = true ∧
    let flags0 : RFlags :=
      { cf := false, pf := false, af := false, zf := false, sf := false, of := false,
        df := s.rflags.df }
    let flags1 : RFlags := { flags0 with cf := true }
    (s' = ((s.writeRegSize sz dst 0#64).setRFlags flags0).setRip nextRip) ∨
    (∃ v : BitVec 64,
      s' = ((s.writeRegSize sz dst (v &&& opSizeMask sz)).setRFlags flags1).setRip nextRip)
  | .rdtsc =>
    ∃ lo hi : BitVec 32,
      s' = ((s.writeReg32 .rax lo).writeReg32 .rdx hi).setRip nextRip
  | .rdtscp =>
    s.cpu.rdtscp = true ∧
    ∃ lo hi aux : BitVec 32,
      s' = (((s.writeReg32 .rax lo).writeReg32 .rdx hi).writeReg32 .rcx aux).setRip nextRip
  | .cpuid =>
    ∃ eax ebx ecx edx : BitVec 32,
      s.cpu.cpuidAgrees (s.readReg32 .rax) (s.readReg32 .rcx) eax ebx ecx edx ∧
      s' = ((((s.writeReg32 .rax eax).writeReg32 .rbx ebx).writeReg32 .rcx ecx).writeReg32 .rdx edx).setRip nextRip
  | .xgetbv =>
    s.cpu.xsave = true ∧ s.cpu.osxsave = true ∧ s.readReg32 .rcx = 0#32 ∧
    ∃ xcr0 : BitVec 64,
      s.cpu.xcr0Agrees xcr0 ∧
      s' = ((s.writeReg32 .rax (xcr0.extractLsb' 0 32)).writeReg32 .rdx (xcr0.extractLsb' 32 32)).setRip nextRip
  | _ => False

/-- Trusted small-step operational semantics relation `Step prog s s'`.
    On normal non-`SYSCALL` instruction execution, `s'` may take any values on architecturally
    undefined status flags (`EvalResult.undefFlags`) and registers (`EvalResult.undefGpr`);
    enabled hardware-nondeterministic instructions (`RDRAND`, `RDSEED`, `RDTSC`, `RDTSCP`) step
    relationally via `Step.exec_nondet`; `SYSCALL` transitions relationally via
    `evalSvcRel prog.svc` on `syscallPreState len s`. -/
inductive Step {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (prog : CpuProgram OsExt VmExt) :
    CpuState OsExt VmExt → CpuState OsExt VmExt → Prop where
  /-- Execute one non-`SYSCALL` deterministic (or faulting) instruction fetched from executable
      memory when `s.status = .Running`. -/
  | exec {s s' : CpuState OsExt VmExt} {inst : Instr} {len : Nat}
      (h_run : s.status = .Running)
      (h_fetch : prog.fetchMem s.mem s.rip = some (inst, len))
      (h_not_svc : inst ≠ .syscall)
      (h_det : inst.isNondetHw = false ∨ (execInstPure inst len s).state.status ≠ .Running)
      (h_agree : (execInstPure inst len s).Agrees s') :
      Step prog s s'
  /-- Execute one enabled hardware-nondeterministic instruction (`RDRAND`, `RDSEED`, `RDTSC`,
      `RDTSCP`) relationally via `NondetHwStep` when `s.status = .Running`. Disabled forms
      fault `#UD` through `Step.exec`. -/
  | exec_nondet {s s' : CpuState OsExt VmExt} {inst : Instr} {len : Nat}
      (h_run : s.status = .Running)
      (h_fetch : prog.fetchMem s.mem s.rip = some (inst, len))
      (h_nondet : inst.isNondetHw = true)
      (h_hw : NondetHwStep inst len s s') :
      Step prog s s'
  /-- Execute one supervisor call `SYSCALL` fetched from executable memory relationally via
      `evalSvcRel prog.svc` on `syscallPreState len s` when `s.status = .Running`. -/
  | exec_svc {s s' : CpuState OsExt VmExt} {len : Nat}
      (h_run : s.status = .Running)
      (h_fetch : prog.fetchMem s.mem s.rip = some (.syscall, len))
      (h_svc : evalSvcRel prog.svc (syscallPreState len s) s') :
      Step prog s s'
  /-- Halt when no valid instruction can be fetched at `s.rip` and `s.rip` is not a hooked entry. -/
  | halt_unmapped {s : CpuState OsExt VmExt}
      (h_run : s.status = .Running)
      (h_fetch : prog.fetchMem s.mem s.rip = none)
      (h_ext : prog.externAt? s.rip = none) :
      Step prog s { s with status := .Halted }
  /-- Execute a hooked function at `s.rip` in one step, enforcing `Mem.KeepsFrozen`. -/
  | extern {s : CpuState OsExt VmExt} {f : CpuState OsExt VmExt → CpuState OsExt VmExt}
      (h_run : s.status = .Running)
      (h_ext : prog.externAt? s.rip = some f)
      (h_keep : s.mem.KeepsFrozen (f s).mem) :
      Step prog s (f s)
  /-- Fault if a hook would modify frozen memory. -/
  | extern_fault {s : CpuState OsExt VmExt} {f : CpuState OsExt VmExt → CpuState OsExt VmExt}
      (h_run : s.status = .Running)
      (h_ext : prog.externAt? s.rip = some f)
      (h_nkeep : ¬ s.mem.KeepsFrozen (f s).mem) :
      Step prog s { s with status := .Exception "extern hook modified read-only memory" }

/-- Reflexive-transitive closure of `Step`. -/
inductive Steps {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (prog : CpuProgram OsExt VmExt) :
    CpuState OsExt VmExt → CpuState OsExt VmExt → Prop where
  | refl (s : CpuState OsExt VmExt) : Steps prog s s
  | step {s1 s2 s3 : CpuState OsExt VmExt} (h1 : Step prog s1 s2) (h2 : Steps prog s2 s3) :
      Steps prog s1 s3

/-- Reflexive-transitive execution of `prog` stopping as soon as `stop s` holds. -/
inductive StepsUntil {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (prog : CpuProgram OsExt VmExt)
    (stop : CpuState OsExt VmExt → Prop) :
    CpuState OsExt VmExt → CpuState OsExt VmExt → Prop where
  | refl (s : CpuState OsExt VmExt) : StepsUntil prog stop s s
  | step {s1 s2 s3 : CpuState OsExt VmExt}
      (h_cont : ¬ stop s1)
      (h_step : Step prog s1 s2)
      (h_rest : StepsUntil prog stop s2 s3) :
      StepsUntil prog stop s1 s3

/-- Inductive demonic reachability (`AF done` with step-totality along every branch): from `s`,
    either `done s` holds immediately, or `s.status = .Running`, at least one `Step prog s s'`
    transition exists, and every successor `s'` satisfies `StepReaches prog done s'`.
    Unlike existential `∃ sf, Steps prog s sf ∧ done sf` or CTL `EF done ∧ AG safe`, this rules
    out both crashing branches and diverging branches under non-deterministic `Step`. -/
inductive StepReaches {OsExt VmExt : Type} [AsmCore.VmMeta VmExt] (prog : CpuProgram OsExt VmExt)
    (done : CpuState OsExt VmExt → Prop) :
    CpuState OsExt VmExt → Prop where
  | here {s : CpuState OsExt VmExt} (hdone : done s) :
      StepReaches prog done s
  | step {s : CpuState OsExt VmExt}
      (hrun : s.status = .Running)
      (hprog : ∃ s', Step prog s s')
      (hnext : ∀ s', Step prog s s' → StepReaches prog done s') :
      StepReaches prog done s

end X86
