/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Elf64
public import AsmCore.Process.Assumptions
public import X86.Trusted.Linux.State
public import X86.Trusted.Syscalls.Include.Uapi

/-!
# Static ELF64 Loader & Linux x86-64 Initial Process State (`X86.Trusted.Process.Loader`)

Instantiates the shared ELF64 loader (`AsmCore.Process.Elf64`) and Linux `execve(2)` input
assumptions (`AsmCore.Process.Assumptions`) for x86-64 (`EM_X86_64 = 62`, 47-bit user VA ceiling
`2^47`, 1-byte entry alignment, `AT_PLATFORM = "x86_64\0"`), and loads validated static images
into an initial `X86.State`.
-/

@[expose] public section

namespace X86.Process

/-- x86-64 ELF64 architecture configuration (`EM_X86_64 = 62`, 47-bit user VA space, byte-aligned
    entry point, `AT_PLATFORM = "x86_64\0"`). -/
def x86ElfCfg : AsmCore.Process.ElfArchConfig where
  eMachine       := 62#16
  vaLimit        := X86_USER_VA_LIMIT
  entryAlign     := 1
  entryMinBytes  := 1
  platformBytes  := [0x78#8, 0x38#8, 0x36#8, 0x5f#8, 0x36#8, 0x34#8, 0x00#8]
  acceptArmExidx := false

/-- x86-64 Linux `execve(2)` validity assumptions (`TASK_SIZE_MAX = 2^47 - 4096` guard page and
    512 KiB upper bound on optional `AT_MINSIGSTKSZ`).

    **Target CPUID feature profile**: baseline x86-64 + SSE/SSE2 (`CPUID.01H:EDX.{SSE[25],SSE2[26]}`)
    is always enabled, while optional ISA extensions (`POPCNT`, `BMI1`, `BMI2`, `LZCNT`, `ADX`,
    `MOVBE`, `CMPXCHG16B`, `LAHF`/`SAHF`, `XSAVE`/`OSXSAVE`, etc.) are dynamically gated per
    instruction on `CpuState.cpu : CpuProfile` and exposed to guest code via `CPUID` and `XGETBV`
    (with `F3 0F BC`/`F3 0F BD` falling back to `BSF`/`BSR` when `bmi1`/`lzcnt` is false).
    Whole-binary specifications (`ElfRunsTo`, `ElfPartialRunsTo`, `ElfCorrect`, `ElfSafe`,
    `ElfSyscallEquiv`) quantify universally over `cpu : CpuProfile` satisfying `cpuPre cpu`
    (default `CpuProfile.Valid`, which enforces only minimal SDM OS/XCR0 invariants). Because Linux
    x86-64 `AT_HWCAP` exposes only `CPUID.01H:EDX`, `hwcapMask` remains `0`. In whole-binary Linux
    runs, `taskSize = X86_USER_VA_LIMIT` guarantees every mapped virtual address is 48-bit
    canonical, so any non-canonical data or instruction address faults on `canRead`/`canWrite`. -/
def x86Assumptions : AsmCore.Process.ArchAssumptions where
  taskSize       := X86_USER_VA_LIMIT.toNat
  hwcapMask      := BitVec.ofNat 64 0
  minsigstkszMax := 524288

/-- Parse a raw static ELF64 `ET_EXEC` x86-64 binary into an `AsmCore.Process.ElfImage`. -/
def parseElf (bytes : List (BitVec 8)) : Except String AsmCore.Process.ElfImage :=
  AsmCore.Process.ElfImage.parseFor x86ElfCfg bytes

/-- Check structural well-formedness of an `ElfImage` for x86-64. -/
def imageWellFormed (img : AsmCore.Process.ElfImage) : Bool :=
  img.WellFormedFor x86ElfCfg

/-- Build the 16-byte-aligned Linux x86-64 initial user stack frame (`argc`/`argv`/`envp`/`auxv`). -/
def buildInitialStack (img : AsmCore.Process.ElfImage) (inputs : AsmCore.Process.ProcessInputs) :
    Except String (BitVec 64 × AsmCore.Snapshot.Region) :=
  AsmCore.Process.buildInitialStackFor x86ElfCfg img inputs

/-- Linux x86-64 `execve(2)` validity predicate on `ProcessInit`. -/
abbrev ProcessInit.Valid (init : AsmCore.Process.ProcessInit) : Prop :=
  AsmCore.Process.ProcessInit.ValidFor x86Assumptions init

/-- Linux x86-64 `execve(2)` validity predicate on `ProcessInputs`. -/
abbrev ProcessInputs.Valid (inputs : AsmCore.Process.ProcessInputs) : Prop :=
  AsmCore.Process.ProcessInputs.ValidFor x86Assumptions inputs

/-- Load a validated x86-64 `ElfImage` and `ProcessInputs` into an initial `X86.State`:
    - `rip := img.entry`, `rsp := sp0` (`sp0 % 16 == 0`), all other GPRs and XMMs zeroed,
    - `rflags := RFlags.zero`, `mxcsr := 0x1F80`, `fsBase := 0`, `gsBase := 0`,
    - `PT_LOAD` segments and initial stack mapped into `mem`,
    - `os` initialized with `brkStart = brk = img.brkStart`, `physMemAvail`, `initFsState`,
      empty trace, and default signal state. -/
def loadState (img : AsmCore.Process.ElfImage) (inputs : AsmCore.Process.ProcessInputs := {})
    (cpu : CpuProfile := .baseline) : Except String State := do
  if !imageWellFormed img then
    .error "X86.Process.loadState: image is not WellFormed"
  if inputs.dirs.any (fun d => AsmCore.hasLeadingSlash d || AsmCore.hasDotDot d) then
    .error "X86.Process.loadState: inputs.dirs paths must be relative without '..'"
  if inputs.files.any (fun (p, bs) =>
      AsmCore.hasLeadingSlash p || AsmCore.hasDotDot p || !decide (bs.length ≤ AsmCore.MAX_LFS_FILESIZE)) then
    .error "X86.Process.loadState: inputs.files paths must be relative without '..' and size <= MAX_LFS_FILESIZE"
  let (sp0, stackRegion) ← buildInitialStack img inputs
  let ptLoadBytes := img.segments.foldl (fun acc r => acc + r.bytes.length) 0
  let ptLoadDataBytes := img.segments.foldl (fun acc r => if r.perm.w then acc + r.bytes.length else acc) 0
  let initStackMapped := AsmCore.Process.initialMappedStackBytes inputs sp0.toNat
  let initTotalVm := ptLoadBytes + initStackMapped
  let rlimAsExceeds : Bool := match inputs.init.rlimits.rlimAs with
    | some lim => decide (initTotalVm > (lim / AsmCore.Obj.pageSize) * AsmCore.Obj.pageSize)
    | none => false
  if rlimAsExceeds then
    .error "X86.Process.loadState: initial virtual mappings exceed RLIMIT_AS"
  let rlimDataExceeds : Bool := match inputs.init.rlimits.rlimData with
    | some lim => decide (ptLoadDataBytes > (lim / AsmCore.Obj.pageSize) * AsmCore.Obj.pageSize)
    | none => false
  if rlimDataExceeds then
    .error "X86.Process.loadState: initial data mappings exceed RLIMIT_DATA"
  let mappedStackSize :=
    if inputs.init.rlimits.rlimAs.isSome then initStackMapped else inputs.init.stackSize
  let stackLo := inputs.init.stackTop.toNat - mappedStackSize
  let initStackFloor := inputs.init.stackTop.toNat - initStackMapped
  let stackBase := BitVec.ofNat 64 stackLo
  let baseMem : Memory := ⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩
  let mem := baseMem.mapZero stackBase mappedStackSize
  pure {
    regs   := RegFile.empty.set .rsp sp0
    xmms   := XmmRegFile.empty
    rip    := img.entry
    rflags := RFlags.zero
    mxcsr  := 0x00001F80#32
    fsBase := 0#64
    gsBase := 0#64
    mem    := mem
    status := .Running
    cpu    := cpu
    os     := {
      brkStart     := img.brkStart
      brk          := img.brkStart
      physMemAvail := inputs.init.physMemAvail
      rlimits      := inputs.init.rlimits
      totalVm      := initTotalVm
      dataVm       := ptLoadDataBytes
      dataSegBytes := ptLoadDataBytes
      isStackByte    := fun a => decide (stackLo ≤ a.toNat ∧ a.toNat < inputs.init.stackTop.toNat)
      initStackFloor := initStackFloor
      fs           := AsmCore.Process.initFsState inputs
      trace        := []
      sigMask      := inputs.init.initSigMask &&& ~~~0x40100#64
      sigPending   := 0#64
    } }

/-- Parse raw ELF64 `ET_EXEC` x86-64 bytes and load the initial process `X86.State`. -/
def loadElf (elfBytes : List (BitVec 8)) (inputs : AsmCore.Process.ProcessInputs := {})
    (cpu : CpuProfile := .baseline) : Except String State := do
  let img ← parseElf elfBytes
  loadState img inputs cpu

end X86.Process

/-- Method-style alias `img.loadStateX86 inputs cpu` for `X86.Process.loadState`. -/
abbrev AsmCore.Process.ElfImage.loadStateX86 (img : AsmCore.Process.ElfImage)
    (inputs : AsmCore.Process.ProcessInputs := {}) (cpu : X86.CpuProfile := .baseline) :
    Except String X86.State :=
  X86.Process.loadState img inputs cpu
