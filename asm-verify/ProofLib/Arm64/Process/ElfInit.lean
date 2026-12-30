/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic
public import ProofLib.Arm64.Object.ElfSlice
public import ProofLib.Core.Pure.Bytes
public import ProofLib.Core.Process.ElfInitCore
public import ProofLib.Core.Process.ElfInitWorldCore
public import ProofLib.Arm64.Process.CpuProfile
public import ProofLib.Arm64.Process.MtPhysMem
import ProofLib.Core.ModelReactiveServer
import ProofLib.Arm64.IPM.Arm64
import ProofLib.Arm64.Core.Model

/-!
# Whole-Binary ELF Process Initialization & `execve(2)` Stack Layout (`ProofLib.Process.ElfInit`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib:Proof`, whole-binary process bridge).
- **Purpose & Key Exports**:
  1. Static ELF64 header summary extractors (`computePhdrAndBrk`,
     `checkElfHeaderAndParse`), `ElfImage.loadState` non-vacuity (`loadState_ok_of_valid`),
     whole-binary `ElfRunsTo` / `ElfCorrect` / `ElfSafe` adequacy bridges
     (`elfRunsTo_of_loadState_reaches{,_at}{,_cpu}`, `elfRunsTo_of_loadState_execAt{,_at}{,_cpu}`,
     `elfRunsTo_of_loadState_{execAt,reaches}_oom{,_at}{,_cpu}`), and server
     `ElfPartialRunsTo (always := ...)` bridges (`elfPartialRunsTo_always_of_inv`,
     `elfPartialRunsTo_responsive_of_reaches`).
  2. Batch disjoint `memPool` carving (`memPool_split_at_bound`, `memPool_carve_below`,
     `memPool_carve_ranges`, `memPool_carve_above`) and `ObjLink` ELF slice bridges to `codeAt` and
     `ptsTo`.
  3. Binary-independent persistent Linux AArch64 `execve(2)` initial stack layout
     (`ExecveStackLayout`, `scanAuxvPairs`) and whole-state extraction (`loadState_stack_extract`,
     `loadState_world_init`).
-/

public section

namespace AtomSep.Process

open Arm64 Arm64.Process

/-! ## 1–3. Shared `ElfInitCore` Re-Exports & AArch64 `arm64ElfCfg` Instantiations -/

export ElfInitCore (
  cstrTotalBytes cstrFlatBytes cstrAddrsFrom
  packCStringList_eq length_cstrFlatBytes length_cstrAddrsFrom cstrFlatBytes_split_getElem
  execveStackBaseNat execveStackBase
  scanAuxvPairs scanAuxvPairs_of_not_mem scanAuxvPairs_of_mem_pairwise
  execveTableWordCount
  execveArgvPtr execveEnvpPtr execveAuxvPtr
  execveEnvpPtr_eq_argvPtr_add execveAuxvPtr_eq_envpPtr_add
  sp_and_neg16_eq_self
  computePhdrStep computePhdrLoop computePhdrAndBrk
)

open ElfInitCore

/-- Canonical NUL-terminated `"aarch64\0"` platform string placed at `AT_PLATFORM`. -/
abbrev platformCStringBytes : List (BitVec 8) :=
  arm64ElfCfg.platformBytes

/-- Initial architectural register bank after `ELF_PLAT_INIT`: `sp` set, all GPRs/SIMD/flags zero. -/
@[expose] def initMachineRegs (sp : BitVec 64) : MachineRegs :=
  { sp := sp }

/-- Byte length of the packed `argv`/`envp`/`execfn` C-string block plus final 8-byte NUL terminator. -/
abbrev execveStrBlockLen (inputs : ProcessInputs) : Nat :=
  ElfInitCore.execveStrBlockLen inputs

/-- Total byte length of `[infoBase, stackTop)`. -/
abbrev execveInfoLen (inputs : ProcessInputs) : Nat :=
  execveInfoLenFor arm64ElfCfg inputs

/-- Table alignment padding bytes (`0` or `8`) between the `AT_NULL` word and `infoBase`. -/
abbrev execveTablePadLen (inputs : ProcessInputs) : Nat :=
  execveTablePadLenFor arm64ElfCfg inputs

/-- Total byte length `8 * execveTableWordCount inputs + execveTablePadLen inputs` of `[sp, infoBase)`. -/
abbrev execveTableBytesLen (inputs : ProcessInputs) : Nat :=
  execveTableBytesLenFor arm64ElfCfg inputs

/-- Natural-number start `stackTop - execveInfoLen inputs` of the upper info block. -/
abbrev execveInfoBaseNat (inputs : ProcessInputs) : Nat :=
  execveInfoBaseNatFor arm64ElfCfg inputs

/-- Base address of the upper info block (also the `AT_RANDOM` 16-byte buffer address). -/
abbrev execveRandomAddr (inputs : ProcessInputs) : BitVec 64 :=
  execveRandomAddrFor arm64ElfCfg inputs

/-- Address of the `"aarch64\0"` `AT_PLATFORM` string in the initial stack frame. -/
abbrev execvePlatformAddr (inputs : ProcessInputs) : BitVec 64 :=
  execvePlatformAddrFor arm64ElfCfg inputs

/-- Base address of the packed `argv` C-strings in the initial stack frame. -/
abbrev execveArgvStrBase (inputs : ProcessInputs) : BitVec 64 :=
  execveArgvStrBaseFor arm64ElfCfg inputs

/-- Deterministic `argv[0..argc-1]` C-string pointers placed on the initial stack. -/
abbrev execveArgvAddrs (inputs : ProcessInputs) : List (BitVec 64) :=
  execveArgvAddrsFor arm64ElfCfg inputs

/-- Base address of the packed `envp` C-strings in the initial stack frame. -/
abbrev execveEnvpStrBase (inputs : ProcessInputs) : BitVec 64 :=
  execveEnvpStrBaseFor arm64ElfCfg inputs

/-- Deterministic `envp[0..envc-1]` C-string pointers placed on the initial stack. -/
abbrev execveEnvpAddrs (inputs : ProcessInputs) : List (BitVec 64) :=
  execveEnvpAddrsFor arm64ElfCfg inputs

/-- Deterministic `AT_EXECFN` C-string pointer placed on the initial stack. -/
abbrev execveExecfnAddr (inputs : ProcessInputs) : BitVec 64 :=
  execveExecfnAddrFor arm64ElfCfg inputs

/-- Fixed 18 non-null Linux AArch64 auxiliary-vector `(tag, val)` entries emitted by `Loader`. -/
@[expose] def execveFixedAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    List (BitVec 64 × BitVec 64) :=
  [ (AuxvTag.phdr,     phdrAddr)
  , (AuxvTag.phent,    BitVec.ofNat 64 phent)
  , (AuxvTag.phnum,    BitVec.ofNat 64 phnum)
  , (AuxvTag.pagesz,   BitVec.ofNat 64 AsmCore.Obj.pageSize)
  , (AuxvTag.base,     0#64)
  , (AuxvTag.flags,    0#64)
  , (AuxvTag.entry,    entryAddr)
  , (AuxvTag.uid,      inputs.init.auxv.uid)
  , (AuxvTag.euid,     inputs.init.auxv.euid)
  , (AuxvTag.gid,      inputs.init.auxv.gid)
  , (AuxvTag.egid,     inputs.init.auxv.egid)
  , (AuxvTag.platform, execvePlatformAddr inputs)
  , (AuxvTag.hwcap,    inputs.init.auxv.hwcap)
  , (AuxvTag.clktck,   100#64)
  , (AuxvTag.secure,   inputs.init.auxv.secure)
  , (AuxvTag.random,   execveRandomAddr inputs)
  , (AuxvTag.hwcap2,   inputs.init.auxv.hwcap2)
  , (AuxvTag.execfn,   execveExecfnAddr inputs) ]

/-- All non-null `(tag, val)` auxiliary-vector entries preceding the terminal `(AT_NULL, 0)` pair. -/
@[expose] def execveAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    List (BitVec 64 × BitVec 64) :=
  execveFixedAuxvEntries inputs phdrAddr phent phnum entryAddr ++ inputs.init.auxv.extra

/-- Natural-number initial stack pointer `sp` built by `buildInitialStack`. -/
abbrev execveInitialSpNat (inputs : ProcessInputs) : Nat :=
  execveInitialSpNatFor arm64ElfCfg inputs

/-- Initial 16-byte-aligned user stack pointer `sp` built by `buildInitialStack`. -/
abbrev execveInitialSp (inputs : ProcessInputs) : BitVec 64 :=
  execveInitialSpFor arm64ElfCfg inputs

/-- Uninitialized RW stack headroom capacity `sp - stackBase` below the initial `sp`. -/
abbrev execveStackCap (inputs : ProcessInputs) : Nat :=
  execveStackCapFor arm64ElfCfg inputs

/-- Sequence of 64-bit table words at `[sp, infoBase)`. -/
abbrev execveTableWords (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 64) :=
  execveTableWordsFor arm64ElfCfg inputs phdrAddr phent phnum entryAddr

/-- Upper info-block byte payload at `[infoBase, stackTop)`. -/
abbrev execveInfoBytes (inputs : ProcessInputs) : List (BitVec 8) :=
  execveInfoBytesFor arm64ElfCfg inputs

/-- Complete initialized byte payload at `[sp, stackTop)` built by `buildInitialStack`. -/
abbrev execveFrameBytes (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : List (BitVec 8) :=
  execveFrameBytesFor arm64ElfCfg inputs phdrAddr phent phnum entryAddr

private theorem arm64_platformBytes_le : arm64ElfCfg.platformBytes.length ≤ 8 := by decide

@[simp]
theorem length_execveArgvAddrs (inputs : ProcessInputs) :
    (execveArgvAddrs inputs).length = inputs.argv.length :=
  length_execveArgvAddrsFor arm64ElfCfg inputs

@[simp]
theorem length_execveEnvpAddrs (inputs : ProcessInputs) :
    (execveEnvpAddrs inputs).length = inputs.envp.length :=
  length_execveEnvpAddrsFor arm64ElfCfg inputs

@[simp]
theorem length_execveFixedAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (execveFixedAuxvEntries inputs phdrAddr phent phnum entryAddr).length = 18 := rfl

@[simp]
theorem length_execveAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (execveAuxvEntries inputs phdrAddr phent phnum entryAddr).length =
      18 + inputs.init.auxv.extra.length :=
  length_execveAuxvEntriesFor arm64ElfCfg inputs phdrAddr phent phnum entryAddr

theorem length_execveTableWords (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (execveTableWords inputs phdrAddr phent phnum entryAddr).length =
      execveTableWordCount inputs :=
  length_execveTableWordsFor arm64ElfCfg inputs phdrAddr phent phnum entryAddr

theorem length_execveInfoBytes {inputs : ProcessInputs}
    (hrand : inputs.init.auxv.randomBytes.length = 16) :
    (execveInfoBytes inputs).length = execveInfoLen inputs :=
  length_execveInfoBytesFor arm64ElfCfg hrand

theorem length_execveFrameBytes {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hrand : inputs.init.auxv.randomBytes.length = 16) :
    (execveFrameBytes inputs phdrAddr phent phnum entryAddr).length =
      execveTableBytesLen inputs + execveInfoLen inputs :=
  length_execveFrameBytesFor arm64ElfCfg phdrAddr phent phnum entryAddr hrand

private theorem execve_frame_budget {inputs : ProcessInputs} (hv : inputs.Valid) :
    execveTableBytesLen inputs + execveInfoLen inputs ≤
      4600 + inputs.init.stackSize / 4 ∧
    4600 + inputs.init.stackSize / 4 + 0x5fe000 ≤ inputs.init.stackSize :=
  execve_frame_budget_for arm64_platformBytes_le hv

/-- Extract `inputs.init.rlimits = {}` from `inputs.Valid`. -/
theorem rlimits_eq_default_of_valid {inputs : ProcessInputs} (hv : inputs.Valid) :
    inputs.init.rlimits = {} := by
  obtain ⟨hr1, hr2, hr3⟩ := hv.2.1.2.2.1
  cases h : inputs.init.rlimits with
  | mk a d f =>
    simp only [h] at hr1 hr2 hr3
    subst hr1; subst hr2; subst hr3; rfl

/-- Under `inputs.Valid` and `img.brkStart.toNat ≤ execveStackBaseNat inputs`,
    `buildInitialStack img inputs` succeeds with `(execveInitialSp inputs, stackRegion)`. -/
theorem buildInitialStack_eq_ok {img : ElfImage} {inputs : ProcessInputs}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ execveStackBaseNat inputs) :
    buildInitialStack img inputs =
      .ok (execveInitialSp inputs,
        { start := execveInitialSp inputs
          perm  := Perm.rw
          bytes := execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }) :=
  buildInitialStackFor_eq_ok arm64_platformBytes_le hvalid hbrk

/-- Non-vacuity of `ElfImage.loadState`: for any `WellFormed` image with
    `img.brkStart.toNat ≤ STACK_BASE_MIN`, any `inputs` satisfying `inputs.Valid`, and any CPU
    profile `cpu`, `img.loadState inputs cpu` succeeds with `.ok s0`. -/
theorem loadState_ok_of_valid {img : ElfImage} {inputs : ProcessInputs}
    (hwf : img.WellFormed = true)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (cpu : CpuProfile := .baseline) :
    ∃ s0, img.loadState inputs cpu = .ok s0 := by
  have hbase_ge : STACK_BASE_MIN ≤ execveStackBaseNat inputs := hvalid.2.1.2.1.base_floor
  have hbrk' : img.brkStart.toNat ≤ execveStackBaseNat inputs := Nat.le_trans hbrk hbase_ge
  have hbld := buildInitialStack_eq_ok hvalid hbrk'
  have hrlim := rlimits_eq_default_of_valid hvalid
  rcases hvalid with ⟨_, _, hfs⟩
  have hdirs : inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) = false := by
    rw [List.any_eq_false]
    intro d hd
    simp [inputPathValid_no_slash_dotdot (hfs.paths.1 d hd)]
  have hfiles : inputs.files.any (fun (p, bs) =>
      hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = false := by
    rw [List.any_eq_false]
    intro f hf
    have hp := inputPathValid_no_slash_dotdot (hfs.paths.2 f hf)
    have hsz : decide (f.2.length ≤ MAX_LFS_FILESIZE) = true := decide_eq_true (hfs.file_size f hf)
    rcases f with ⟨p, bs⟩
    simp [hp, hsz]
  have heval : (img.loadState inputs cpu).isOk = true := by
    unfold ElfImage.loadState
    dsimp only
    simp only [hwf, Bool.not_true, hdirs, hfiles, hrlim, Bool.false_eq_true, ↓reduceIte, hbld]
    rfl
  cases hls : img.loadState inputs cpu with
  | ok s0 => exact ⟨s0, rfl⟩
  | error _ => simp [hls, Except.isOk, Except.toBool] at heval

/-- Combined `CpuProfile` + `ProcessInputs.Valid` + `AuxvConsistent` + `ElfImage.loadState`
    non-vacuity: for any `WellFormed` image with `img.brkStart.toNat ≤ STACK_BASE_MIN` and any
    `cpu : CpuProfile`, there exist valid `inputs` consistent with `cpu` and an initial state `s0`
    such that `img.loadState inputs cpu = .ok s0`. -/
theorem loadState_ok_of_cpuProfile {img : ElfImage}
    (hwf : img.WellFormed = true)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (cpu : CpuProfile) :
    ∃ inputs s0,
      inputs.Valid ∧
      cpu.AuxvConsistent inputs.init.auxv ∧
      img.loadState inputs cpu = .ok s0 := by
  obtain ⟨inputs, hvalid, hauxv⟩ := cpu.exists_valid_processInputs_auxvConsistent
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid hwf hbrk hvalid cpu
  exact ⟨inputs, s0, hvalid, hauxv, hs0⟩

/-- Initial CPU hardware profile installed by `img.loadState inputs cpu = .ok s0`. -/
theorem loadState_cpu_eq {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.cpu = cpu :=
  AtomSep.loadState_cpu hload

private theorem loadState_mem_eq_baseline {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0) :
    ∃ s0', img.loadState inputs = .ok s0' ∧ s0'.mem = s0.mem := by
  unfold ElfImage.loadState at hload ⊢
  dsimp only at hload ⊢
  obtain ⟨hnwf, hload⟩ := except_ite_err_ok hload
  obtain ⟨hndir, hload⟩ := except_ite_err_ok hload
  obtain ⟨hnfil, hload⟩ := except_ite_err_ok hload
  obtain ⟨⟨sp, stackRegion⟩, hbld, hok⟩ := except_bind_ok hload
  obtain ⟨hras, hok⟩ := except_ite_err_ok hok
  obtain ⟨hrdata, hok⟩ := except_ite_err_ok hok
  injection hok with hs0
  subst hs0
  simp only [hnwf, hndir, hnfil, Bool.false_eq_true, ↓reduceIte, hbld, Bind.bind, Except.bind,
    hras, hrdata]
  exact ⟨_, rfl, rfl⟩

private theorem loadState_with_cpu {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) (cpu : CpuProfile) :
    let s0' : State := { s0 with cpu := cpu, sve := SveState.ofVlLen cpu.sveVl.toVlLen }
    img.loadState inputs cpu = .ok s0' ∧
    (∀ g, fullStateWorldAt g s0' = fullStateWorldAt g s0) ∧
    (∀ g, fullStateWorldTreeAt g s0' = fullStateWorldTreeAt g s0) := by
  unfold ElfImage.loadState at hload ⊢
  dsimp only at hload ⊢
  obtain ⟨hnwf, hload⟩ := except_ite_err_ok hload
  obtain ⟨hndir, hload⟩ := except_ite_err_ok hload
  obtain ⟨hnfil, hload⟩ := except_ite_err_ok hload
  obtain ⟨⟨sp, stackRegion⟩, hbld, hok⟩ := except_bind_ok hload
  obtain ⟨hras, hok⟩ := except_ite_err_ok hok
  obtain ⟨hrdata, hok⟩ := except_ite_err_ok hok
  injection hok with hs0
  subst hs0
  simp only [hnwf, hndir, hnfil, Bool.false_eq_true, ↓reduceIte, hbld, Bind.bind, Except.bind,
    hras, hrdata]
  refine ⟨rfl, fun g => ?_, fun g => ?_⟩
  · rw [fullStateWorldAt_eq, fullStateWorldAt_eq, stateBaseWorldAt_eq, stateBaseWorldAt_eq]; rfl
  · rw [fullStateWorldTreeAt_eq, fullStateWorldTreeAt_eq,
        stateBaseWorldTreeAt_eq, stateBaseWorldTreeAt_eq]; rfl

/-- Derive `MMAP_MIN_ADDR ≤ img.brkStart.toNat` and `img.brkStart.toNat + 2 ^ 40 ≤ USER_VA_LIMIT`
    from `img.WellFormed = true`, an entry point at or above `MMAP_MIN_ADDR`, and
    `img.brkStart.toNat ≤ STACK_BASE_MIN`. -/
theorem brk_bounds_of_wellFormed {img : ElfImage} {entryAddr : BitVec 64}
    (hwf : img.WellFormed = true)
    (hentry : img.entry = entryAddr)
    (hmin : MMAP_MIN_ADDR ≤ entryAddr.toNat)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN) :
    MMAP_MIN_ADDR ≤ img.brkStart.toNat ∧
    img.brkStart.toNat + 2 ^ 40 ≤ USER_VA_LIMIT := by
  unfold ElfImage.WellFormed ElfImage.WellFormedFor entryInExecRegionFor arm64ElfCfg at hwf
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨_, _⟩, _⟩, ⟨_, ⟨r, hr_mem, hr_props⟩⟩⟩, _⟩, hall⟩
  have hr_brk := hall r hr_mem
  rw [hentry] at hr_props
  have hsbm : STACK_BASE_MIN = 2 ^ 38 := rfl
  have hva : USER_VA_LIMIT = 2 ^ 48 := rfl
  exact ⟨by omega, by omega⟩

/-- Extract an `ElfImage` witness when `(ElfImage.parse elfBytes).isOk = true`. -/
theorem elfImage_parse_ok_of_isOk {elfBytes : List (BitVec 8)}
    (h : (ElfImage.parse elfBytes).isOk = true) :
    ∃ img, ElfImage.parse elfBytes = .ok img :=
  parseFor_ok_of_isOk h

/-- Structural properties guaranteed by `ElfImage.parse elfBytes = .ok img`. -/
theorem elfImage_parse_props {elfBytes : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img) :
    img.WellFormed = true ∧
    img.phent = 56 ∧
    img.phnum = listReadU16LE elfBytes 56 ∧
    img.entry = BitVec.ofNat 64 (listReadU64LE elfBytes 24) :=
  parseFor_props hparse

/-- Fast header-only summary of `img` (`entry`, `phdrVaddr`, `phent`, `phnum`, `brkStart`) computed
    solely from `hdrBytes = elfBytes.take (64 + 56 * ePhnum)` (`e_phoff = 64`). -/
theorem elfImage_parse_hdr_summary {elfBytes hdrBytes : List (BitVec 8)} {img : ElfImage}
    {ePhnum : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hhdr_ok : ObjLink.elf64HeaderOk hdrBytes ePhnum = true) :
    img.WellFormed = true ∧
    img.entry = BitVec.ofNat 64 (listReadU64LE hdrBytes 24) ∧
    img.phent = 56 ∧
    img.phnum = ePhnum ∧
    (img.phdrVaddr, img.brkStart) = computePhdrAndBrk hdrBytes :=
  parseFor_hdr_summary (eMachine := 183) hparse hhdr hhdr_ok

/-- Computable whole-binary header + parse checker keeping `img : ElfImage` existential. -/
@[expose] def checkElfHeaderAndParse (elfBytes : List (BitVec 8))
    (entry phdrVaddr : BitVec 64) (phnum : Nat) (maxBrk : Nat := STACK_BASE_MIN) : Bool :=
  checkElfHeaderAndParseFor arm64ElfCfg elfBytes entry phdrVaddr phnum maxBrk

/-- Soundness of `checkElfHeaderAndParse`. -/
theorem checkElfHeaderAndParse_sound {elfBytes : List (BitVec 8)}
    {entry phdrVaddr : BitVec 64} {phnum maxBrk : Nat}
    (h : checkElfHeaderAndParse elfBytes entry phdrVaddr phnum maxBrk = true) :
    ∃ img,
      ElfImage.parse elfBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = entry ∧
      img.phdrVaddr = phdrVaddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ maxBrk :=
  checkElfHeaderAndParseFor_sound h

/-- Raw `ElfRunsTo` adequacy at VA slot granularity `g` from `ExecAt`. -/
theorem elfRunsTo_of_loadState_execAt_raw_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  obtain ⟨s0_base, hs0_base⟩ := hload_ok inputs hpre
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_adequacy_at g (htop inputs hpre) (hrlim inputs hpre) hs0 ?_⟩
  rw [hw_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Raw `ElfRunsTo` adequacy from `ExecAt` when `loadState` non-vacuity is supplied directly. -/
theorem elfRunsTo_of_loadState_execAt_raw {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorld s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_raw_at .gib64 hparse htop hrlim hload_ok fun inputs s0 hpre hs0 => by
    rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0

/-- Raw `ElfRunsTo` adequacy at VA slot granularity `g` from `Reaches ... (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_raw_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_raw_at g hparse htop hrlim hload_ok fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Raw `ElfRunsTo` adequacy from `Reaches ... (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_raw {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_raw hparse htop hrlim hload_ok fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from `ExecAt`, exposing
    `cpuPre cpu`, `cpu.AuxvConsistent inputs.init.auxv`, and `img.loadState inputs cpu = .ok s0`. -/
theorem elfRunsTo_of_loadState_execAt_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv cpu
  exact ⟨s0, hs0, elf_loadState_adequacy_at g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec cpu inputs s0 hcpu hpre hauxv hs0)⟩

/-- Whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from `Reaches ... ⌜False⌝`,
    exposing `cpuPre cpu`, `cpu.AuxvConsistent inputs.init.auxv`, and
    `img.loadState inputs cpu = .ok s0`. -/
theorem elfRunsTo_of_loadState_reaches_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_at_cpu g cpuPre hparse hbrk hvalid
    fun cpu inputs s0 hcpu hpre hauxv hs0 =>
      (hrun cpu inputs s0 hcpu hpre hauxv hs0).to_execAt fun _ => false_elim _

/-- Whole-binary `ElfRunsTo` adequacy at `.gib64` granularity from `Reaches ... ⌜False⌝`,
    exposing `cpuPre cpu`, `cpu.AuxvConsistent inputs.init.auxv`, and
    `img.loadState inputs cpu = .ok s0`. -/
theorem elfRunsTo_of_loadState_reaches_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_reaches_at_cpu .gib64 cpuPre hparse hbrk hvalid
    fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hrun cpu inputs s0 hcpu hpre hauxv hs0

/-- Whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from `ExecAt`. -/
theorem elfRunsTo_of_loadState_execAt_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_raw_at g hparse
    (fun inputs hpre => (hvalid inputs hpre).2.1.2.1.top_aligned.2)
    (fun inputs hpre => rlimits_eq_default_of_valid (hvalid inputs hpre))
    (fun inputs hpre => loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre))
    hexec

/-- Whole-binary `ElfRunsTo` adequacy from `ExecAt`: automatically discharges `loadState`
    existence via `loadState_ok_of_valid`. -/
theorem elfRunsTo_of_loadState_execAt {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorld s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_raw hparse
    (fun inputs hpre => (hvalid inputs hpre).2.1.2.1.top_aligned.2)
    (fun inputs hpre => rlimits_eq_default_of_valid (hvalid inputs hpre))
    (fun inputs hpre => loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre))
    hexec

/-- Whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from `Reaches ... ⌜False⌝`. -/
theorem elfRunsTo_of_loadState_reaches_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_at g hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Whole-binary `ElfRunsTo` adequacy from `Reaches (post inputs) img.entry (fullStateWorld s0)
    (fun _ => ⌜False⌝)`: automatically discharges `loadState` existence under `inputs.Valid` and
    `img.brkStart.toNat ≤ STACK_BASE_MIN`. -/
theorem elfRunsTo_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Direct OOM-mode raw `ElfRunsTo` adequacy at VA slot granularity `g` from `ExecAt`:
    discharges `ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem` directly from
    `oomAllowed ∗ fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry` with zero `physMemAvail`
    shifting or `minPhysMem` headroom hypothesis. -/
theorem elfRunsTo_of_loadState_execAt_oom_raw_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0) ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  obtain ⟨s0_base, hs0_base⟩ := hload_ok inputs hpre
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_adequacy_oom_at g (htop inputs hpre) (hrlim inputs hpre) hs0 ?_⟩
  rw [hw_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from `ExecAt`,
    exposing `cpuPre cpu`, `cpu.AuxvConsistent inputs.init.auxv`, and
    `img.loadState inputs cpu = .ok s0`. -/
theorem elfRunsTo_of_loadState_execAt_oom_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0) ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv cpu
  exact ⟨s0, hs0, elf_loadState_adequacy_oom_at g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec cpu inputs s0 hcpu hpre hauxv hs0)⟩

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... (oomAllowed ∗ fullStateWorldAt g s0) (fun _ => ⌜False⌝)`, exposing `cpuPre cpu`,
    `cpu.AuxvConsistent inputs.init.auxv`, and `img.loadState inputs cpu = .ok s0`. -/
theorem elfRunsTo_of_loadState_reaches_oom_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry (oomAllowed ∗ fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_oom_at_cpu g cpuPre hparse hbrk hvalid
    fun cpu inputs s0 hcpu hpre hauxv hs0 =>
      (hrun cpu inputs s0 hcpu hpre hauxv hs0).to_execAt fun _ => false_elim _

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... (oomAllowed ∗ fullStateWorld s0) (fun _ => ⌜False⌝)`, exposing `cpuPre cpu`,
    `cpu.AuxvConsistent inputs.init.auxv`, and `img.loadState inputs cpu = .ok s0`. -/
theorem elfRunsTo_of_loadState_reaches_oom_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry (oomAllowed ∗ fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_reaches_oom_at_cpu .gib64 cpuPre hparse hbrk hvalid
    fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hrun cpu inputs s0 hcpu hpre hauxv hs0

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from `ExecAt`. -/
theorem elfRunsTo_of_loadState_execAt_oom_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0) ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_oom_raw_at g hparse
    (fun inputs hpre => (hvalid inputs hpre).2.1.2.1.top_aligned.2)
    (fun inputs hpre => rlimits_eq_default_of_valid (hvalid inputs hpre))
    (fun inputs hpre => loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre))
    hexec

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at `.gib64` granularity from `ExecAt`. -/
theorem elfRunsTo_of_loadState_execAt_oom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0) ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_oom_at .gib64 hparse hbrk hvalid fun inputs s0 hpre hs0 => by
    rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... (oomAllowed ∗ fullStateWorldAt g s0) (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_oom_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (oomAllowed ∗ fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_oom_at g hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... (oomAllowed ∗ fullStateWorld s0) (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_oom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (oomAllowed ∗ fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_oom hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Single-threaded `Arm64.State` whole-binary `SingleElfRunsTo` adequacy at VA slot granularity `g`
    from `Reaches ... (fullStateWorldAt g s0) (fun _ => ⌜False⌝)`. -/
theorem singleElfRunsTo_of_loadState_reaches_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    SingleElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  obtain ⟨s0_base, hs0_base⟩ :=
    loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre)
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_adequacy_singleState_at g
    (hvalid inputs hpre).2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid (hvalid inputs hpre)) hs0 ?_⟩
  rw [hw_eq g]
  exact Entails.trans (sepConj_elim_right _ _)
    ((hrun inputs s0_base hpre hs0_base).to_execAt fun _ => false_elim _)

/-- Single-threaded `Arm64.State` whole-binary `SingleElfRunsTo` adequacy from
    `Reaches (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)`. -/
theorem singleElfRunsTo_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    SingleElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  singleElfRunsTo_of_loadState_reaches_at .gib64 hparse hbrk hvalid fun inputs s0 hpre hs0 => by
    rw [fullStateWorldAt_gib64]; exact hrun inputs s0 hpre hs0

/-- `CpuProfile`-aware single-threaded `Arm64.State` whole-binary `SingleElfRunsTo` adequacy at VA
    slot granularity `g`, passing `cpuPre cpu`, `cpu.AuxvConsistent inputs.init.auxv`, and
    `fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu` to `hrun`. -/
theorem singleElfRunsTo_of_loadState_reaches_at_cpu (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu) (fun _ => ⌜False⌝)) :
    SingleElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨s0_base, hs0_base⟩ :=
    loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre)
  obtain ⟨hs0, _, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_adequacy_singleState_at_cpu g
    (hvalid inputs hpre).2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid (hvalid inputs hpre)) hs0 ?_⟩
  exact Entails.trans (sepConj_elim_right _ _)
    ((hrun cpu inputs _ hcpu hpre hauxv hs0).to_execAt fun _ => false_elim _)

/-- `CpuProfile`-aware single-threaded `Arm64.State` whole-binary `SingleElfRunsTo` adequacy at
    `.gib64` granularity, minting persistent `cpuProfileOwn s0.cpu`. -/
theorem singleElfRunsTo_of_loadState_reaches_cpu {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorld s0 ∗ cpuProfileOwn s0.cpu) (fun _ => ⌜False⌝)) :
    SingleElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  singleElfRunsTo_of_loadState_reaches_at_cpu .gib64 hparse hbrk hvalid fun cpu inputs s0 hcpu hpre hauxv hs0 => by
    rw [fullStateWorldAt_gib64]; exact hrun cpu inputs s0 hcpu hpre hauxv hs0

/-- Direct OOM-mode single-threaded `Arm64.State` whole-binary `SingleElfRunsTo` adequacy at VA
    slot granularity `g` from `Reaches ... (oomAllowed ∗ fullStateWorldAt g s0) (fun _ => ⌜False⌝)`. -/
theorem singleElfRunsTo_of_loadState_reaches_oom_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (oomAllowed ∗ fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    SingleElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  obtain ⟨s0_base, hs0_base⟩ :=
    loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre)
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_adequacy_oom_singleState_at g
    (hvalid inputs hpre).2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid (hvalid inputs hpre)) hs0 ?_⟩
  rw [hw_eq g]
  exact (hrun inputs s0_base hpre hs0_base).to_execAt fun _ => false_elim _

/-- Direct OOM-mode single-threaded `Arm64.State` whole-binary `SingleElfRunsTo` adequacy at `.gib64`
    granularity from `Reaches ... (oomAllowed ∗ fullStateWorld s0) (fun _ => ⌜False⌝)`. -/
theorem singleElfRunsTo_of_loadState_reaches_oom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (oomAllowed ∗ fullStateWorld s0) (fun _ => ⌜False⌝)) :
    SingleElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  singleElfRunsTo_of_loadState_reaches_oom_at .gib64 hparse hbrk hvalid fun inputs s0 hpre hs0 => by
    rw [fullStateWorldAt_gib64]; exact hrun inputs s0 hpre hs0

/-- Raw `ElfRunsTo` adequacy over an arbitrary `prog : Program` at VA slot granularity `g` from
    `ExecAtProg`. -/
theorem elfRunsTo_of_loadState_execAt_prog_raw_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s') (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAtProg prog hstep (post inputs) img.entry)
    (hallow : prog.threading = .singleThread := by rfl) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  obtain ⟨s0_base, hs0_base⟩ := hload_ok inputs hpre
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_adequacy_prog_at prog hstep g (htop inputs hpre) (hrlim inputs hpre)
    hs0 ?_ hallow⟩
  rw [hw_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` at VA slot granularity `g`
    from `ExecAtProg`. -/
theorem elfRunsTo_of_loadState_execAt_prog_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s') (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAtProg prog hstep (post inputs) img.entry)
    (hallow : prog.threading = .singleThread := by rfl) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_prog_raw_at prog hstep g hparse
    (fun inputs hpre => (hvalid inputs hpre).2.1.2.1.top_aligned.2)
    (fun inputs hpre => rlimits_eq_default_of_valid (hvalid inputs hpre))
    (fun inputs hpre => loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre))
    hexec hallow

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` from `ExecAtProg`. -/
theorem elfRunsTo_of_loadState_execAt_prog (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorld s0 ⊢ ExecAtProg prog hstep (post inputs) img.entry)
    (hallow : prog.threading = .singleThread := by rfl) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_prog_at prog hstep .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0) hallow

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` at VA slot granularity `g`
    from `ReachesProg ... ⌜False⌝`. -/
theorem elfRunsTo_of_loadState_reaches_prog_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s') (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      ReachesProg prog hstep (post inputs) img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝))
    (hallow : prog.threading = .singleThread := by rfl) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_prog_at prog hstep g hparse hbrk hvalid (fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _) hallow

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` from
    `ReachesProg ... ⌜False⌝`. -/
theorem elfRunsTo_of_loadState_reaches_prog (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      ReachesProg prog hstep (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝))
    (hallow : prog.threading = .singleThread := by rfl) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_prog prog hstep hparse hbrk hvalid (fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _) hallow

/-- Whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from `ExecAt`, initializing
    `fsTreeOwn .full s0.fs.tree` via `fullStateWorldTreeAt g s0`. -/
theorem elfRunsTo_of_loadState_execAt_fsTree_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldTreeAt g s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  obtain ⟨s0_base, hs0_base⟩ :=
    loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre)
  obtain ⟨hs0, _, hwt_eq⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_adequacy_fsTree_at g
    (hvalid inputs hpre).2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid (hvalid inputs hpre)) hs0 ?_⟩
  rw [hwt_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Whole-binary `ElfRunsTo` adequacy at `.gib64` granularity from `ExecAt`, initializing
    `fsTreeOwn .full s0.fs.tree` via `fullStateWorldTree s0`. -/
theorem elfRunsTo_of_loadState_execAt_fsTree
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldTree s0 ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_fsTree_at .gib64 hparse hbrk hvalid fun inputs s0 hpre hs0 => by
    rw [fullStateWorldTreeAt_gib64]; exact hexec inputs s0 hpre hs0

/-- Whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from `Reaches ... ⌜False⌝`,
    initializing `fsTreeOwn .full s0.fs.tree`. -/
theorem elfRunsTo_of_loadState_reaches_fsTree_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorldTreeAt g s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_fsTree_at g hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Whole-binary `ElfRunsTo` adequacy at `.gib64` granularity from `Reaches ... ⌜False⌝`,
    initializing `fsTreeOwn .full s0.fs.tree`. -/
theorem elfRunsTo_of_loadState_reaches_fsTree
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorldTree s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_reaches_fsTree_at .gib64 hparse hbrk hvalid fun inputs s0 hpre hs0 => by
    rw [fullStateWorldTreeAt_gib64]; exact hrun inputs s0 hpre hs0

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at VA slot granularity `g`, initializing
    `fsTreeOwn .full s0.fs.tree`. -/
theorem elfRunsTo_of_loadState_execAt_oom_fsTree_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldTreeAt g s0) ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  obtain ⟨s0_base, hs0_base⟩ :=
    loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre)
  obtain ⟨hs0, _, hwt_eq⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_adequacy_oom_fsTree_at g
    (hvalid inputs hpre).2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid (hvalid inputs hpre)) hs0 ?_⟩
  rw [hwt_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at `.gib64` granularity, initializing
    `fsTreeOwn .full s0.fs.tree`. -/
theorem elfRunsTo_of_loadState_execAt_oom_fsTree
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldTree s0) ⊢ ExecAt (post inputs) img.entry) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_oom_fsTree_at .gib64 hparse hbrk hvalid fun inputs s0 hpre hs0 => by
    rw [fullStateWorldTreeAt_gib64]; exact hexec inputs s0 hpre hs0

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... (oomAllowed ∗ fullStateWorldTreeAt g s0) (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_oom_fsTree_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (oomAllowed ∗ fullStateWorldTreeAt g s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_oom_fsTree_at g hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Direct OOM-mode whole-binary `ElfRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... (oomAllowed ∗ fullStateWorldTree s0) (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_oom_fsTree
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (oomAllowed ∗ fullStateWorldTree s0) (fun _ => ⌜False⌝)) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_reaches_oom_fsTree_at .gib64 hparse hbrk hvalid fun inputs s0 hpre hs0 => by
    rw [fullStateWorldTreeAt_gib64]; exact hrun inputs s0 hpre hs0

/-- Raw `ElfRunsTo` adequacy over an arbitrary `prog : Program` at VA slot granularity `g` from
    `ExecAtProg`, initializing `fsTreeOwn .full s0.fs.tree`. -/
theorem elfRunsTo_of_loadState_execAt_prog_fsTree_raw_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s') (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (htop : ∀ inputs, pre inputs → inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : ∀ inputs, pre inputs → inputs.init.rlimits = {})
    (hload_ok : ∀ inputs, pre inputs → ∃ s0, img.loadState inputs = .ok s0)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldTreeAt g s0 ⊢ ExecAtProg prog hstep (post inputs) img.entry)
    (hallow : prog.threading = .singleThread := by rfl) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  obtain ⟨s0_base, hs0_base⟩ := hload_ok inputs hpre
  obtain ⟨hs0, _, hwt_eq⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_adequacy_prog_fsTree_at prog hstep g (htop inputs hpre)
    (hrlim inputs hpre) hs0 ?_ hallow⟩
  rw [hwt_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` at VA slot granularity `g`
    from `ExecAtProg`, initializing `fsTreeOwn .full s0.fs.tree`. -/
theorem elfRunsTo_of_loadState_execAt_prog_fsTree_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s') (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldTreeAt g s0 ⊢ ExecAtProg prog hstep (post inputs) img.entry)
    (hallow : prog.threading = .singleThread := by rfl) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_prog_fsTree_raw_at prog hstep g hparse
    (fun inputs hpre => (hvalid inputs hpre).2.1.2.1.top_aligned.2)
    (fun inputs hpre => rlimits_eq_default_of_valid (hvalid inputs hpre))
    (fun inputs hpre => loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk (hvalid inputs hpre))
    hexec hallow

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` at `.gib64` granularity
    from `ExecAtProg`, initializing `fsTreeOwn .full s0.fs.tree`. -/
theorem elfRunsTo_of_loadState_execAt_prog_fsTree (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      fullStateWorldTree s0 ⊢ ExecAtProg prog hstep (post inputs) img.entry)
    (hallow : prog.threading = .singleThread := by rfl) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_prog_fsTree_at prog hstep .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by
      rw [fullStateWorldTreeAt_gib64]; exact hexec inputs s0 hpre hs0) hallow

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` at VA slot granularity `g`
    from `ReachesProg ... ⌜False⌝`, initializing `fsTreeOwn .full s0.fs.tree`. -/
theorem elfRunsTo_of_loadState_reaches_prog_fsTree_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s') (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      ReachesProg prog hstep (post inputs) img.entry (fullStateWorldTreeAt g s0) (fun _ => ⌜False⌝))
    (hallow : prog.threading = .singleThread := by rfl) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_prog_fsTree_at prog hstep g hparse hbrk hvalid (fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _) hallow

/-- Whole-binary `ElfRunsTo` adequacy over an arbitrary `prog : Program` at `.gib64` granularity
    from `ReachesProg ... ⌜False⌝`, initializing `fsTreeOwn .full s0.fs.tree`. -/
theorem elfRunsTo_of_loadState_reaches_prog_fsTree (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      ReachesProg prog hstep (post inputs) img.entry (fullStateWorldTree s0) (fun _ => ⌜False⌝))
    (hallow : prog.threading = .singleThread := by rfl) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_reaches_prog_fsTree_at prog hstep .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by
      rw [fullStateWorldTreeAt_gib64]; exact hrun inputs s0 hpre hs0) hallow

/-- Whole-binary ELF adequacy with excused stop (`onStop inputs`) at VA slot granularity `g`:
    under `inputs.Valid` and `img.brkStart.toNat ≤ STACK_BASE_MIN`, loading `img` succeeds and
    execution either satisfies `ProcessRunsTo Program.pureMem (MtState.ofSingle s0) (post inputs) (oom inputs)` or
    reaches a `.Running` state `u` satisfying `onStop inputs u`. -/
theorem elf_loadState_runsTo_or_stop_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop} {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorldAt g s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry) :
    ∀ inputs, pre inputs →
      ∃ s0, img.loadState inputs = .ok s0 ∧
        (ProcessRunsTo Program.pureMem (MtState.ofSingle s0) (post inputs) (oom inputs) ∨
          (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop inputs u)) := by
  intro inputs hpre
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  exact ⟨s0, hs0, elf_loadState_adequacy_or_stop_at g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec inputs s0 hpre hs0)⟩

/-- Whole-binary ELF adequacy with excused stop (`onStop inputs`) from `ExecAt`. -/
theorem elf_loadState_runsTo_or_stop {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop} {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry) :
    ∀ inputs, pre inputs →
      ∃ s0, img.loadState inputs = .ok s0 ∧
        (ProcessRunsTo Program.pureMem (MtState.ofSingle s0) (post inputs) (oom inputs) ∨
          (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop inputs u)) :=
  elf_loadState_runsTo_or_stop_at .gib64 hparse hbrk hvalid fun inputs s0 hpre hs0 => by
    rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0

/-- Whole-binary ELF adequacy with excused stop (`onStop inputs`) from `Reaches ... ⌜False⌝`. -/
theorem elf_loadState_runsTo_or_stop_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop} {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ stopAllowed (onStop inputs)) (fun _ => ⌜False⌝)) :
    ∀ inputs, pre inputs →
      ∃ s0, img.loadState inputs = .ok s0 ∧
        (ProcessRunsTo Program.pureMem (MtState.ofSingle s0) (post inputs) (oom inputs) ∨
          (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop inputs u)) :=
  elf_loadState_runsTo_or_stop hparse hbrk hvalid fun inputs s0 hpre hs0 =>
    (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _

/-- Whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from `ExecAt` with
    excused non-terminating stops (`onStop`). -/
theorem elfPartialRunsTo_of_loadState_execAt_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop} {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorldAt g s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0_base, hs0_base⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_partial_adequacy_at g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 ?_
    (fun u mu mon his => hstop_part inputs u mu mon hpre his)⟩
  rw [hw_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Whole-binary `ElfPartialRunsTo` adequacy from `ExecAt` with excused non-terminating stops. -/
theorem elfPartialRunsTo_of_loadState_execAt {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop} {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_at .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0)
    hstop_part

/-- Whole-binary `ElfPartialRunsTo` adequacy from `Reaches ... ⌜False⌝` with excused stops. -/
theorem elfPartialRunsTo_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop} {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ stopAllowed (onStop inputs)) (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hstop_part

private theorem partialStop_to_mt_processPartialRunsTo {onExit : ProcessOutcome → Prop}
    {oom : MtState → Prop} {u : State} {mu : MtState} {mon : Bool}
    (his : IsSingleThreadMonOf mu u mon)
    (hsig : SingleSigInv u)
    (hpart : partialStop onExit u)
    (hmon : ∀ s ms, Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ProcessPartialRunsTo Program.pureMem mu onExit oom := by
  intro ms' tr hmt_steps
  obtain ⟨s', his', hs'_steps⟩ :=
    mt_to_single_stepsTrace_of_isSingle his.1 hmt_steps hmon
      (no_trap_of_singleProcessPartialRunsTo hpart) hsig
  refine ⟨trivial, ?_⟩
  rcases (hpart s' tr hs'_steps).2 with ⟨out, hterm, hpost, htr⟩ | ⟨_, hfalse⟩ | ⟨hrun, hprog⟩
  · exact Or.inl ⟨out, (terminatedOutcome_of_isSingle his').mpr hterm, hpost, htr⟩
  · exact False.elim hfalse
  · exact Or.inr (Or.inr ⟨(procStatus_of_isSingle his').trans hrun,
      mtStepU_progress_of_single his' hprog⟩)

private theorem elfPartialRunsTo_of_loadState_execAt_at_sig (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop} {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorldAt g s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0_base, hs0_base⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_partial_adequacy_at_sig g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 ?_
    (fun u mu mon his hsig => hstop_part inputs u mu mon hpre his hsig)⟩
  rw [hw_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Whole-binary `ElfPartialRunsTo` adequacy from `ExecAt` under `stopAllowed (partialStop _)`,
    lifting single-threaded `partialStop` across `ExclMonReady` via `MtCompat`. -/
theorem elfPartialRunsTo_of_loadState_execAt_partialStop {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ stopAllowed (partialStop (post inputs))) ⊢
        ExecAt (post inputs) img.entry)
    (hmon : ∀ inputs u s ms, pre inputs → partialStop (post inputs) u →
      Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_at_sig .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0)
    (fun inputs u _ _ hpre his hsig _ h =>
      partialStop_to_mt_processPartialRunsTo his hsig h (hmon inputs u · · hpre h))

/-- Whole-binary `ElfPartialRunsTo` adequacy from `Reaches ... ⌜False⌝` under
    `stopAllowed (partialStop _)`, lifting single-threaded `partialStop` across `ExclMonReady`. -/
theorem elfPartialRunsTo_of_loadState_reaches_partialStop {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ stopAllowed (partialStop (post inputs))) (fun _ => ⌜False⌝))
    (hmon : ∀ inputs u s ms, pre inputs → partialStop (post inputs) u →
      Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_partialStop hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hmon

/-- Unconditional monitor-aware whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g`
    from `ExecAt` with `stopAllowedMon (onStop inputs)` and zero `ExclMonReady` side-condition. -/
theorem elfPartialRunsTo_of_loadState_execAt_mon_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop} {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorldAt g s0 ∗ stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0_base, hs0_base⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_partial_adequacy_mon_at g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 ?_
    (fun u mu mon his => hstop_part inputs u mu mon hpre his)⟩
  rw [hw_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Unconditional monitor-aware whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity
    from `ExecAt` with `stopAllowedMon (onStop inputs)` and zero `ExclMonReady` side-condition. -/
theorem elfPartialRunsTo_of_loadState_execAt_mon {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop} {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_mon_at .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0)
    hstop_part

/-- Unconditional monitor-aware whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g`
    from `Reaches ... ⌜False⌝` with `stopAllowedMon (onStop inputs)`. -/
theorem elfPartialRunsTo_of_loadState_reaches_mon_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop} {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorldAt g s0 ∗ stopAllowedMon (onStop inputs)) (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_mon_at g hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hstop_part

/-- Unconditional monitor-aware whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity
    from `Reaches ... ⌜False⌝` with `stopAllowedMon (onStop inputs)`. -/
theorem elfPartialRunsTo_of_loadState_reaches_mon {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop} {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ stopAllowedMon (onStop inputs)) (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_mon hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hstop_part

private theorem elfPartialRunsTo_of_loadState_execAt_mon_at_sig (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop} {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorldAt g s0 ∗ stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0_base, hs0_base⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_partial_adequacy_mon_at_sig g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 ?_
    (fun u mu mon his hsig => hstop_part inputs u mu mon hpre his hsig)⟩
  rw [hw_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Unconditional whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `ExecAt` under `stopAllowedMon (partialStopMon _)` with zero `ExclMonReady` side-condition. -/
theorem elfPartialRunsTo_of_loadState_execAt_partialStopMon_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorldAt g s0 ∗ stopAllowedMon (partialStopMon (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_mon_at_sig g hparse hbrk hvalid hexec
    (fun _ _ _ _ _ his hsig _ h => partialStopMon_to_mt_processPartialRunsTo his h hsig)

/-- Unconditional whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `ExecAt` under `stopAllowedMon (partialStopMon _)` with zero `ExclMonReady` side-condition. -/
theorem elfPartialRunsTo_of_loadState_execAt_partialStopMon {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (fullStateWorld s0 ∗ stopAllowedMon (partialStopMon (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_partialStopMon_at .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0)

/-- Unconditional whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... ⌜False⌝` under `stopAllowedMon (partialStopMon _)` with zero `ExclMonReady`
    side-condition. -/
theorem elfPartialRunsTo_of_loadState_reaches_partialStopMon_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorldAt g s0 ∗ stopAllowedMon (partialStopMon (post inputs))) (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_partialStopMon_at g hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)

/-- Unconditional whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... ⌜False⌝` under `stopAllowedMon (partialStopMon _)` with zero `ExclMonReady`
    side-condition. -/
theorem elfPartialRunsTo_of_loadState_reaches_partialStopMon {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ stopAllowedMon (partialStopMon (post inputs))) (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_partialStopMon hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `ExecAt` with simultaneous `oomAllowed` and excused non-terminating stops (`onStop`),
    requiring zero `ExclMonReady` side-condition. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0_base, hs0_base⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_partial_adequacy_oom_at g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 ?_
    (fun u mu mon his => hstop_part inputs u mu mon hpre his)⟩
  rw [hw_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `ExecAt` with simultaneous `oomAllowed` and excused non-terminating stops. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_at .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0)
    hstop_part

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... ⌜False⌝` with simultaneous `oomAllowed` and excused stops. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed (onStop inputs)) (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_at g hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hstop_part

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... ⌜False⌝` with simultaneous `oomAllowed` and excused stops. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowed (onStop inputs)) (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hstop_part

private theorem elfPartialRunsTo_of_loadState_execAt_oom_at_sig (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0_base, hs0_base⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_partial_adequacy_oom_at_sig g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 ?_
    (fun u mu mon his hsig => hstop_part inputs u mu mon hpre his hsig)⟩
  rw [hw_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `ExecAt` under simultaneous `oomAllowed` and `stopAllowed (partialStop _)`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_partialStop_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed (partialStop (post inputs))) ⊢
        ExecAt (post inputs) img.entry)
    (hmon : ∀ inputs u s ms, pre inputs →
      partialStop (post inputs) u →
      Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_at_sig g hparse hbrk hvalid hexec
    (fun inputs u _ _ hpre his hsig _ h =>
      partialStop_to_mt_processPartialRunsTo his hsig h (hmon inputs u · · hpre h))

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `ExecAt` under simultaneous `oomAllowed` and `stopAllowed (partialStop _)`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_partialStop
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowed (partialStop (post inputs))) ⊢
        ExecAt (post inputs) img.entry)
    (hmon : ∀ inputs u s ms, pre inputs →
      partialStop (post inputs) u →
      Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_partialStop_at .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0)
    hmon

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... ⌜False⌝` under simultaneous `oomAllowed` and `stopAllowed (partialStop _)`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_partialStop_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed (partialStop (post inputs)))
        (fun _ => ⌜False⌝))
    (hmon : ∀ inputs u s ms, pre inputs →
      partialStop (post inputs) u →
      Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_partialStop_at g hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hmon

/-- Direct OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... ⌜False⌝` under simultaneous `oomAllowed` and `stopAllowed (partialStop _)`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_partialStop
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowed (partialStop (post inputs)))
        (fun _ => ⌜False⌝))
    (hmon : ∀ inputs u s ms, pre inputs →
      partialStop (post inputs) u →
      Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_partialStop hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hmon

/-- Direct OOM-mode monitor-aware whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g`
    from `ExecAt` with simultaneous `oomAllowed` and `stopAllowedMon (onStop inputs)`, requiring
    zero `ExclMonReady` side-condition. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_mon_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0_base, hs0_base⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_partial_adequacy_oom_mon_at g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 ?_
    (fun u mu mon his => hstop_part inputs u mu mon hpre his)⟩
  rw [hw_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Direct OOM-mode monitor-aware whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity
    from `ExecAt` with simultaneous `oomAllowed` and `stopAllowedMon (onStop inputs)`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_mon
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_mon_at .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0)
    hstop_part

/-- Direct OOM-mode monitor-aware whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g`
    from `Reaches ... ⌜False⌝` with simultaneous `oomAllowed` and `stopAllowedMon (onStop inputs)`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_mon_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowedMon (onStop inputs)) (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_mon_at g hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hstop_part

/-- Direct OOM-mode monitor-aware whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity
    from `Reaches ... ⌜False⌝` with simultaneous `oomAllowed` and `stopAllowedMon (onStop inputs)`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_mon
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowedMon (onStop inputs)) (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_mon hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)
    hstop_part

private theorem elfPartialRunsTo_of_loadState_execAt_oom_mon_at_sig (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre _ => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0_base, hs0_base⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv
  obtain ⟨hs0, hw_eq, _⟩ := loadState_with_cpu hs0_base cpu
  refine ⟨_, hs0, elf_loadState_partial_adequacy_oom_mon_at_sig g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 ?_
    (fun u mu mon his hsig => hstop_part inputs u mu mon hpre his hsig)⟩
  rw [hw_eq g]
  exact hexec inputs s0_base hpre hs0_base

/-- Unconditional OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `ExecAt` under simultaneous `oomAllowed` and `stopAllowedMon (partialStopMon _)` with zero
    `ExclMonReady` side-condition. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_partialStopMon_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowedMon (partialStopMon (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_mon_at_sig g hparse hbrk hvalid hexec
    (fun _ _ _ _ _ his hsig _ h => partialStopMon_to_mt_processPartialRunsTo his h hsig)

/-- Unconditional OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `ExecAt` under simultaneous `oomAllowed` and `stopAllowedMon (partialStopMon _)` with zero
    `ExclMonReady` side-condition. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_partialStopMon
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowedMon (partialStopMon (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_partialStopMon_at .gib64 hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => by rw [fullStateWorldAt_gib64]; exact hexec inputs s0 hpre hs0)

/-- Unconditional OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... ⌜False⌝` under simultaneous `oomAllowed` and `stopAllowedMon (partialStopMon _)`
    with zero `ExclMonReady` side-condition. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowedMon (partialStopMon (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_partialStopMon_at g hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)

/-- Unconditional OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... ⌜False⌝` under simultaneous `oomAllowed` and `stopAllowedMon (partialStopMon _)`
    with zero `ExclMonReady` side-condition. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowedMon (partialStopMon (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_partialStopMon hparse hbrk hvalid
    (fun inputs s0 hpre hs0 => (hrun inputs s0 hpre hs0).to_execAt fun _ => false_elim _)

/-- Whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from `ExecAt`, exposing
    `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent inputs.init.auxv`, and persistent
    `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop} {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv cpu
  exact ⟨s0, hs0, elf_loadState_partial_adequacy_at_cpu g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec cpu inputs s0 hcpu hpre hauxv hs0)
    (fun u mu mon his => hstop_part inputs u mu mon hpre his)⟩

/-- Whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from `ExecAt`, exposing
    `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop} {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hexec cpu inputs s0 hcpu hpre hauxv hs0)
    hstop_part

/-- Whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from `Reaches ... ⌜False⌝`,
    exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop} {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowed (onStop inputs))
        (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_at_cpu g cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 =>
      (hrun cpu inputs s0 hcpu hpre hauxv hs0).to_execAt fun _ => false_elim _)
    hstop_part

/-- Whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from `Reaches ... ⌜False⌝`,
    exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop} {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowed (onStop inputs))
        (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_reaches_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hrun cpu inputs s0 hcpu hpre hauxv hs0)
    hstop_part

theorem elfPartialRunsTo_of_loadState_execAt_at_cpu_sig (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {onStop : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv cpu
  exact ⟨s0, hs0, elf_loadState_partial_adequacy_at_cpu_sig g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec cpu inputs s0 hcpu hpre hauxv hs0)
    (fun u mu mon his hsig => hstop_part inputs u mu mon hpre his hsig)⟩

/-- Whole-binary `ElfPartialRunsTo` adequacy from `ExecAt` with `stopAllowed (partialStop _)`,
    exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_partialStop_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowed (partialStop (post inputs))) ⊢
        ExecAt (post inputs) img.entry)
    (hmon : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running →
      partialStop (post inputs) u →
      ∀ s ms, Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_at_cpu_sig .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hexec cpu inputs s0 hcpu hpre hauxv hs0)
    (fun inputs u mu mon hpre his hsig hrun hpart =>
      partialStop_to_mt_processPartialRunsTo his hsig hpart (hmon inputs u mu mon hpre his hrun hpart))

/-- Whole-binary `ElfPartialRunsTo` adequacy from `Reaches ... ⌜False⌝` with
    `stopAllowed (partialStop _)`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and
    `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_partialStop_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowed (partialStop (post inputs)))
        (fun _ => ⌜False⌝))
    (hmon : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running →
      partialStop (post inputs) u →
      ∀ s ms, Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_partialStop_cpu cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 =>
      (hrun cpu inputs s0 hcpu hpre hauxv hs0).to_execAt fun _ => false_elim _)
    hmon

/-- Monitor-aware whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `ExecAt`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_mon_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop} {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv cpu
  exact ⟨s0, hs0, elf_loadState_partial_adequacy_mon_at_cpu g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec cpu inputs s0 hcpu hpre hauxv hs0)
    (fun u mu mon his => hstop_part inputs u mu mon hpre his)⟩

/-- Monitor-aware whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from `ExecAt`,
    exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_mon_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop} {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_mon_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hexec cpu inputs s0 hcpu hpre hauxv hs0)
    hstop_part

/-- Monitor-aware whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... ⌜False⌝`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and
    `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_mon_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop} {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowedMon (onStop inputs))
        (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_mon_at_cpu g cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 =>
      (hrun cpu inputs s0 hcpu hpre hauxv hs0).to_execAt fun _ => false_elim _)
    hstop_part

/-- Monitor-aware whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... ⌜False⌝`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and
    `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_mon_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop} {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowedMon (onStop inputs))
        (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_reaches_mon_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hrun cpu inputs s0 hcpu hpre hauxv hs0)
    hstop_part

theorem elfPartialRunsTo_of_loadState_execAt_mon_at_cpu_sig (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {onStop : ProcessInputs → Bool → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (oom inputs)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv cpu
  exact ⟨s0, hs0, elf_loadState_partial_adequacy_mon_at_cpu_sig g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec cpu inputs s0 hcpu hpre hauxv hs0)
    (fun u mu mon his hsig => hstop_part inputs u mu mon hpre his hsig)⟩

/-- Monitor-aware `ElfPartialRunsTo` adequacy at VA slot granularity `g` from `ExecAt` with
    `stopAllowedMon (partialStopMon _)`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`,
    and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_partialStopMon_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowedMon (partialStopMon (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_mon_at_cpu_sig g cpuPre hparse hbrk hvalid hexec
    (fun _ _ _ _ _ his hsig _ h => partialStopMon_to_mt_processPartialRunsTo his h hsig)

/-- Monitor-aware `ElfPartialRunsTo` adequacy at `.gib64` granularity from `ExecAt` with
    `stopAllowedMon (partialStopMon _)`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`,
    and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_partialStopMon_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowedMon (partialStopMon (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_partialStopMon_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hexec cpu inputs s0 hcpu hpre hauxv hs0)

/-- Monitor-aware `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... ⌜False⌝` with `stopAllowedMon (partialStopMon _)`, exposing `cpu`,
    `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_partialStopMon_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗
          stopAllowedMon (partialStopMon (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_partialStopMon_at_cpu g cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 =>
      (hrun cpu inputs s0 hcpu hpre hauxv hs0).to_execAt fun _ => false_elim _)

/-- Monitor-aware `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... ⌜False⌝` with `stopAllowedMon (partialStopMon _)`, exposing `cpu`,
    `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_partialStopMon_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗
          stopAllowedMon (partialStopMon (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post oom Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_reaches_partialStopMon_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hrun cpu inputs s0 hcpu hpre hauxv hs0)

/-- Unconditional OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g`
    from `ExecAt`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv cpu
  exact ⟨s0, hs0, elf_loadState_partial_adequacy_oom_at_cpu g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec cpu inputs s0 hcpu hpre hauxv hs0)
    (fun u mu mon his => hstop_part inputs u mu mon hpre his)⟩

/-- Unconditional OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `ExecAt`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hexec cpu inputs s0 hcpu hpre hauxv hs0)
    hstop_part

/-- Unconditional OOM-mode whole-binary `ElfPartialRunsTo` adequacy at VA slot granularity `g`
    from `Reaches ... ⌜False⌝`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and
    `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowed (onStop inputs))
        (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_at_cpu g cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 =>
      (hrun cpu inputs s0 hcpu hpre hauxv hs0).to_execAt fun _ => false_elim _)
    hstop_part

/-- Unconditional OOM-mode whole-binary `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... ⌜False⌝`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and
    `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowed (onStop inputs))
        (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_reaches_oom_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hrun cpu inputs s0 hcpu hpre hauxv hs0)
    hstop_part

theorem elfPartialRunsTo_of_loadState_execAt_oom_at_cpu_sig (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗ stopAllowed (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop inputs u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv cpu
  exact ⟨s0, hs0, elf_loadState_partial_adequacy_oom_at_cpu_sig g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec cpu inputs s0 hcpu hpre hauxv hs0)
    (fun u mu mon his hsig => hstop_part inputs u mu mon hpre his hsig)⟩

/-- Unconditional OOM-mode `ElfPartialRunsTo` adequacy at VA slot granularity `g` from `ExecAt`
    with `stopAllowed (partialStop _)`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and
    `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_partialStop_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowed (partialStop (post inputs))) ⊢
        ExecAt (post inputs) img.entry)
    (hmon : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running →
      partialStop (post inputs) u →
      ∀ s ms, Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_at_cpu_sig g cpuPre hparse hbrk hvalid hexec
    (fun inputs u mu mon hpre his hsig hrun hpart =>
      partialStop_to_mt_processPartialRunsTo his hsig hpart (hmon inputs u mu mon hpre his hrun hpart))

/-- Unconditional OOM-mode `ElfPartialRunsTo` adequacy at `.gib64` granularity from `ExecAt` with
    `stopAllowed (partialStop _)`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and
    `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_partialStop_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowed (partialStop (post inputs))) ⊢
        ExecAt (post inputs) img.entry)
    (hmon : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running →
      partialStop (post inputs) u →
      ∀ s ms, Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_partialStop_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hexec cpu inputs s0 hcpu hpre hauxv hs0)
    hmon

/-- Unconditional OOM-mode `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... ⌜False⌝` with `stopAllowed (partialStop _)`, exposing `cpu`, `cpuPre cpu`,
    `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_partialStop_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗
          stopAllowed (partialStop (post inputs)))
        (fun _ => ⌜False⌝))
    (hmon : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running →
      partialStop (post inputs) u →
      ∀ s ms, Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_partialStop_at_cpu g cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 =>
      (hrun cpu inputs s0 hcpu hpre hauxv hs0).to_execAt fun _ => false_elim _)
    hmon

/-- Unconditional OOM-mode `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... ⌜False⌝` with `stopAllowed (partialStop _)`, exposing `cpu`, `cpuPre cpu`,
    `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_partialStop_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗
          stopAllowed (partialStop (post inputs)))
        (fun _ => ⌜False⌝))
    (hmon : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running →
      partialStop (post inputs) u →
      ∀ s ms, Steps Program.pureMem u s → IsSingleThreadOf ms s → ExclMonReady ms s) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_reaches_oom_partialStop_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hrun cpu inputs s0 hcpu hpre hauxv hs0)
    hmon

/-- Unconditional OOM-mode monitor-aware whole-binary `ElfPartialRunsTo` adequacy at VA slot
    granularity `g` from `ExecAt`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and
    `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_mon_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv cpu
  exact ⟨s0, hs0, elf_loadState_partial_adequacy_oom_mon_at_cpu g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec cpu inputs s0 hcpu hpre hauxv hs0)
    (fun u mu mon his => hstop_part inputs u mu mon hpre his)⟩

/-- Unconditional OOM-mode monitor-aware whole-binary `ElfPartialRunsTo` adequacy at `.gib64`
    granularity from `ExecAt`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and
    `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_mon_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_mon_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hexec cpu inputs s0 hcpu hpre hauxv hs0)
    hstop_part

/-- Unconditional OOM-mode monitor-aware whole-binary `ElfPartialRunsTo` adequacy at VA slot
    granularity `g` from `Reaches ... ⌜False⌝`, exposing `cpu`, `cpuPre cpu`,
    `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_mon_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗
          stopAllowedMon (onStop inputs))
        (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_mon_at_cpu g cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 =>
      (hrun cpu inputs s0 hcpu hpre hauxv hs0).to_execAt fun _ => false_elim _)
    hstop_part

/-- Unconditional OOM-mode monitor-aware whole-binary `ElfPartialRunsTo` adequacy at `.gib64`
    granularity from `Reaches ... ⌜False⌝`, exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`,
    and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_mon_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗
          stopAllowedMon (onStop inputs))
        (fun _ => ⌜False⌝))
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_reaches_oom_mon_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hrun cpu inputs s0 hcpu hpre hauxv hs0)
    hstop_part

theorem elfPartialRunsTo_of_loadState_execAt_oom_mon_at_cpu_sig (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {onStop : ProcessInputs → Bool → State → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowedMon (onStop inputs)) ⊢
        ExecAt (post inputs) img.entry)
    (hstop_part : ∀ inputs (u : State) (mu : MtState) (mon : Bool),
      pre inputs → IsSingleThreadMonOf mu u mon → SingleSigInv u → u.status = .Running → onStop inputs mon u →
      ProcessPartialRunsTo Program.pureMem mu (post inputs) (fun _ => True)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (elfImage_parse_props hparse).1 hbrk hv cpu
  exact ⟨s0, hs0, elf_loadState_partial_adequacy_oom_mon_at_cpu_sig g hv.2.1.2.1.top_aligned.2
    (rlimits_eq_default_of_valid hv) hs0 (hexec cpu inputs s0 hcpu hpre hauxv hs0)
    (fun u mu mon his hsig => hstop_part inputs u mu mon hpre his hsig)⟩

/-- Unconditional OOM-mode `ElfPartialRunsTo` adequacy at VA slot granularity `g` from `ExecAt`
    under simultaneous `oomAllowed` and `stopAllowedMon (partialStopMon _)`, exposing `cpu`,
    `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_partialStopMon_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (oomAllowed ∗ fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowedMon (partialStopMon (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_mon_at_cpu_sig g cpuPre hparse hbrk hvalid hexec
    (fun _ _ _ _ _ his hsig _ h => partialStopMon_to_mt_processPartialRunsTo his h hsig)

/-- Unconditional OOM-mode `ElfPartialRunsTo` adequacy at `.gib64` granularity from `ExecAt`
    under simultaneous `oomAllowed` and `stopAllowedMon (partialStopMon _)`, exposing `cpu`,
    `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_execAt_oom_partialStopMon_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      (oomAllowed ∗ fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗
        stopAllowedMon (partialStopMon (post inputs))) ⊢
        ExecAt (post inputs) img.entry) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_partialStopMon_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hexec cpu inputs s0 hcpu hpre hauxv hs0)

/-- Unconditional OOM-mode `ElfPartialRunsTo` adequacy at VA slot granularity `g` from
    `Reaches ... ⌜False⌝` under simultaneous `oomAllowed` and `stopAllowedMon (partialStopMon _)`,
    exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon_at_cpu (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorldAt g s0 ∗ cpuProfileOwn s0.cpu ∗
          stopAllowedMon (partialStopMon (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_execAt_oom_partialStopMon_at_cpu g cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 =>
      (hrun cpu inputs s0 hcpu hpre hauxv hs0).to_execAt fun _ => false_elim _)

/-- Unconditional OOM-mode `ElfPartialRunsTo` adequacy at `.gib64` granularity from
    `Reaches ... ⌜False⌝` under simultaneous `oomAllowed` and `stopAllowedMon (partialStopMon _)`,
    exposing `cpu`, `cpuPre cpu`, `cpu.AuxvConsistent`, and `cpuProfileOwn s0.cpu`. -/
theorem elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon_cpu
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      Reaches (post inputs) img.entry
        (oomAllowed ∗ fullStateWorld s0 ∗ cpuProfileOwn s0.cpu ∗
          stopAllowedMon (partialStopMon (post inputs)))
        (fun _ => ⌜False⌝)) :
    ElfPartialRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfPartialRunsTo_of_loadState_reaches_oom_partialStopMon_at_cpu .gib64 cpuPre hparse hbrk hvalid
    (fun cpu inputs s0 hcpu hpre hauxv hs0 => by
      rw [fullStateWorldAt_gib64]; exact hrun cpu inputs s0 hcpu hpre hauxv hs0)

private theorem inv_of_mtStepsTrace {prog : Program} {Inv : MtState → Prop}
    (hstep : ∀ ms ms', Inv ms → MtStepU prog ms ms' → Inv ms')
    {ms0 ms : MtState} {tr : List Effect} (hs : MtStepsTrace prog ms0 ms tr) (h0 : Inv ms0) :
    Inv ms := by
  induction hs with
  | refl _ => exact h0
  | step h1 _ ih => exact ih (hstep _ _ h0 ⟨_, h1⟩)

private theorem mtStepReachesTrace_untraced {prog : Program}
    {done : MtState → Prop} {ms : MtState} {tr : List Effect}
    (h : MtStepReachesTrace prog (fun ms' _ => done ms') ms tr) (tr' : List Effect) :
    MtStepReachesTrace prog (fun ms' _ => done ms') ms tr' := by
  induction h generalizing tr' with
  | here hd => exact MtStepReachesTrace.here hd
  | step hrun hprog _ ih =>
    exact MtStepReachesTrace.step hrun hprog fun tid ms' hs' => ih tid ms' hs' _

/-- Add a state-only `always` to a whole-binary unified `ElfPartialRunsTo` proof from an inductive
    invariant `Inv inputs` holding at every loaded initial state and preserved by `MtStepU prog`. -/
theorem elfPartialRunsTo_always_of_inv {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {always₀ : ProcessInputs → MtState → List Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {Inv always : ProcessInputs → MtState → Prop}
    (h : ElfPartialRunsTo elfBytes pre post oom prog tracePost always₀ cpuPre)
    (h0 : ∀ {cpu : CpuProfile} img inputs s0, ElfImage.parse elfBytes = .ok img → pre inputs →
      img.loadState inputs cpu = .ok s0 → Inv inputs (MtState.ofSingle s0))
    (hstep : ∀ inputs ms ms', Inv inputs ms → MtStepU prog ms ms' → Inv inputs ms')
    (himp : ∀ inputs ms, Inv inputs ms → always inputs ms) :
    ElfPartialRunsTo elfBytes pre post oom prog tracePost
      (fun inputs ms _ => always inputs ms) cpuPre := by
  obtain ⟨img, hparse, hrun⟩ := h
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨s0, hload, hpart⟩ := hrun cpu hcpu inputs hpre hauxv
  have hinv0 : Inv inputs (MtState.ofSingle s0) := h0 img inputs s0 hparse hpre hload
  refine ⟨s0, hload, fun ms tr hsteps =>
    ⟨himp inputs ms (inv_of_mtStepsTrace (hstep inputs) hsteps hinv0), (hpart ms tr hsteps).2⟩⟩

/-- Add state-only `Responsive` at every reachable point to a whole-binary unified
    `ElfPartialRunsTo` proof, from an inductive invariant and per-request demonic reachability
    (`MtStepReachesTrace` from the empty trace). -/
theorem elfPartialRunsTo_responsive_of_reaches {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Effect → Prop}
    {always₀ : ProcessInputs → MtState → List Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    {Inv : ProcessInputs → MtState → Prop} {Request : Type}
    {requestReady : MtState → Request → Prop} {requestHandled : MtState → Request → MtState → Prop}
    (h : ElfPartialRunsTo elfBytes pre post oom prog tracePost always₀ cpuPre)
    (h0 : ∀ {cpu : CpuProfile} img inputs s0, ElfImage.parse elfBytes = .ok img → pre inputs →
      img.loadState inputs cpu = .ok s0 → Inv inputs (MtState.ofSingle s0))
    (hstep : ∀ inputs ms ms', Inv inputs ms → MtStepU prog ms ms' → Inv inputs ms')
    (hresp : ∀ inputs ms, Inv inputs ms → ∀ req, requestReady ms req →
      MtStepReachesTrace prog (fun ms' _ => requestHandled ms req ms') ms []) :
    ElfPartialRunsTo elfBytes pre post oom prog tracePost
      (fun _ => Responsive prog (fun ms _ req => requestReady ms req)
        (fun ms _ req ms' _ => requestHandled ms req ms')) cpuPre := by
  obtain ⟨img, hparse, hrun⟩ := h
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨s0, hload, hpart⟩ := hrun cpu hcpu inputs hpre hauxv
  have hinv0 : Inv inputs (MtState.ofSingle s0) := h0 img inputs s0 hparse hpre hload
  refine ⟨s0, hload, fun ms tr hsteps => ⟨fun req hr =>
    mtStepReachesTrace_untraced
      (hresp inputs ms (inv_of_mtStepsTrace (hstep inputs) hsteps hinv0) req hr) tr,
    (hpart ms tr hsteps).2⟩⟩

/-! ### Physical-Memory Shift Simulation (`processRunsTo_of_physMem_shift`, `elfRunsTo_universal_of_budgeted`) -/

/-- Re-export of single-threaded physical-memory step simulation from `ProofLib.Process.MtPhysMem`. -/
abbrev step_pureMem_physMem_sim := @Arm64.Process.step_pureMem_physMem_sim

/-- Upward physical-memory monotonicity (`+ delta`) on unified `arm64Machine` for `Program.pureMem`:
    adding `delta` bytes of initial `physMemAvail` to an OOM-free (`oom := fun _ => False`) run
    preserves termination, step safety, and zero-OOM freedom with the exact same `post`. -/
theorem processRunsTo_of_physMem_add {ms : MtState} {post : ProcessOutcome → Prop} (delta : Nat)
    (h : ProcessRunsTo Program.pureMem ms post (fun _ => False)) :
    ProcessRunsTo Program.pureMem (ms.setPhysMemAvail (ms.shared.physMemAvail + delta)) post
      (fun _ => False) :=
  mtProcessRunsTo_of_physMem_add delta h

/-- Upward physical-memory monotonicity (`ms.shared.physMemAvail ≤ m`) on unified `arm64Machine`
    for `Program.pureMem`: raising `physMemAvail` to any `m ≥ ms.shared.physMemAvail` preserves
    `ProcessRunsTo ... (fun _ => False)`. -/
theorem processRunsTo_of_physMem_ge {ms : MtState} {post : ProcessOutcome → Prop} {m : Nat}
    (hle : ms.shared.physMemAvail ≤ m)
    (h : ProcessRunsTo Program.pureMem ms post (fun _ => False)) :
    ProcessRunsTo Program.pureMem (ms.setPhysMemAvail m) post (fun _ => False) :=
  mtProcessRunsTo_of_physMem_ge hle h

/-- Bidirectional physical-memory shift simulation on unified `arm64Machine` for `Program.pureMem`:
    if `ms.setPhysMemAvail B` runs to completion without OOM (`oom := fun _ => False`) for some
    budget `B : Nat`, then for **any** initial physical-memory budget, `ms` either terminates with
    the same `post` or stops cleanly with `.OutOfMemory` (`oom := fun _ => True`). -/
theorem processRunsTo_of_physMem_shift {ms : MtState} {post : ProcessOutcome → Prop} (B : Nat)
    (h : ProcessRunsTo Program.pureMem (ms.setPhysMemAvail B) post (fun _ => False)) :
    ProcessRunsTo Program.pureMem ms post (fun _ => True) :=
  mtProcessRunsTo_of_physMem_shift B h

/-- `ElfImage.loadState` depends on `inputs.init.physMemAvail` solely by setting
    `s0.physMemAvail := inputs.init.physMemAvail`. -/
theorem loadState_with_physMemAvail (img : ElfImage) (inputs : ProcessInputs) (m : Nat)
    (cpu : CpuProfile := .baseline) :
    img.loadState { inputs with init := { inputs.init with physMemAvail := m } } cpu =
      (img.loadState inputs cpu).map (fun s0 => s0.setPhysMemAvail m) :=
  Arm64.Process.loadState_with_physMemAvail img inputs m cpu

/-- `ProcessInputs.Valid` is independent of `inputs.init.physMemAvail`. -/
@[simp] theorem valid_with_physMemAvail (inputs : ProcessInputs) (m : Nat) :
    ({ inputs with init := { inputs.init with physMemAvail := m } } : ProcessInputs).Valid ↔
      inputs.Valid :=
  ElfInitWorldCore.validFor_with_physMemAvail arm64Assumptions inputs m

/-- Lift a budgeted OOM-free whole-binary theorem (`ElfRunsTo` under
    `pre inputs ∧ minPhysMem inputs ≤ inputs.init.physMemAvail` with `oom := fun _ _ => False`) to
    an unconditional-memory whole-binary theorem (`ElfRunsTo elfBytes pre post (fun _ _ => True)`)
    requiring neither `img.brkStart` nor `inputs.Valid` side-conditions. -/
theorem elfRunsTo_oomTrue_of_budgeted {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hbud : ElfRunsTo elfBytes
      (fun inputs => pre inputs ∧ minPhysMem inputs ≤ inputs.init.physMemAvail)
      post (fun _ _ => False) Program.pureMem (cpuPre := cpuPre))
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  mtElfRunsTo_oomTrue_of_budgeted minPhysMem hbud hpre_shift hpost_eq hmin_eq

/-- Whole-binary `ElfRunsTo ... (fun _ _ => True)` adequacy at VA slot granularity `g` from
    budgeted `ExecAt`: if `ExecAt` holds whenever `minPhysMem inputs ≤ inputs.init.physMemAvail`,
    then `ElfRunsTo` holds with `oom := fun _ _ => True` for **all** `inputs` satisfying `pre`
    regardless of initial `physMemAvail`. -/
theorem elfRunsTo_universal_of_execAt_budgeted_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      img.loadState inputs = .ok s0 →
      fullStateWorldAt g s0 ⊢ ExecAt (post inputs) img.entry)
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_oomTrue_of_budgeted minPhysMem
    (elfRunsTo_of_loadState_execAt_at g hparse hbrk
      (fun inputs h => hvalid inputs h.1)
      (fun inputs s0 h hs0 => hexec inputs s0 h.1 h.2 hs0))
    hpre_shift hpost_eq hmin_eq

theorem elfRunsTo_universal_of_execAt_budgeted {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hexec : ∀ inputs s0, pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      img.loadState inputs = .ok s0 →
      fullStateWorld s0 ⊢ ExecAt (post inputs) img.entry)
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_oomTrue_of_budgeted minPhysMem
    (elfRunsTo_of_loadState_execAt hparse hbrk
      (fun inputs h => hvalid inputs h.1)
      (fun inputs s0 h hs0 => hexec inputs s0 h.1 h.2 hs0))
    hpre_shift hpost_eq hmin_eq

/-- Whole-binary `ElfRunsTo ... (fun _ _ => True)` adequacy at VA slot granularity `g` from
    budgeted `Reaches ... ⌜False⌝`. -/
theorem elfRunsTo_universal_of_budgeted_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝))
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_oomTrue_of_budgeted minPhysMem
    (elfRunsTo_of_loadState_reaches_at g hparse hbrk
      (fun inputs h => hvalid inputs h.1)
      (fun inputs s0 h hs0 => hrun inputs s0 h.1 h.2 hs0))
    hpre_shift hpost_eq hmin_eq

/-- Whole-binary `ElfRunsTo ... (fun _ _ => True)` adequacy from budgeted `Reaches ... ⌜False⌝`:
    prove `Reaches (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)` under a dynamic
    memory floor `minPhysMem inputs ≤ inputs.init.physMemAvail`, and conclude unconditional-memory
    `ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem` for **every** `inputs`
    satisfying `pre`. -/
theorem elfRunsTo_universal_of_budgeted {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (minPhysMem : ProcessInputs → Nat)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hrun : ∀ inputs s0, pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      img.loadState inputs = .ok s0 →
      Reaches (post inputs) img.entry (fullStateWorld s0) (fun _ => ⌜False⌝))
    (hpre_shift : ∀ inputs m, pre inputs →
      pre { inputs with init := { inputs.init with physMemAvail := m } } := by
        intro inputs m h; simpa using h)
    (hpost_eq : ∀ inputs m,
      post { inputs with init := { inputs.init with physMemAvail := m } } = post inputs := by
        intros; rfl)
    (hmin_eq : ∀ inputs m,
      minPhysMem { inputs with init := { inputs.init with physMemAvail := m } } =
        minPhysMem inputs := by intros; rfl) :
    ElfRunsTo elfBytes pre post (fun _ _ => True) Program.pureMem (cpuPre := cpuPre) :=
  elfRunsTo_oomTrue_of_budgeted minPhysMem
    (elfRunsTo_of_loadState_reaches hparse hbrk
      (fun inputs h => hvalid inputs h.1)
      (fun inputs s0 h hs0 => hrun inputs s0 h.1 h.2 hs0))
    hpre_shift hpost_eq hmin_eq

/-! ## 4. Batch Disjoint `memPool` Carving & `ObjLink` Slice Bridges -/

private abbrev arm64WorldOps : ElfInitWorldCore.ElfInitWorldOps SepProp where
  memPool := memPool
  codeAt := codeAt
  memPool_false := memPool_false
  memPool_disjoint := fun m {_ _} h => memPool_disjoint m h
  memPool_carve := fun m {_ _} h => memPool_carve m h
  memPool_range_rx := memPool_range_rx
  memPool_range_ro := memPool_range_ro
  memPool_range_rw := memPool_range_rw

private theorem sepBigCore_eq_sepBig (ps : List SepProp) :
    ElfInitWorldCore.sepBigCore ps = sepBig ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih => exact congrArg (sepConj p) ih

/-- Split the full 64-bit `memPool` into addresses `< bound` (static ELF segments) and addresses
    `≥ bound` (e.g. `STACK_BASE_MIN` for the dynamic user stack). -/
theorem memPool_split_at_bound (m : Memory) (bound : Nat) :
    memPool m (fun _ => true) =
      (memPool m (fun a => decide (a.toNat < bound)) ∗
       memPool m (fun a => decide (bound ≤ a.toNat))) :=
  ElfInitWorldCore.memPool_split_at_bound_core arm64WorldOps m bound

/-- Batch-carve pairwise-disjoint intervals checked by `ObjLink.rangesDisjointIn ivs bound = true`
    out of `memPool m (fun a => decide (a.toNat < bound))`. -/
theorem memPool_carve_below {m : Memory} {ivs : List (BitVec 64 × Nat)} {bound : Nat}
    (hbound : bound ≤ 2 ^ 64)
    (hdisj : ObjLink.rangesDisjointIn ivs bound = true) :
    memPool m (fun a => decide (a.toNat < bound)) ⊢
      sepBig (ivs.map fun iv => memPool m (addrRangeDom iv.1 iv.2)) := by
  have h := ElfInitWorldCore.memPool_carve_below_core arm64WorldOps (m := m) hbound hdisj
  rw [sepBigCore_eq_sepBig] at h
  exact h

/-- Batch-carve pairwise-disjoint intervals across the full 64-bit address space
    (`ObjLink.rangesDisjointIn ivs (2 ^ 64) = true`) from `memPool m (fun _ => true)`. -/
theorem memPool_carve_ranges {m : Memory} {ivs : List (BitVec 64 × Nat)}
    (hdisj : ObjLink.rangesDisjointIn ivs (2 ^ 64) = true) :
    memPool m (fun _ => true) ⊢
      sepBig (ivs.map fun (base, len) => memPool m (addrRangeDom base len)) := by
  have h := ElfInitWorldCore.memPool_carve_ranges_core arm64WorldOps (m := m) hdisj
  rw [sepBigCore_eq_sepBig] at h
  exact h

/-- Carve a single interval `[base, base + len)` at or above `lo` from the upper `memPool`. -/
theorem memPool_carve_above {m : Memory} {lo : Nat} {base : BitVec 64} {len : Nat}
    (hlo : lo ≤ base.toNat)
    (hhi : base.toNat + len ≤ 2 ^ 64) :
    memPool m (fun a => decide (lo ≤ a.toNat)) ⊢
      memPool m (addrRangeDom base len) :=
  ElfInitWorldCore.memPool_carve_above_core arm64WorldOps (m := m) hlo hhi

/-- Split a contiguous `addrRangeDom addr (n1 + n2)` `memPool` into two adjacent slices. -/
theorem memPool_range_split (m : Memory) (addr : BitVec 64) {n1 n2 : Nat}
    (h : n1 + n2 ≤ 2 ^ 64) :
    memPool m (addrRangeDom addr (n1 + n2)) =
      (memPool m (addrRangeDom addr n1) ∗
       memPool m (addrRangeDom (addr + BitVec.ofNat 64 n1) n2)) :=
  ElfInitWorldCore.memPool_range_split_core arm64WorldOps m addr h

/-- Convert a carved `memPool` slice verified by `phdrMapsFileSlice ... 5 2 = true` (`PF_R | PF_X`,
    not `PF_W`) into `(codeAt vaddr slice ∗ ptsTo vaddr .discarded slice)`. -/
theorem memPool_of_phdrMapsFileSlice_rx {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 5 2 = true) :
    memPool s0.mem (addrRangeDom vaddr len) =
      (codeAt vaddr slice ∗ ptsTo vaddr .discarded slice) := by
  obtain ⟨s0', hload', hmem⟩ := loadState_mem_eq_baseline hload
  rw [← hmem]
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_rx_sound hparse hload' hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact memPool_range_rx s0'.mem vaddr slice (by omega) fun i hi => hcells i (hlen_eq ▸ hi)

/-- Convert a carved `memPool` slice verified by `phdrMapsFileSlice ... 6 1 = true` (`PF_R | PF_W`,
    not `PF_X`) into exclusive `ptsTo vaddr .full slice`. -/
theorem memPool_of_phdrMapsFileSlice_rw {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 6 1 = true) :
    memPool s0.mem (addrRangeDom vaddr len) = ptsTo vaddr .full slice := by
  obtain ⟨s0', hload', hmem⟩ := loadState_mem_eq_baseline hload
  rw [← hmem]
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_rw_sound hparse hload' hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact memPool_range_rw s0'.mem vaddr slice (by omega) fun i hi => hcells i (hlen_eq ▸ hi)

/-- Convert a carved `memPool` slice verified by `checkPhdrSliceCodeAtom` into persistent
    `(codeAt base slice ∗ ptsTo base .discarded slice)`. -/
theorem memPool_of_checkPhdrSliceCodeAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.bytes.length)
    (hcheck : ObjLink.checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.bytes.length) =
      (codeAt (pl.atomAddr atom.id) slice ∗ ptsTo (pl.atomAddr atom.id) .discarded slice) := by
  obtain ⟨s0', hload', hmem⟩ := loadState_mem_eq_baseline hload
  rw [← hmem]
  have hsnd := ObjLink.checkPhdrSliceCodeAtom_sound hparse hload' hhdr hslice hcheck
  rcases hsnd with ⟨_, _, _, hlen_eq, hreal, _, _, hcells⟩
  have hb := ObjLink.codeAtomRealizesSlice_bounds hreal
  have hlen_le : slice.length ≤ 2 ^ 64 := by omega
  rw [← hlen_eq]
  exact memPool_range_rx s0'.mem (pl.atomAddr atom.id) slice hlen_le fun i hi =>
    hcells i (hlen_eq ▸ hi)

/-- Convert a carved `memPool` slice verified by `phdrMapsFileSlice ... 4 2 = true` (`PF_R`, not
    `PF_W`, covering both `R--` and `R-X` `PT_LOAD` segments such as mapped ELF `AT_PHDR` tables
    and `.rodata`/`.data.rel.ro` slices) into persistent `ptsTo vaddr .discarded slice`. -/
theorem memPool_of_phdrMapsFileSlice_ro {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 4 2 = true) :
    memPool s0.mem (addrRangeDom vaddr len) ⊢ ptsTo vaddr .discarded slice := by
  obtain ⟨s0', hload', hmem⟩ := loadState_mem_eq_baseline hload
  rw [← hmem]
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_ro_sound hparse hload' hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact ElfInitWorldCore.memPool_range_ro_or_rx_core arm64WorldOps s0'.mem slice vaddr (by omega)
    fun i hi => by
      have hc := hcells i (hlen_eq ▸ hi)
      exact ⟨hc.1, hc.2.2⟩

/-- Convert a carved `memPool` slice verified by `checkPhdrSliceRODataAtom` into persistent
    `ptsTo base .discarded slice`. -/
theorem memPool_of_checkPhdrSliceRODataAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : ObjLink.ObjDataAtom} {pl : ObjLink.LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.size)
    (hcheck : ObjLink.checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true) :
    memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.size) ⊢
      ptsTo (pl.atomAddr atom.id) .discarded slice := by
  obtain ⟨s0', hload', hmem⟩ := loadState_mem_eq_baseline hload
  rw [← hmem]
  obtain ⟨_, hbrk_le, _, hlen_eq, _, _, hcells⟩ :=
    ObjLink.checkPhdrSliceRODataAtom_sound hparse hload' hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq]
  exact ElfInitWorldCore.memPool_range_ro_or_rx_core arm64WorldOps s0'.mem slice (pl.atomAddr atom.id)
    (by omega) fun i hi => by
      have hc := hcells i (hlen_eq ▸ hi)
      exact ⟨hc.1, hc.2.2⟩

/-- Convert a carved `memPool` `.bss` atom verified by `checkPhdrBssDataAtom` into zero-initialized
    writable `ptsTo base .full (List.replicate atom.size 0#8)`. -/
theorem memPool_of_checkPhdrBssDataAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {atom : ObjLink.ObjDataAtom} {pl : ObjLink.LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hcheck : ObjLink.checkPhdrBssDataAtom hdrBytes atom pl = true) :
    memPool s0.mem (addrRangeDom (pl.atomAddr atom.id) atom.size) =
      ptsTo (pl.atomAddr atom.id) .full (List.replicate atom.size 0#8) := by
  obtain ⟨s0', hload', hmem⟩ := loadState_mem_eq_baseline hload
  rw [← hmem]
  obtain ⟨hbrk_le, _, _, hcells⟩ :=
    ObjLink.checkPhdrBssDataAtom_sound hparse hload' hhdr hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  have hrep_len : (List.replicate atom.size (0#8)).length = atom.size := List.length_replicate
  conv => lhs; rw [← hrep_len]
  apply memPool_range_rw s0'.mem (pl.atomAddr atom.id) (List.replicate atom.size 0#8) (by omega)
  intro i hi
  have hc := hcells i (hrep_len ▸ hi)
  simpa [List.getElem_replicate] using hc

/-! ## 5. `execve(2)` Stack Bounds, `scanAuxvPairs`, & Persistent `ExecveStackLayout` -/

private theorem arm64_taskSize_lt : arm64Assumptions.taskSize < 2 ^ 64 := by decide
private theorem arm64_taskSize_le : arm64Assumptions.taskSize ≤ 2 ^ 64 := by decide
private theorem arm64_two_taskSize_le : 2 * arm64Assumptions.taskSize ≤ 2 ^ 64 := by decide

/-- Exact natural-number address ordering and `BitVec.toNat` identities across the initial stack
    mapping `[stackBase, sp, infoBase, stackTop)` under `inputs.Valid`. -/
theorem execve_nat_bounds {inputs : ProcessInputs} (hv : inputs.Valid) :
    STACK_BASE_MIN ≤ execveStackBaseNat inputs ∧
    execveStackBaseNat inputs + inputs.init.stackSize = inputs.init.stackTop.toNat ∧
    inputs.init.stackTop.toNat ≤ TASK_SIZE ∧
    execveStackBaseNat inputs + 0x5fe000 ≤ execveInitialSpNat inputs ∧
    execveInitialSpNat inputs + execveTableBytesLen inputs = execveInfoBaseNat inputs ∧
    execveInfoBaseNat inputs + execveInfoLen inputs = inputs.init.stackTop.toNat ∧
    (execveInitialSp inputs).toNat = execveInitialSpNat inputs ∧
    (execveStackBase inputs).toNat = execveStackBaseNat inputs ∧
    (execveRandomAddr inputs).toNat = execveInfoBaseNat inputs :=
  execve_nat_bounds_for arm64_platformBytes_le hv

/-- The initial user stack pointer `execveInitialSp inputs` is 16-byte aligned under `inputs.Valid`. -/
theorem execveInitialSp_aligned16 {inputs : ProcessInputs} (hv : inputs.Valid) :
    (execveInitialSp inputs).toNat % 16 = 0 :=
  execveInitialSp_aligned16_for arm64_platformBytes_le hv

/-- Under `.qemu` stack layout, `execveRandomAddr inputs` is 16-byte aligned. -/
theorem execveRandomAddr_aligned16_of_qemu {inputs : ProcessInputs} (hv : inputs.Valid)
    (hqemu : inputs.init.stackLayout = .qemu) :
    (execveRandomAddr inputs).toNat % 16 = 0 :=
  ElfInitCore.execveRandomAddr_aligned16_of_qemu arm64_platformBytes_le hv hqemu

/-- Under `inputs.Valid`, at least `0x5fe000` bytes (`6 MiB - 8 KiB`) of uninitialized RW stack
    headroom lie below `execveInitialSp inputs` (uniform across Linux ASLR and QEMU layouts). -/
theorem execveStackCap_ge_0x5fe000 {inputs : ProcessInputs} (hv : inputs.Valid) :
    0x5fe000 ≤ execveStackCap inputs :=
  execveStackCap_ge_0x5fe000_for arm64_platformBytes_le hv

/-- Generous `64 KiB` stack-headroom lower bound under `inputs.Valid`. -/
theorem execveStackCap_ge_0x10000 {inputs : ProcessInputs} (hv : inputs.Valid) :
    0x10000 ≤ execveStackCap inputs :=
  execveStackCap_ge_0x10000_for arm64_platformBytes_le hv

/-- Under `inputs.Valid`, `argc ≥ 1` and `argc + envc ≤ 786432` (`< 2 ^ 20 < 2 ^ 31`). -/
theorem argv_envp_count_bounds {inputs : ProcessInputs} (hv : inputs.Valid) :
    1 ≤ inputs.argv.length ∧
    inputs.argv.length + inputs.envp.length ≤ 786432 ∧
    inputs.argv.length < 2 ^ 31 ∧
    inputs.argv.length + 1 < 2 ^ 31 ∧
    inputs.envp.length < 2 ^ 31 :=
  argv_envp_count_bounds_for hv

/-- Sign-extended 32-bit left-shift by 3 (`ADD Xd, Xn, Wm, SXTW #3` in `__libc_start_main`) equals
    `BitVec.ofNat 64 (8 * n)` whenever `n < 2 ^ 31`. -/
theorem sxtw_w_lsl3_eq {n : Nat} (hn : n < 2 ^ 31) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 <<< 3 = BitVec.ofNat 64 (8 * n) :=
  ElfInitWorldCore.sxtw_w_lsl3_eq hn

theorem execveRandomAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid) :
    execveRandomAddr inputs ≠ 0#64 :=
  ElfInitWorldCore.execveRandomAddr_ne_zero_for arm64_platformBytes_le hv

theorem execvePlatformAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid) :
    execvePlatformAddr inputs ≠ 0#64 :=
  ElfInitWorldCore.execvePlatformAddr_ne_zero_for arm64_platformBytes_le arm64_taskSize_lt hv

theorem execveExecfnAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid) :
    execveExecfnAddr inputs ≠ 0#64 :=
  ElfInitWorldCore.execveExecfnAddr_ne_zero_for arm64_platformBytes_le arm64_taskSize_lt hv

theorem execveArgvAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid)
    {i : Nat} (hi : i < inputs.argv.length) :
    (execveArgvAddrs inputs)[i]'(by simp [hi]) ≠ 0#64 :=
  ElfInitWorldCore.execveArgvAddr_ne_zero_for arm64_platformBytes_le arm64_taskSize_lt hv hi

theorem execveEnvpAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid)
    {j : Nat} (hj : j < inputs.envp.length) :
    (execveEnvpAddrs inputs)[j]'(by simp [hj]) ≠ 0#64 :=
  ElfInitWorldCore.execveEnvpAddr_ne_zero_for arm64_platformBytes_le arm64_taskSize_lt hv hj

theorem argv_no_nul {inputs : ProcessInputs} (hv : inputs.Valid)
    {i : Nat} (hi : i < inputs.argv.length) :
    0#8 ∉ inputs.argv[i] :=
  ElfInitWorldCore.argv_no_nul_for hv hi

theorem envp_no_nul {inputs : ProcessInputs} (hv : inputs.Valid)
    {j : Nat} (hj : j < inputs.envp.length) :
    0#8 ∉ inputs.envp[j] :=
  ElfInitWorldCore.envp_no_nul_for hv hj

theorem execfn_no_nul {inputs : ProcessInputs} (hv : inputs.Valid) :
    0#8 ∉ inputs.execfn :=
  ElfInitWorldCore.execfn_no_nul_for hv

theorem execveAuxvEntries_pairwise_tags {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    ((execveAuxvEntries inputs phdrAddr phent phnum entryAddr).map Prod.fst).Pairwise (· ≠ ·) :=
  execveAuxvEntries_pairwise_tags_for phdrAddr phent phnum entryAddr hauxv

theorem execveAuxvEntries_tag_ne_zero {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    ∀ p ∈ execveAuxvEntries inputs phdrAddr phent phnum entryAddr, p.1 ≠ 0#64 :=
  execveAuxvEntries_tag_ne_zero_for phdrAddr phent phnum entryAddr hauxv

theorem execveAuxvEntries_no_vdso {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    ∀ p ∈ execveAuxvEntries inputs phdrAddr phent phnum entryAddr, p.1 ≠ 33#64 :=
  execveAuxvEntries_no_vdso_for phdrAddr phent phnum entryAddr hauxv

/-- Exact auxiliary-vector tag lookups in `execveAuxvEntries` under `AuxvValid inputs.init.auxv`
    (covering musl's `__init_libc` and `static_init_tls` `aux[]` array slots). -/
theorem scanAuxvPairs_execveAuxvEntries {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    let pairs := execveAuxvEntries inputs phdrAddr phent phnum entryAddr
    scanAuxvPairs pairs AuxvTag.null     = 0#64 ∧
    scanAuxvPairs pairs AuxvTag.phdr     = phdrAddr ∧
    scanAuxvPairs pairs AuxvTag.phent    = BitVec.ofNat 64 phent ∧
    scanAuxvPairs pairs AuxvTag.phnum    = BitVec.ofNat 64 phnum ∧
    scanAuxvPairs pairs AuxvTag.pagesz   = 4096#64 ∧
    scanAuxvPairs pairs AuxvTag.base     = 0#64 ∧
    scanAuxvPairs pairs AuxvTag.flags    = 0#64 ∧
    scanAuxvPairs pairs AuxvTag.entry    = entryAddr ∧
    scanAuxvPairs pairs AuxvTag.uid      = inputs.init.auxv.uid ∧
    scanAuxvPairs pairs AuxvTag.euid     = inputs.init.auxv.euid ∧
    scanAuxvPairs pairs AuxvTag.gid      = inputs.init.auxv.gid ∧
    scanAuxvPairs pairs AuxvTag.egid     = inputs.init.auxv.egid ∧
    scanAuxvPairs pairs AuxvTag.platform = execvePlatformAddr inputs ∧
    scanAuxvPairs pairs AuxvTag.hwcap    = inputs.init.auxv.hwcap ∧
    scanAuxvPairs pairs AuxvTag.clktck   = 100#64 ∧
    scanAuxvPairs pairs AuxvTag.secure   = 0#64 ∧
    scanAuxvPairs pairs AuxvTag.random   = execveRandomAddr inputs ∧
    scanAuxvPairs pairs AuxvTag.hwcap2   = inputs.init.auxv.hwcap2 ∧
    scanAuxvPairs pairs AuxvTag.execfn   = execveExecfnAddr inputs ∧
    scanAuxvPairs pairs 33#64            = 0#64 ∧
    inputs.init.auxv.uid = inputs.init.auxv.euid ∧
    inputs.init.auxv.gid = inputs.init.auxv.egid ∧
    inputs.init.auxv.hwcap &&& 0x3#64 = 0x3#64 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22⟩ :=
    scanAuxvPairs_execveAuxvEntries_for (cfg := arm64ElfCfg) phdrAddr phent phnum entryAddr hauxv
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, hauxv.hwcap_fp_asimd⟩

/-- Binary-independent persistent separation-logic layout of the initial Linux AArch64 `execve(2)`
    user stack frame `[sp, stackTop)` populated by `ElfImage.loadState`. -/
def ExecveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : SepProp :=
  ⌜inputs.Valid ∧ sp = execveInitialSp inputs⌝ ∗
    ptsTo sp .discarded (execveFrameBytes inputs phdrAddr phent phnum entryAddr)

private theorem execveStackLayout_eq_core (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr =
      ElfInitWorldCore.ExecveStackLayoutCore arm64ElfCfg arm64Assumptions sp inputs
        phdrAddr phent phnum entryAddr := rfl

instance sepPersistent_execveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    SepPersistent (ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr) :=
  sepPersistent_sepConj _ _

/-- `SepNoStop` instance for `ExecveStackLayout`. -/
instance sepNoStop_execveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    SepNoStop (ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr) := by
  unfold ExecveStackLayout
  infer_instance

namespace ExecveStackLayout

/-- Extract `inputs.Valid`, `sp = execveInitialSp inputs`, and `sp.toNat % 16 = 0`. -/
theorem valid_and_sp {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ⌜inputs.Valid ∧ sp = execveInitialSp inputs ∧ sp.toNat % 16 = 0⌝ :=
  ElfInitWorldCore.ExecveStackLayoutCore.valid_and_sp arm64_platformBytes_le

/-- Extract the `[sp, infoBase)` descriptor-table `.discarded` byte slice. -/
theorem table_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo sp .discarded
        ((execveTableWords inputs phdrAddr phent phnum entryAddr).flatMap (Obj.bytesLE 8)) :=
  ElfInitWorldCore.ExecveStackLayoutCore.table_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- Extract the `[infoBase, stackTop)` upper info-block `.discarded` byte slice at `execveRandomAddr inputs`. -/
theorem info_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (execveRandomAddr inputs) .discarded (execveInfoBytes inputs) :=
  ElfInitWorldCore.ExecveStackLayoutCore.info_ptsTo arm64_platformBytes_le arm64_taskSize_lt

/-- `[sp]` holds the 64-bit `argc = BitVec.ofNat 64 inputs.argv.length` word. -/
theorem argc_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 sp .discarded (BitVec.ofNat 64 inputs.argv.length) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argc_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- `[sp]` holds the low 32-bit `argc = BitVec.ofNat 32 inputs.argv.length` word (for `LDR W0, [SP]`). -/
theorem argc_ptsToU32 {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU32 sp .discarded (BitVec.ofNat 32 inputs.argv.length) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argc_ptsToU32 arm64_platformBytes_le arm64_taskSize_le

/-- `argv[i]` pointer slot at `execveArgvPtr sp + 8 * i`. -/
theorem argv_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {i : Nat} (hi : i < inputs.argv.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveArgvPtr sp + BitVec.ofNat 64 (8 * i)) .discarded
        ((execveArgvAddrs inputs)[i]'(by simp [hi])) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argv_ptr_ptsTo arm64_platformBytes_le arm64_taskSize_le hi

/-- `argv[0]` pointer slot at `sp + 8` equals `execveArgvStrBase inputs`. -/
theorem argv0_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveArgvPtr sp) .discarded (execveArgvStrBase inputs) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argv0_ptr_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- `0#64` `NULL` terminator immediately following `argv[0..argc-1]`. -/
theorem argv_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveArgvPtr sp + BitVec.ofNat 64 (8 * inputs.argv.length)) .discarded 0#64 :=
  ElfInitWorldCore.ExecveStackLayoutCore.argv_null_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- `envp[j]` pointer slot at `execveEnvpPtr sp inputs + 8 * j`. -/
theorem envp_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {j : Nat} (hj : j < inputs.envp.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * j)) .discarded
        ((execveEnvpAddrs inputs)[j]'(by simp [hj])) :=
  ElfInitWorldCore.ExecveStackLayoutCore.envp_ptr_ptsTo arm64_platformBytes_le arm64_taskSize_le hj

/-- `0#64` `NULL` terminator immediately following `envp[0..envc-1]`. -/
theorem envp_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length))
        .discarded 0#64 :=
  ElfInitWorldCore.ExecveStackLayoutCore.envp_null_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- `k`-th non-null auxiliary-vector `(tag, val)` entry at `execveAuxvPtr sp inputs + 16 * k`. -/
theorem auxv_entry_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {k : Nat} (hk : k < (execveAuxvEntries inputs phdrAddr phent phnum entryAddr).length) :
    let e := (execveAuxvEntries inputs phdrAddr phent phnum entryAddr)[k]'hk
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded e.1 ∗
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k + 8)) .discarded e.2 :=
  ElfInitWorldCore.ExecveStackLayoutCore.auxv_entry_ptsTo arm64_platformBytes_le arm64_taskSize_le hk

/-- Terminal `(AT_NULL, 0) = (0#64, 0#64)` auxiliary-vector pair immediately following
    `execveAuxvEntries`. -/
theorem auxv_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    let n := (execveAuxvEntries inputs phdrAddr phent phnum entryAddr).length
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n)) .discarded 0#64 ∗
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n + 8)) .discarded 0#64 :=
  ElfInitWorldCore.ExecveStackLayoutCore.auxv_null_ptsTo arm64_platformBytes_le arm64_taskSize_le

/-- `AT_RANDOM` points to the 16 `.discarded` random seed bytes `inputs.init.auxv.randomBytes`. -/
theorem random_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (execveRandomAddr inputs) .discarded inputs.init.auxv.randomBytes :=
  ElfInitWorldCore.ExecveStackLayoutCore.random_ptsTo arm64_platformBytes_le arm64_taskSize_lt

/-- `AT_PLATFORM` points to the `.discarded` `"aarch64\0"` byte string `platformCStringBytes`. -/
theorem platform_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (execvePlatformAddr inputs) .discarded platformCStringBytes :=
  ElfInitWorldCore.ExecveStackLayoutCore.platform_ptsTo arm64_platformBytes_le arm64_taskSize_lt

/-- Each `argv[i]` pointer points to the NUL-terminated `.discarded` byte string `inputs.argv[i] ++ [0#8]`. -/
theorem argv_cstr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {i : Nat} (hi : i < inputs.argv.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo ((execveArgvAddrs inputs)[i]'(by simp [hi])) .discarded (inputs.argv[i] ++ [0#8]) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argv_cstr_ptsTo arm64_platformBytes_le arm64_taskSize_lt hi

/-- `argv[0]` points to a non-null NUL-terminated `.discarded` byte string `s0 ++ [0#8]` at
    `execveArgvStrBase inputs`. -/
theorem argv0_cstr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ∃ₛ s0, ⌜inputs.argv.head? = some s0 ∧ 0#8 ∉ s0 ∧ execveArgvStrBase inputs ≠ 0#64⌝ ∗
        ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) :=
  ElfInitWorldCore.ExecveStackLayoutCore.argv0_cstr_ptsTo arm64_platformBytes_le arm64_taskSize_lt

/-- Each `envp[j]` pointer points to the NUL-terminated `.discarded` byte string `inputs.envp[j] ++ [0#8]`. -/
theorem envp_cstr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {j : Nat} (hj : j < inputs.envp.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo ((execveEnvpAddrs inputs)[j]'(by simp [hj])) .discarded (inputs.envp[j] ++ [0#8]) :=
  ElfInitWorldCore.ExecveStackLayoutCore.envp_cstr_ptsTo arm64_platformBytes_le arm64_taskSize_lt hj

/-- `AT_EXECFN` points to the NUL-terminated `.discarded` byte string `inputs.execfn ++ [0#8]`. -/
theorem execfn_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (execveExecfnAddr inputs) .discarded (inputs.execfn ++ [0#8]) :=
  ElfInitWorldCore.ExecveStackLayoutCore.execfn_ptsTo arm64_platformBytes_le arm64_taskSize_lt

end ExecveStackLayout

/-! ## 6. Initial State Extraction (`loadState_stack_extract` & `loadState_world_init`) -/

private theorem loadState_unpack {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    let stackRegion : Snapshot.Region :=
      { start := execveInitialSp inputs
        perm  := Perm.rw
        bytes := execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }
    img.WellFormed = true ∧
    s0.status = .Running ∧
    s0.pc = img.entry ∧
    s0.sp = execveInitialSp inputs ∧
    MachineRegs.ofState s0 = initMachineRegs s0.sp ∧
    s0.pstate = PState.zero ∧
    s0.tpidrEl0 = 0#64 ∧
    s0.brkStart = img.brkStart ∧
    s0.brk = img.brkStart ∧
    s0.physMemAvail = inputs.init.physMemAvail ∧
    s0.fs = initFsState inputs ∧
    s0.sigAltStack = {} ∧
    s0.trace = [] ∧
    s0.mem = (⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : Memory).mapZero
      (execveStackBase inputs) inputs.init.stackSize := by
  have hb := execve_nat_bounds hvalid
  have hbld_ok := buildInitialStack_eq_ok (img := img) hvalid (by omega)
  have hrlim := rlimits_eq_default_of_valid hvalid
  unfold ElfImage.loadState at hload
  dsimp only at hload
  obtain ⟨hnwf, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨⟨sp, stackRegion⟩, hbld, hok⟩ := except_bind_ok hload
  rw [hbld_ok] at hbld
  injection hbld with hpair
  injection hpair with hsp hreg
  subst hsp hreg
  simp only [hrlim, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hok
  injection hok with hs0
  subst hs0
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hnwf
  exact ⟨hnwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complete initial register, status, heap, physical-memory, file-system, and stack-headroom
    projections from `img.loadState inputs = .ok s0` under `inputs.Valid` and
    `img.brkStart.toNat ≤ STACK_BASE_MIN`. -/
theorem loadState_state_props {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    img.WellFormed = true ∧
    s0.status = .Running ∧
    s0.pc = img.entry ∧
    s0.sp = execveInitialSp inputs ∧
    s0.sp.toNat % 16 = 0 ∧
    0x10000 ≤ s0.sp.toNat - execveStackBaseNat inputs ∧
    0x5fe000 ≤ s0.sp.toNat - execveStackBaseNat inputs ∧
    MachineRegs.ofState s0 = initMachineRegs s0.sp ∧
    s0.pstate = PState.zero ∧
    s0.tpidrEl0 = 0#64 ∧
    s0.brkStart = img.brkStart ∧
    s0.brk = img.brkStart ∧
    s0.physMemAvail = inputs.init.physMemAvail ∧
    s0.fs = initFsState inputs ∧
    s0.trace = [] := by
  obtain ⟨hwf, hst, hpc, hsp, hregs, hpst, htp, hbrks, hbrke, hpm, hfs, _, htr, _⟩ :=
    loadState_unpack hvalid hbrk hload
  have hal : s0.sp.toNat % 16 = 0 := hsp ▸ execveInitialSp_aligned16 hvalid
  have hc5 : 0x5fe000 ≤ s0.sp.toNat - execveStackBaseNat inputs := by
    rw [hsp]; exact execveStackCap_ge_0x5fe000 hvalid
  exact ⟨hwf, hst, hpc, hsp, hal, by omega, hc5, hregs, hpst, htp, hbrks, hbrke, hpm, hfs, htr⟩

/-- Extract uninitialized downward-growing `StackBelow` headroom and persistent `ExecveStackLayout`
    from the upper initial memory pool `memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat))`. -/
theorem loadState_stack_extract {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ⊢
      |==> (StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  obtain ⟨hwf, _, _, hsp, _, _, _, _, _, _, _, _, _, hmem⟩ := loadState_unpack hvalid hbrk hload
  exact ElfInitWorldCore.loadState_stack_extract_core arm64WorldOps
    arm64_platformBytes_le arm64_taskSize_lt hvalid hwf hbrk hsp hmem

/-- Initial VA-slot budget (`≥ g.initSupply`) and post-`execve` `sigAltStack = {}` projection
    from `img.loadState inputs = .ok s0` under `inputs.Valid` and `img.brkStart.toNat ≤ STACK_BASE_MIN`. -/
theorem loadState_vaSlots_and_sigAltStack_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    g.initSupply ≤ countFreeVaSlotsAt g s0.mem ∧ s0.sigAltStack = {} := by
  obtain ⟨hwf, _, _, _, _, _, _, _, _, _, _, hsas, _, hmem⟩ := loadState_unpack hvalid hbrk hload
  refine ⟨?_, hsas⟩
  have hceil : inputs.init.stackSize ≤ STACK_SIZE_MAX := hvalid.2.1.2.1.size_ceil
  have hwLen : inputs.init.stackSize ≤ 2 * g.slotBytes := by
    have hmax : STACK_SIZE_MAX = 128 * 1024 * 1024 := rfl
    cases g <;> (dsimp [VaGranularity.slotBytes]; omega)
  exact countFreeVaSlotsAt_ge_initSupply_of_window2 g (wLo := execveStackBaseNat inputs)
    (wLen := inputs.init.stackSize) hwLen
    (ElfInitWorldCore.loadState_mem_unmapped_outside_stack_for
      arm64_platformBytes_le arm64_two_taskSize_le hvalid hwf hbrk hmem)

/-- Initial 64 GiB VA-slot budget (`≥ 3998`) and post-`execve` `sigAltStack = {}` projection
    from `img.loadState inputs = .ok s0` under `inputs.Valid` and `img.brkStart.toNat ≤ STACK_BASE_MIN`. -/
theorem loadState_vaSlots_and_sigAltStack {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    3998 ≤ countFreeVaSlots s0.mem ∧ s0.sigAltStack = {} := by
  simpa only [countFreeVaSlotsAt_gib64,
    show VaGranularity.gib64.initSupply = 3998 from rfl] using
    loadState_vaSlots_and_sigAltStack_at .gib64 hvalid hbrk hload

/-- Post-`execve` kernel signal-disposition table projection (`s0.sigActions = fun _ => {}`)
    from `img.loadState inputs = .ok s0`. -/
theorem loadState_sigActions {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.sigActions = (fun _ => {}) := by
  unfold ElfImage.loadState at hload
  dsimp only at hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨⟨_, _⟩, _, hok⟩ := except_bind_ok hload
  obtain ⟨_, hok⟩ := except_ite_err_ok hok
  obtain ⟨_, hok⟩ := except_ite_err_ok hok
  injection hok with hs0
  subst hs0
  rfl

/-- `ElfImage.loadState` initializes `sigMask = inputs.init.initSigMask &&& ~~~0x40100#64` and
    `sigPending = 0#64`. -/
theorem loadState_sigMask_and_sigPending_raw {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.sigMask = (inputs.init.initSigMask &&& ~~~0x40100#64) ∧ s0.sigPending = 0#64 := by
  unfold ElfImage.loadState at hload
  dsimp only at hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨_, hload⟩ := except_ite_err_ok hload
  obtain ⟨⟨_, _⟩, _, hok⟩ := except_bind_ok hload
  obtain ⟨_, hok⟩ := except_ite_err_ok hok
  obtain ⟨_, hok⟩ := except_ite_err_ok hok
  injection hok with hs0
  subst hs0
  exact ⟨rfl, rfl⟩

/-- `ElfImage.loadState` initializes `sigMask = 0#64` (when `inputs.init.initSigMask = 0#64`)
    and `sigPending = 0#64`. -/
theorem loadState_sigMask_and_sigPending {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hload : img.loadState inputs cpu = .ok s0)
    (hmask : inputs.init.initSigMask = 0#64 := by rfl) :
    s0.sigMask = 0#64 ∧ s0.sigPending = 0#64 := by
  obtain ⟨hm, hp⟩ := loadState_sigMask_and_sigPending_raw hload
  exact ⟨by rw [hm, hmask]; rfl, hp⟩

/-- One-shot initial separation-logic world extraction at VA slot granularity `g` from
    `fullStateWorldAt g s0`, retaining `sigActionsOwn (fun _ => {})`, `sigMaskOwn 0#64`,
    and `sigPendingOwn 0#64`. -/
theorem loadState_world_init_with_sigs_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    fullStateWorldAt g s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt g g.initSupply ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  obtain ⟨hwf, _, _, hsp_eq, hregs, _, htp, hbrks, hbrke, hpm, hfs, _, htr, hmem⟩ :=
    loadState_unpack hvalid hbrk hload
  obtain ⟨hvas, hsas⟩ := loadState_vaSlots_and_sigAltStack_at g hvalid hbrk hload
  have hsa := loadState_sigActions hload
  obtain ⟨hsm, hsp⟩ := loadState_sigMask_and_sigPending hload hvalid.2.1.2.2.2
  have hstdin : s0.fs.stdin = inputs.stdin := by rw [hfs]; rfl
  have hfdc : countFreeDynamicFds s0.fs = FsState.maxOpenFds - 3 := by
    rw [hfs]; exact countFreeDynamicFds_initFsState inputs
  have hout : ProcessOutcome.traceStreamBytes .stdout s0.trace = [] := by rw [htr]; rfl
  have herr : ProcessOutcome.traceStreamBytes .stderr s0.trace = [] := by rw [htr]; rfl
  have hent : s0.fs.entries = (initFsState inputs).entries := by rw [hfs]
  have hva_split : vaSlotsAt g (countFreeVaSlotsAt g s0.mem) =
      (vaSlotsAt g g.initSupply ∗ vaSlotsAt g (countFreeVaSlotsAt g s0.mem - g.initSupply)) := by
    conv => lhs; rw [show countFreeVaSlotsAt g s0.mem =
      g.initSupply + (countFreeVaSlotsAt g s0.mem - g.initSupply) by omega]
    exact vaSlotsAt_add g g.initSupply (countFreeVaSlotsAt g s0.mem - g.initSupply)
  let Wpre : SepProp :=
    stdinStream inputs.stdin ∗
    fdOwn 1#64 .full stdioOutFdEntry ∗
    fdOwn 2#64 .full stdioOutFdEntry ∗
    regsOwn (initMachineRegs s0.sp) ∗
    tpidrOwn .full 0#64 ∗
    brkOwn img.brkStart img.brkStart ∗
    physMem inputs.init.physMemAvail ∗
    fdCredit (FsState.maxOpenFds - 3) ∗
    vaSlotsAt g g.initSupply ∗
    sigActionsOwn (fun _ => {}) ∗
    sigAltStackOwn {} ∗
    sigMaskOwn 0#64 ∗
    sigPendingOwn 0#64 ∗
    stdoutStream [] ∗
    stderrStream [] ∗
    fsEntries .full (initFsState inputs).entries ∗
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN))
  have hworld : fullStateWorldAt g s0 =
      (vaSlotsAt g (countFreeVaSlotsAt g s0.mem - g.initSupply) ∗
       (Wpre ∗ memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)))) := by
    rw [fullStateWorldAt_eq, stateBaseWorldAt_eq, hstdin, hregs, htp, hbrks, hbrke, hpm, hfdc,
      hva_split, hsa, hsas, hsm, hsp, hout, herr, hent,
      memPool_split_at_bound s0.mem STACK_BASE_MIN]
    dsimp only [Wpre]
    ac_rfl
  refine Entails.trans
    (ElfInitWorldCore.loadState_world_init_core arm64WorldOps
      arm64_platformBytes_le arm64_taskSize_lt hvalid hwf hbrk hsp_eq hmem hworld)
    (bupd_mono ?_)
  refine Entails.of_eq ?_
  change (Wpre ∗ (StackBelow _ _ ∗ ExecveStackLayout _ _ _ _ _ _)) = _
  dsimp only [Wpre]
  ac_rfl

/-- One-shot initial separation-logic world extraction from `fullStateWorld s0` under `inputs.Valid`,
    `img.brkStart.toNat ≤ STACK_BASE_MIN`, and `img.loadState inputs = .ok s0`, retaining initial
    `sigActionsOwn (fun _ => {})`, `sigMaskOwn 0#64`, and `sigPendingOwn 0#64` alongside
    `sigAltStackOwn {}` and splitting static lower memory (`< STACK_BASE_MIN`) cleanly from
    `StackBelow` + persistent `ExecveStackLayout`. -/
theorem loadState_world_init_with_sigs {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    fullStateWorld s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlots 3998 ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  simpa only [fullStateWorldAt_gib64, vaSlotsAt_gib64,
    show VaGranularity.gib64.initSupply = 3998 from rfl] using
    loadState_world_init_with_sigs_at .gib64 hvalid hbrk hload

/-- One-shot initial separation-logic world extraction at VA slot granularity `g` from
    `fullStateWorldAt g s0`. -/
theorem loadState_world_init_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    fullStateWorldAt g s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt g g.initSupply ∗
            sigAltStackOwn {} ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  refine Entails.trans (loadState_world_init_with_sigs_at g hvalid hbrk hload) (bupd_mono ?_)
  refine Entails.trans (Entails.of_eq ?_)
    (sepConj_elim_right (sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64) _)
  ac_rfl

/-- Whole-binary `ElfCorrect` bridge at VA slot granularity `g`. -/
theorem elfCorrect_of_loadState_reaches_at (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {minPhysMem : ProcessInputs → Nat}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs → inputs.Valid)
    (hreaches : ∀ inputs s0,
      inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs →
      img.loadState inputs = .ok s0 →
      Reaches (fun out => out.exitCode = 0#64 ∧ out.signal = none ∧ post inputs out)
        img.entry (fullStateWorldAt g s0) (fun _ => ⌜False⌝)) :
    ElfCorrect elfBytes pre post Program.pureMem minPhysMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_reaches_at g hparse hbrk hvalid hreaches

/-- One-shot initial separation-logic world extraction from `fullStateWorld s0` under `inputs.Valid`,
    `img.brkStart.toNat ≤ STACK_BASE_MIN`, and `img.loadState inputs cpu = .ok s0`, splitting static
    lower memory (`< STACK_BASE_MIN`) cleanly from `StackBelow` + persistent `ExecveStackLayout`. -/
theorem loadState_world_init {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    fullStateWorld s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlots 3998 ∗
            sigAltStackOwn {} ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  refine Entails.trans (loadState_world_init_with_sigs hvalid hbrk hload) (bupd_mono ?_)
  refine Entails.trans (Entails.of_eq ?_)
    (sepConj_elim_right (sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64) _)
  ac_rfl

/-- One-shot initial separation-logic world extraction at VA slot granularity `g` from
    `fullStateWorldTreeAt g s0`, retaining `sigActionsOwn`, `sigMaskOwn`, `sigPendingOwn`,
    and full inode-backed filesystem tree ownership `fsTreeOwn .full (initFsState inputs).tree`. -/
theorem loadState_world_init_with_sigs_fsTree_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    fullStateWorldTreeAt g s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt g g.initSupply ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsTreeOwn .full (initFsState inputs).tree ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  obtain ⟨hwf, _, _, hsp_eq, hregs, _, htp, hbrks, hbrke, hpm, hfs, _, htr, hmem⟩ :=
    loadState_unpack hvalid hbrk hload
  obtain ⟨hvas, hsas⟩ := loadState_vaSlots_and_sigAltStack_at g hvalid hbrk hload
  have hsa := loadState_sigActions hload
  obtain ⟨hsm, hsp⟩ := loadState_sigMask_and_sigPending hload hvalid.2.1.2.2.2
  have hstdin : s0.fs.stdin = inputs.stdin := by rw [hfs]; rfl
  have hfdc : countFreeDynamicFds s0.fs = FsState.maxOpenFds - 3 := by
    rw [hfs]; exact countFreeDynamicFds_initFsState inputs
  have hout : ProcessOutcome.traceStreamBytes .stdout s0.trace = [] := by rw [htr]; rfl
  have herr : ProcessOutcome.traceStreamBytes .stderr s0.trace = [] := by rw [htr]; rfl
  have htree : s0.fs.tree = (initFsState inputs).tree := by rw [hfs]
  have hva_split : vaSlotsAt g (countFreeVaSlotsAt g s0.mem) =
      (vaSlotsAt g g.initSupply ∗ vaSlotsAt g (countFreeVaSlotsAt g s0.mem - g.initSupply)) := by
    conv => lhs; rw [show countFreeVaSlotsAt g s0.mem =
      g.initSupply + (countFreeVaSlotsAt g s0.mem - g.initSupply) by omega]
    exact vaSlotsAt_add g g.initSupply (countFreeVaSlotsAt g s0.mem - g.initSupply)
  let Wpre : SepProp :=
    stdinStream inputs.stdin ∗
    fdOwn 1#64 .full stdioOutFdEntry ∗
    fdOwn 2#64 .full stdioOutFdEntry ∗
    regsOwn (initMachineRegs s0.sp) ∗
    tpidrOwn .full 0#64 ∗
    brkOwn img.brkStart img.brkStart ∗
    physMem inputs.init.physMemAvail ∗
    fdCredit (FsState.maxOpenFds - 3) ∗
    vaSlotsAt g g.initSupply ∗
    sigActionsOwn (fun _ => {}) ∗
    sigAltStackOwn {} ∗
    sigMaskOwn 0#64 ∗
    sigPendingOwn 0#64 ∗
    stdoutStream [] ∗
    stderrStream [] ∗
    fsTreeOwn .full (initFsState inputs).tree ∗
    memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN))
  have hworld : fullStateWorldTreeAt g s0 =
      (vaSlotsAt g (countFreeVaSlotsAt g s0.mem - g.initSupply) ∗
       (Wpre ∗ memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)))) := by
    rw [fullStateWorldTreeAt_eq, stateBaseWorldTreeAt_eq, hstdin, hregs, htp, hbrks, hbrke, hpm,
      hfdc, hva_split, hsa, hsas, hsm, hsp, hout, herr, htree,
      memPool_split_at_bound s0.mem STACK_BASE_MIN]
    dsimp only [Wpre]
    ac_rfl
  refine Entails.trans
    (ElfInitWorldCore.loadState_world_init_core arm64WorldOps
      arm64_platformBytes_le arm64_taskSize_lt hvalid hwf hbrk hsp_eq hmem hworld)
    (bupd_mono ?_)
  refine Entails.of_eq ?_
  change (Wpre ∗ (StackBelow _ _ ∗ ExecveStackLayout _ _ _ _ _ _)) = _
  dsimp only [Wpre]
  ac_rfl

/-- One-shot initial separation-logic world extraction from `fullStateWorldTree s0`, retaining
    signal state and `fsTreeOwn .full (initFsState inputs).tree`. -/
theorem loadState_world_init_with_sigs_fsTree {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    fullStateWorldTree s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlots 3998 ∗
            sigActionsOwn (fun _ => {}) ∗
            sigAltStackOwn {} ∗
            sigMaskOwn 0#64 ∗
            sigPendingOwn 0#64 ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsTreeOwn .full (initFsState inputs).tree ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  simpa only [fullStateWorldTreeAt_gib64, vaSlotsAt_gib64,
    show VaGranularity.gib64.initSupply = 3998 from rfl] using
    loadState_world_init_with_sigs_fsTree_at .gib64 hvalid hbrk hload

/-- One-shot initial separation-logic world extraction at VA slot granularity `g` from
    `fullStateWorldTreeAt g s0`, owning `fsTreeOwn .full (initFsState inputs).tree`. -/
theorem loadState_world_init_fsTree_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    fullStateWorldTreeAt g s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlotsAt g g.initSupply ∗
            sigAltStackOwn {} ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsTreeOwn .full (initFsState inputs).tree ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  refine Entails.trans (loadState_world_init_with_sigs_fsTree_at g hvalid hbrk hload) (bupd_mono ?_)
  refine Entails.trans (Entails.of_eq ?_)
    (sepConj_elim_right (sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64) _)
  ac_rfl

/-- One-shot initial separation-logic world extraction from `fullStateWorldTree s0`, owning
    `fsTreeOwn .full (initFsState inputs).tree`. -/
theorem loadState_world_init_fsTree {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    fullStateWorldTree s0 ⊢
      |==> (stdinStream inputs.stdin ∗
            fdOwn 1#64 .full stdioOutFdEntry ∗
            fdOwn 2#64 .full stdioOutFdEntry ∗
            regsOwn (initMachineRegs s0.sp) ∗
            tpidrOwn .full 0#64 ∗
            brkOwn img.brkStart img.brkStart ∗
            physMem inputs.init.physMemAvail ∗
            fdCredit (FsState.maxOpenFds - 3) ∗
            vaSlots 3998 ∗
            sigAltStackOwn {} ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsTreeOwn .full (initFsState inputs).tree ∗
            memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow s0.sp (s0.sp.toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout s0.sp inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  refine Entails.trans (loadState_world_init_with_sigs_fsTree hvalid hbrk hload) (bupd_mono ?_)
  refine Entails.trans (Entails.of_eq ?_)
    (sepConj_elim_right (sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64) _)
  ac_rfl

/-- Whole-binary `ElfCorrect` bridge via `Reaches` and `loadState_ok_of_valid`. -/
theorem elfCorrect_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {minPhysMem : ProcessInputs → Nat}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs → inputs.Valid)
    (hreaches : ∀ inputs s0,
      inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs →
      img.loadState inputs = .ok s0 →
      Reaches (fun out => out.exitCode = 0#64 ∧ out.signal = none ∧ post inputs out)
        img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfCorrect elfBytes pre post Program.pureMem minPhysMem (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_reaches hparse hbrk hvalid hreaches

/-- Whole-binary `ElfSafe` bridge via `Reaches` and `loadState_ok_of_valid`. -/
theorem elfSafe_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {minPhysMem : ProcessInputs → Nat}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs → inputs.Valid)
    (hreaches : ∀ inputs s0,
      inputs.init.physMemAvail ≥ minPhysMem inputs ∧ pre inputs →
      img.loadState inputs = .ok s0 →
      Reaches (fun out => out.exitCode = 0#64 ∧ out.signal = none ∧ True)
        img.entry (fullStateWorld s0) (fun _ => ⌜False⌝)) :
    ElfSafe elfBytes pre Program.pureMem minPhysMem (cpuPre := cpuPre) :=
  elfCorrect_of_loadState_reaches hparse hbrk hvalid hreaches

end AtomSep.Process
end
