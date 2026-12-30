/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Process.MtSingleBridge
public import ProofLib.Core.Process.ElfInitCore
public import ProofLib.Core.Process.ElfInitWorldCore
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Core.ModelCore

/-!
# Whole-Binary x86-64 ELF64 Process Initialization & Adequacy (`ProofLib.X86.Process.ElfInit`)

- **Layer / Role**: Untrusted x86-64 whole-binary process initialization and soundness
  infrastructure (`ProofLib.X86.Process`, instantiating `ProofLib.Process.ElfInitCore` and
  `ProofLib.Process.ElfInitWorldCore` on `X86.Process.{x86ElfCfg,x86Assumptions,loadState,
  ElfRunsTo}` with zero `Iris` or `Arm64` imports).
- **Purpose & Key Exports**:
  1. Static x86-64 ELF64 header summary extractors (`parseElf_props`, `parseElf_hdr_summary`,
     `checkElfHeaderAndParse`, `checkElfHeaderAndParse_sound`) and `loadState` non-vacuity
     (`loadState_ok_of_valid`, `loadState_state_props`, `loadState_userVaMapped`).
  2. Batch disjoint `memPool` carving (`memPool_split_at_bound`, `memPool_carve_below`,
     `memPool_carve_ranges`, `memPool_carve_above`, `memPool_range_split`) and `PT_LOAD`
     slice conversions (`memPool_of_phdrMapsFileSlice_{rx,ro,rw}`, `memPool_of_phdrBssRange`).
  3. Binary-independent persistent Linux x86-64 `execve(2)` initial stack layout
     (`StackBelow`, `ExecveStackLayout`, `loadState_stack_extract`, `loadState_world_init`).
  4. Whole-binary adequacy theorems (`elfInit_sound`, `elfRunsTo_of_loadState_reaches`,
     `elfRunsTo_of_loadState_execAt`, `elfCorrect_of_loadState_reaches`,
     `elfSafe_of_loadState_reaches`).
-/

set_option autoImplicit false

public section

namespace X86.Process

open AsmCore AsmCore.Process AtomSep AtomSep.IPM ElfInitCore ElfInitWorldCore
open X86 X86.ObjLink
open scoped X86.SepNotation

/-! ## 1. Shared `ElfInitCore` Re-Exports & x86-64 `execve(2)` Geometry -/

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
private theorem x86_platformBytes_le : x86ElfCfg.platformBytes.length ≤ 8 := by decide
private theorem x86_taskSize_lt : x86Assumptions.taskSize < 2 ^ 64 := by decide
private theorem x86_taskSize_le : x86Assumptions.taskSize ≤ 2 ^ 64 := by decide
/-- Canonical NUL-terminated `"x86_64\0"` platform string placed at `AT_PLATFORM`. -/
abbrev platformCStringBytes : List (BitVec 8) :=
  x86ElfCfg.platformBytes
/-- Initial x86-64 architectural register bank after `ELF_PLAT_INIT`: `rsp` set, all other GPRs, XMMs, and `rflags` zeroed, `mxcsr = 0x1F80`. -/
@[expose] def initX86Regs (rsp : BitVec 64) : X86Regs :=
  { regs := RegFile.empty.set .rsp rsp }
abbrev execveStrBlockLen (inputs : ProcessInputs) : Nat := ElfInitCore.execveStrBlockLen inputs
abbrev execveInfoLen (inputs : ProcessInputs) : Nat := execveInfoLenFor x86ElfCfg inputs
abbrev execveTablePadLen (inputs : ProcessInputs) : Nat := execveTablePadLenFor x86ElfCfg inputs
abbrev execveTableBytesLen (inputs : ProcessInputs) : Nat := execveTableBytesLenFor x86ElfCfg inputs
abbrev execveInfoBaseNat (inputs : ProcessInputs) : Nat := execveInfoBaseNatFor x86ElfCfg inputs
abbrev execveRandomAddr (inputs : ProcessInputs) : BitVec 64 := execveRandomAddrFor x86ElfCfg inputs
abbrev execvePlatformAddr (inputs : ProcessInputs) : BitVec 64 := execvePlatformAddrFor x86ElfCfg inputs
abbrev execveArgvStrBase (inputs : ProcessInputs) : BitVec 64 := execveArgvStrBaseFor x86ElfCfg inputs
abbrev execveArgvAddrs (inputs : ProcessInputs) : List (BitVec 64) := execveArgvAddrsFor x86ElfCfg inputs
abbrev execveEnvpStrBase (inputs : ProcessInputs) : BitVec 64 := execveEnvpStrBaseFor x86ElfCfg inputs
abbrev execveEnvpAddrs (inputs : ProcessInputs) : List (BitVec 64) := execveEnvpAddrsFor x86ElfCfg inputs
abbrev execveExecfnAddr (inputs : ProcessInputs) : BitVec 64 := execveExecfnAddrFor x86ElfCfg inputs
abbrev execveAuxvEntries (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phent phnum : Nat)
    (entryAddr : BitVec 64) : List (BitVec 64 × BitVec 64) :=
  execveAuxvEntriesFor x86ElfCfg inputs phdrAddr phent phnum entryAddr
abbrev execveInitialSpNat (inputs : ProcessInputs) : Nat := execveInitialSpNatFor x86ElfCfg inputs
abbrev execveInitialSp (inputs : ProcessInputs) : BitVec 64 := execveInitialSpFor x86ElfCfg inputs
abbrev execveStackCap (inputs : ProcessInputs) : Nat := execveStackCapFor x86ElfCfg inputs
abbrev execveTableWords (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phent phnum : Nat)
    (entryAddr : BitVec 64) : List (BitVec 64) :=
  execveTableWordsFor x86ElfCfg inputs phdrAddr phent phnum entryAddr
abbrev execveInfoBytes (inputs : ProcessInputs) : List (BitVec 8) := execveInfoBytesFor x86ElfCfg inputs
abbrev execveFrameBytes (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phent phnum : Nat)
    (entryAddr : BitVec 64) : List (BitVec 8) :=
  execveFrameBytesFor x86ElfCfg inputs phdrAddr phent phnum entryAddr

/-! ## 2. ELF64 Parsing, `loadState` Non-Vacuity, & User-VA Bounds -/

/-- Extract `inputs.init.rlimits = {}` from `inputs.Valid`. -/
theorem rlimits_eq_default_of_valid {inputs : ProcessInputs} (hv : ProcessInputs.Valid inputs) :
    inputs.init.rlimits = {} := by
  obtain ⟨hr1, hr2, hr3⟩ := hv.2.1.2.2.1
  cases h : inputs.init.rlimits with
  | mk a d f =>
    simp only [h] at hr1 hr2 hr3
    subst hr1; subst hr2; subst hr3; rfl
/-- Under `ProcessInputs.Valid inputs` and `img.brkStart.toNat ≤ execveStackBaseNat inputs`, `buildInitialStack img inputs` succeeds with `(execveInitialSp inputs, stackRegion)`. -/
theorem buildInitialStack_eq_ok {img : ElfImage} {inputs : ProcessInputs}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ execveStackBaseNat inputs) :
    buildInitialStack img inputs =
      .ok (execveInitialSp inputs,
        { start := execveInitialSp inputs
          perm  := Perm.rw
          bytes := execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }) :=
  buildInitialStackFor_eq_ok x86_platformBytes_le hvalid hbrk
/-- Non-vacuity of `X86.Process.loadState`: for any well-formed x86-64 image with `img.brkStart.toNat ≤ STACK_BASE_MIN` and any valid `inputs`, `loadState img inputs` succeeds with `.ok s0`. -/
theorem loadState_ok_of_valid {img : ElfImage} {inputs : ProcessInputs}
    (hwf : imageWellFormed img = true)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ProcessInputs.Valid inputs)
    (cpu : CpuProfile := .baseline) :
    ∃ s0, loadState img inputs cpu = .ok s0 := by
  have hbase_ge : STACK_BASE_MIN ≤ execveStackBaseNat inputs := hvalid.2.1.2.1.base_floor
  have hbld := buildInitialStack_eq_ok hvalid (Nat.le_trans hbrk hbase_ge)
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
  have heval : (loadState img inputs cpu).isOk = true := by
    unfold loadState
    dsimp only
    simp only [hwf, Bool.not_true, hdirs, hfiles, hrlim, Bool.false_eq_true, ↓reduceIte, hbld]
    rfl
  cases hls : loadState img inputs cpu with
  | ok s0 => exact ⟨s0, rfl⟩
  | error _ => simp [hls, Except.isOk, Except.toBool] at heval
/-- Structural properties guaranteed by `parseElf elfBytes = .ok img`. -/
theorem parseElf_props {elfBytes : List (BitVec 8)} {img : ElfImage}
    (hparse : parseElf elfBytes = .ok img) :
    imageWellFormed img = true ∧
    img.phent = 56 ∧
    img.phnum = listReadU16LE elfBytes 56 ∧
    img.entry = BitVec.ofNat 64 (listReadU64LE elfBytes 24) :=
  parseFor_props hparse
/-- Fast header-only summary of `img` computed solely from `hdrBytes = elfBytes.take (64 + 56 * ePhnum)`. -/
theorem parseElf_hdr_summary {elfBytes hdrBytes : List (BitVec 8)} {img : ElfImage} {ePhnum : Nat}
    (hparse : parseElf elfBytes = .ok img)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hhdr_ok : X86.ObjLink.elf64HeaderOk hdrBytes ePhnum = true) :
    imageWellFormed img = true ∧
    img.entry = BitVec.ofNat 64 (listReadU64LE hdrBytes 24) ∧
    img.phent = 56 ∧
    img.phnum = ePhnum ∧
    (img.phdrVaddr, img.brkStart) = computePhdrAndBrk hdrBytes :=
  parseFor_hdr_summary (eMachine := 62) hparse hhdr hhdr_ok
/-- Computable whole-binary header + parse checker for x86-64 static `ET_EXEC` ELFs. -/
@[expose] def checkElfHeaderAndParse (elfBytes : List (BitVec 8))
    (entry phdrVaddr : BitVec 64) (phnum : Nat) (maxBrk : Nat := STACK_BASE_MIN) : Bool :=
  checkElfHeaderAndParseFor x86ElfCfg elfBytes entry phdrVaddr phnum maxBrk
/-- Soundness of `checkElfHeaderAndParse`. -/
theorem checkElfHeaderAndParse_sound {elfBytes : List (BitVec 8)}
    {entry phdrVaddr : BitVec 64} {phnum maxBrk : Nat}
    (h : checkElfHeaderAndParse elfBytes entry phdrVaddr phnum maxBrk = true) :
    ∃ img,
      parseElf elfBytes = .ok img ∧
      imageWellFormed img = true ∧
      img.entry = entry ∧
      img.phdrVaddr = phdrVaddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ maxBrk :=
  checkElfHeaderAndParseFor_sound h
private theorem except_ite_err {ε α : Type} {c : Bool} {e : ε} {k : Except ε α} {v : α}
    (h : (if c = true then Except.error e else k) = Except.ok v) :
    c = false ∧ k = Except.ok v := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, h⟩
/-- Concrete `s0.cpu = cpu` identity for a freshly loaded x86-64 process state `s0`. -/
theorem loadState_cpu_eq {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile}
    {s0 : X86.State} (hload : loadState img inputs cpu = .ok s0) :
    s0.cpu = cpu := by
  unfold loadState at hload
  cases hwf : imageWellFormed img with
  | false => simp only [hwf, Bool.not_false, ↓reduceIte, bind, Except.bind] at hload; cases hload
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hload
    cases hd : inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) with
    | true => simp only [hd, ↓reduceIte, bind, Except.bind] at hload; cases hload
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hload
      cases hf : inputs.files.any (fun (p, bs) => hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) with
      | true => simp only [hf, ↓reduceIte, bind, Except.bind] at hload; cases hload
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hload
        cases hst : buildInitialStack img inputs with
        | error _ => simp only [hst, bind, Except.bind] at hload; cases hload
        | ok pair =>
          rcases pair with ⟨sp0, stackRegion⟩
          simp only [hst, bind, Except.bind] at hload
          obtain ⟨_, hload⟩ := except_ite_err hload
          obtain ⟨_, hload⟩ := except_ite_err hload
          change Except.ok _ = Except.ok s0 at hload
          injection hload with hs0
          subst hs0; rfl
/-- Concrete field identities for a freshly loaded x86-64 process state `s0`. -/
theorem loadState_state_props {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile}
    {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0) :
    imageWellFormed img = true ∧
    s0.status = .Running ∧
    s0.rip = img.entry ∧
    s0.regs.get .rsp = execveInitialSp inputs ∧
    X86Regs.ofState s0 = initX86Regs (s0.regs.get .rsp) ∧
    s0.fsBase = 0#64 ∧
    s0.gsBase = 0#64 ∧
    s0.os.fs = initFsState inputs ∧
    s0.os.trace = [] ∧
    s0.os.sigMask = 0#64 ∧
    s0.os.sigPending = 0#64 ∧
    s0.os.rlimits = {} ∧
    s0.mem = (⟨Snapshot.loadCellAt (img.segments ++
      [{ start := execveInitialSp inputs
         perm  := Perm.rw
         bytes := execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }])⟩ : X86.Memory).mapZero
      (execveStackBase inputs) inputs.init.stackSize := by
  have hbase_ge : STACK_BASE_MIN ≤ execveStackBaseNat inputs := hvalid.2.1.2.1.base_floor
  have hbld := buildInitialStack_eq_ok hvalid (Nat.le_trans hbrk hbase_ge)
  have hrlim := rlimits_eq_default_of_valid hvalid
  have hsigMask : inputs.init.initSigMask &&& ~~~0x40100#64 = 0#64 := by
    rw [hvalid.2.1.2.2.2]; rfl
  unfold loadState at hload
  cases hwf : imageWellFormed img with
  | false => simp only [hwf, Bool.not_false, ↓reduceIte, bind, Except.bind] at hload; cases hload
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hload
    cases hdirs : inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) with
    | true => simp only [hdirs, ↓reduceIte, bind, Except.bind] at hload; cases hload
    | false =>
      simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload
      cases hfiles : inputs.files.any (fun (p, bs) =>
          hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) with
      | true => simp only [hfiles, ↓reduceIte, bind, Except.bind] at hload; cases hload
      | false =>
        simp only [hfiles, Bool.false_eq_true, ↓reduceIte, hbld, bind, Except.bind] at hload
        obtain ⟨_, hload⟩ := except_ite_err hload
        obtain ⟨_, hload⟩ := except_ite_err hload
        change Except.ok _ = Except.ok s0 at hload
        injection hload with hs0
        subst hs0
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsigMask, rfl, hrlim, ?_⟩
        simp only [hrlim, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rfl
/-- Concrete VM and signal field identities for a freshly loaded x86-64 process state `s0`. -/
theorem loadState_vm_props {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile}
    {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0) :
    s0.os.brkStart = img.brkStart ∧ s0.os.brk = img.brkStart ∧
    s0.os.physMemAvail = inputs.init.physMemAvail ∧
    s0.os.sigActions = (fun _ => {}) ∧ s0.os.sigAltStack = {} := by
  have hbld := buildInitialStack_eq_ok hvalid (Nat.le_trans hbrk hvalid.2.1.2.1.base_floor)
  unfold loadState at hload
  cases hwf : imageWellFormed img with
  | false => simp only [hwf, Bool.not_false, ↓reduceIte, bind, Except.bind] at hload; cases hload
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hload
    cases hd : inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) with
    | true => simp only [hd, ↓reduceIte, bind, Except.bind] at hload; cases hload
    | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hload
      cases hf : inputs.files.any (fun (p, bs) => hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) with
      | true => simp only [hf, ↓reduceIte, bind, Except.bind] at hload; cases hload
      | false =>
        simp only [hf, Bool.false_eq_true, ↓reduceIte, hbld, bind, Except.bind] at hload
        obtain ⟨_, hload⟩ := except_ite_err hload; obtain ⟨_, hload⟩ := except_ite_err hload
        change Except.ok _ = Except.ok s0 at hload; injection hload with hs0; subst hs0
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
private theorem va_lt_of_sub_lt_x86 {vaLimit : Nat} (hlim : vaLimit ≤ 2 ^ 64)
    {base a : BitVec 64} {len : Nat}
    (hbound : base.toNat + len ≤ vaLimit) (hlt : (a - base).toNat < len) :
    a.toNat < vaLimit := by
  have ha := a.isLt
  have hb := base.isLt
  rw [BitVec.toNat_sub] at hlt
  omega
private theorem loadCellAt_userVaMapped {vaLimit : Nat} (hlim : vaLimit ≤ 2 ^ 64)
    {rs : List Snapshot.Region}
    (hrs : ∀ r ∈ rs, r.start.toNat + r.bytes.length ≤ vaLimit) :
    ∀ a : BitVec 64, ((⟨Snapshot.loadCellAt rs⟩ : X86.Memory).perm a).mapped = true →
      a.toNat < vaLimit := by
  intro a hm
  unfold Mem.perm Option.mapped Snapshot.loadCellAt at hm
  induction rs with
  | nil => simp at hm
  | cons r rest ih =>
    simp only [List.findSome?_cons] at hm
    by_cases hlt : (a - r.start).toNat < r.bytes.length
    · exact va_lt_of_sub_lt_x86 hlim (hrs r (List.mem_cons_self ..)) hlt
    · simp only [hlt, ↓reduceDIte] at hm
      exact ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) hm
/-- Every mapped byte of a freshly loaded x86-64 process state lies strictly below `X86_USER_VA_LIMIT` (`2^47 - 4096`). -/
theorem loadState_userVaMapped {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile}
    {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0) :
    ∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat := by
  obtain ⟨hwf, _, _, _, _, _, _, _, _, _, _, _, hmem⟩ := loadState_state_props hvalid hbrk hload
  obtain ⟨_, hb2, hb3, _, hb5, hb6, hb7, hb8, _⟩ := execve_nat_bounds_for x86_platformBytes_le hvalid
  have hframe_len :
      (execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry).length =
        execveTableBytesLen inputs + execveInfoLen inputs :=
    length_execveFrameBytesFor x86ElfCfg _ _ _ _ hvalid.2.1.1.random16
  have hlim64 : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 64 := by decide
  have hsegs : ∀ r ∈ img.segments, r.start.toNat + r.bytes.length ≤ X86_USER_VA_LIMIT.toNat := by
    unfold imageWellFormed ElfImage.WellFormedFor at hwf
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    intro r hr
    have hle := hwf.2 r hr
    have hstk : STACK_BASE_MIN ≤ X86_USER_VA_LIMIT.toNat := by decide
    omega
  have hbase_va :
      ∀ a : BitVec 64,
        ((⟨Snapshot.loadCellAt (img.segments ++
          [{ start := execveInitialSp inputs
             perm  := Perm.rw
             bytes := execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }])⟩ : X86.Memory).perm a).mapped = true →
        a.toNat < X86_USER_VA_LIMIT.toNat := by
    refine loadCellAt_userVaMapped hlim64 fun r hr => ?_
    rcases List.mem_append.mp hr with hr_seg | hr_stk
    · exact hsegs r hr_seg
    · simp only [List.mem_singleton] at hr_stk
      subst hr_stk
      have htop : inputs.init.stackTop.toNat ≤ X86_USER_VA_LIMIT.toNat := hb3
      dsimp only
      rw [hb7, hframe_len]
      dsimp only [execveTableBytesLen, execveInfoLen]
      omega
  rw [hmem]
  exact AtomSep.LinuxMem.mapZero_userVaMapped hlim64 hbase_va (by rw [hb8]; exact Nat.le_trans (Nat.le_of_eq hb2) hb3)
/-- Every virtual address in `[img.brkStart.toNat, STACK_BASE_MIN)` is unmapped in `loadState img inputs = .ok s0`. -/
theorem loadState_unmapped_brk_gap {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile}
    {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0) :
    ∀ a : BitVec 64, img.brkStart.toNat ≤ a.toNat → a.toNat < STACK_BASE_MIN → s0.mem.perm a = none := by
  obtain ⟨hwf, _, _, _, _, _, _, _, _, _, _, _, hmem⟩ := loadState_state_props hvalid hbrk hload
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, _⟩ := execve_nat_bounds_for x86_platformBytes_le hvalid
  have hframe_len := length_execveFrameBytesFor x86ElfCfg img.phdrVaddr img.phent img.phnum img.entry hvalid.2.1.1.random16
  unfold imageWellFormed ElfImage.WellFormedFor at hwf
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  have htask : x86Assumptions.taskSize < 2 ^ 64 := x86_taskSize_lt
  intro a ha_lo ha_hi
  have hnot_in : ∀ (base : BitVec 64) (len : Nat),
      (base.toNat + len ≤ a.toNat ∨ (a.toNat < base.toNat ∧ base.toNat + len ≤ 2 ^ 64)) →
      ¬ ((a - base).toNat < len) := by
    intro base len h; have := a.isLt; have := base.isLt; rw [BitVec.toNat_sub]; omega
  have hbase_none :
      Snapshot.loadCellAt (img.segments ++
        [{ start := execveInitialSp inputs, perm := Perm.rw,
           bytes := execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry }]) a = none := by
    unfold Snapshot.loadCellAt; rw [List.findSome?_eq_none_iff]; intro r hr
    rcases List.mem_append.mp hr with hr_seg | hr_stk
    · have hle := hwf.2 r hr_seg
      simp only [hnot_in r.start r.bytes.length (Or.inl (by omega)), ↓reduceDIte]
    · simp only [List.mem_singleton] at hr_stk; subst hr_stk
      have hnlt : ¬ ((a - execveInitialSp inputs).toNat <
          (execveFrameBytes inputs img.phdrVaddr img.phent img.phnum img.entry).length) := by
        refine hnot_in (execveInitialSp inputs) _ (Or.inr ⟨?_, ?_⟩)
        · dsimp only [execveInitialSp]; rw [hb7]; omega
        · dsimp only [execveInitialSp, execveFrameBytes]; rw [hb7, hframe_len]; omega
      simp only [hnlt, ↓reduceDIte]
  have ha_off : decide ((a - execveStackBase inputs).toNat < inputs.init.stackSize) = false :=
    decide_eq_false (hnot_in (execveStackBase inputs) inputs.init.stackSize (Or.inr ⟨by omega, by omega⟩))
  have hs0_cell : s0.mem.cells a = none := by
    rw [hmem]; dsimp only [Mem.mapZero]; rw [ha_off, Bool.false_and]; exact hbase_none
  simp [Mem.perm, hs0_cell]

/-! ## 3. Batch Disjoint `memPool` Carving & `PT_LOAD` Slice Conversions -/

theorem memPool_split_at_bound (m : X86.Memory) (bound : Nat) :
    X86.memPool m (fun _ => true) =
      (X86.memPool m (fun a => decide (a.toNat < bound)) ∗
       X86.memPool m (fun a => decide (bound ≤ a.toNat))) :=
  memPool_split_at_bound_core x86WorldOps m bound
theorem memPool_carve_below {m : X86.Memory} {ivs : List (BitVec 64 × Nat)} {bound : Nat}
    (hbound : bound ≤ 2 ^ 64) (hdisj : rangesDisjointIn ivs bound = true) :
    X86.memPool m (fun a => decide (a.toNat < bound)) ⊢
      sepBigCore (ivs.map fun iv => X86.memPool m (addrRangeDom iv.1 iv.2)) :=
  memPool_carve_below_core x86WorldOps hbound hdisj
theorem memPool_carve_ranges {m : X86.Memory} {ivs : List (BitVec 64 × Nat)}
    (hdisj : rangesDisjointIn ivs (2 ^ 64) = true) :
    X86.memPool m (fun _ => true) ⊢
      sepBigCore (ivs.map fun (base, len) => X86.memPool m (addrRangeDom base len)) :=
  memPool_carve_ranges_core x86WorldOps hdisj
theorem memPool_carve_above {m : X86.Memory} {lo : Nat} {base : BitVec 64} {len : Nat}
    (hlo : lo ≤ base.toNat) (hhi : base.toNat + len ≤ 2 ^ 64) :
    X86.memPool m (fun a => decide (lo ≤ a.toNat)) ⊢
      X86.memPool m (addrRangeDom base len) :=
  memPool_carve_above_core x86WorldOps hlo hhi
theorem memPool_range_split (m : X86.Memory) (addr : BitVec 64) {n1 n2 : Nat}
    (hsum : n1 + n2 ≤ 2 ^ 64) :
    X86.memPool m (addrRangeDom addr (n1 + n2)) =
      (X86.memPool m (addrRangeDom addr n1) ∗
       X86.memPool m (addrRangeDom (addr + BitVec.ofNat 64 n1) n2)) :=
  memPool_range_split_core x86WorldOps m addr hsum
theorem memPool_of_phdrMapsFileSlice_rx {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 5 2 = true) :
    X86.memPool s0.mem (addrRangeDom vaddr len) =
      (X86.codeAt vaddr slice ∗ X86.ptsTo vaddr .discarded slice) :=
  memPool_of_phdrMapsFileSlice_rx_core x86WorldOps hparse (elfMemLoaded_of_loadState hload)
    hhdr hslice hphdr
theorem memPool_of_phdrMapsFileSlice_rw {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 6 1 = true) :
    X86.memPool s0.mem (addrRangeDom vaddr len) =
      X86.ptsTo vaddr .full slice :=
  memPool_of_phdrMapsFileSlice_rw_core x86WorldOps hparse (elfMemLoaded_of_loadState hload)
    hhdr hslice hphdr
theorem memPool_of_phdrMapsFileSlice_ro {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 4 2 = true) :
    X86.memPool s0.mem (addrRangeDom vaddr len) ⊢
      X86.ptsTo vaddr .discarded slice :=
  memPool_of_phdrMapsFileSlice_ro_core x86WorldOps hparse (elfMemLoaded_of_loadState hload)
    hhdr hslice hphdr
theorem memPool_of_phdrBssRange {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {hdrBytes : List (BitVec 8)} {ePhnum len : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hhdr_ok : elf64HeaderOk hdrBytes ePhnum = true)
    (hphdr : anyProgramHeader (phdrEntryMapsBssRange vaddr len) ePhnum (hdrBytes.drop 64) = true) :
    X86.memPool s0.mem (addrRangeDom vaddr len) =
      X86.ptsTo vaddr .full (List.replicate len 0#8) :=
  memPool_of_phdrBssRange_core x86WorldOps hparse (elfMemLoaded_of_loadState hload)
    hhdr hhdr_ok hphdr

/-! ## 4. Persistent `ExecveStackLayout`, `StackBelow`, & Initial-World Carving -/

/-- Downward-growing uninitialized x86-64 stack ownership `[sp - cap, sp)` without underflow. -/
@[expose] def StackBelow (sp : BitVec 64) (cap : Nat) : X86.SepProp :=
  StackBelowCore sp cap
/-- Binary-independent persistent Linux x86-64 `execve(2)` initial stack frame at `sp`. -/
@[expose] def ExecveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) : X86.SepProp :=
  ExecveStackLayoutCore x86ElfCfg x86Assumptions sp inputs phdrAddr phent phnum entryAddr
instance instIsPersistentExecveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    IsPersistent (L := instIpmLogicX86) (ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr) :=
  instIsPersistentExecveStackLayoutCore x86ElfCfg x86Assumptions sp inputs phdrAddr phent phnum entryAddr
instance sepPersistent_execveStackLayout (sp : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    X86.SepPersistent (ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr) :=
  (instIsPersistentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr).persistent
namespace ExecveStackLayout
theorem valid_and_sp {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ⌜ProcessInputs.Valid inputs ∧ sp = execveInitialSp inputs ∧ sp.toNat % 16 = 0⌝ :=
  ExecveStackLayoutCore.valid_and_sp x86_platformBytes_le
theorem table_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      X86.ptsTo sp .discarded
        ((execveTableWords inputs phdrAddr phent phnum entryAddr).flatMap (AsmCore.Obj.bytesLE 8)) :=
  ExecveStackLayoutCore.table_ptsTo x86_platformBytes_le x86_taskSize_le
theorem info_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      X86.ptsTo (execveRandomAddr inputs) .discarded (execveInfoBytes inputs) :=
  ExecveStackLayoutCore.info_ptsTo x86_platformBytes_le x86_taskSize_lt
theorem argc_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64G sp .discarded (BitVec.ofNat 64 inputs.argv.length) :=
  ExecveStackLayoutCore.argc_ptsTo x86_platformBytes_le x86_taskSize_le
theorem argv_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {i : Nat} (hi : i < inputs.argv.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64G (execveArgvPtr sp + BitVec.ofNat 64 (8 * i)) .discarded
        ((execveArgvAddrs inputs)[i]'(by simp [execveArgvAddrs, execveArgvAddrsFor, packCStringList_eq, hi])) :=
  ExecveStackLayoutCore.argv_ptr_ptsTo x86_platformBytes_le x86_taskSize_le hi
theorem argv_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64G (execveArgvPtr sp + BitVec.ofNat 64 (8 * inputs.argv.length)) .discarded 0#64 :=
  ExecveStackLayoutCore.argv_null_ptsTo x86_platformBytes_le x86_taskSize_le
theorem envp_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {i : Nat} (hi : i < inputs.envp.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64G (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * i)) .discarded
        ((execveEnvpAddrs inputs)[i]'(by simp [execveEnvpAddrs, execveEnvpAddrsFor, packCStringList_eq, hi])) :=
  ExecveStackLayoutCore.envp_ptr_ptsTo x86_platformBytes_le x86_taskSize_le hi
theorem envp_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64G (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length)) .discarded 0#64 :=
  ExecveStackLayoutCore.envp_null_ptsTo x86_platformBytes_le x86_taskSize_le
theorem auxv_entry_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {i : Nat} (hi : i < (execveAuxvEntries inputs phdrAddr phent phnum entryAddr).length) :
    let e := (execveAuxvEntries inputs phdrAddr phent phnum entryAddr)[i]'hi
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      (ptsToU64G (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * i)) .discarded e.1 ∗
       ptsToU64G (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * i + 8)) .discarded e.2) :=
  ExecveStackLayoutCore.auxv_entry_ptsTo x86_platformBytes_le x86_taskSize_le hi
theorem auxv_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    let n := (execveAuxvEntries inputs phdrAddr phent phnum entryAddr).length
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      (ptsToU64G (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n)) .discarded 0#64 ∗
       ptsToU64G (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n + 8)) .discarded 0#64) :=
  ExecveStackLayoutCore.auxv_null_ptsTo x86_platformBytes_le x86_taskSize_le
theorem random_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      X86.ptsTo (execveRandomAddr inputs) .discarded inputs.init.auxv.randomBytes :=
  ExecveStackLayoutCore.random_ptsTo x86_platformBytes_le x86_taskSize_lt
theorem platform_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      X86.ptsTo (execvePlatformAddr inputs) .discarded platformCStringBytes :=
  ExecveStackLayoutCore.platform_ptsTo x86_platformBytes_le x86_taskSize_lt
theorem argv_cstr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {i : Nat} (hi : i < inputs.argv.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      X86.ptsTo ((execveArgvAddrs inputs)[i]'(by simp [execveArgvAddrs, execveArgvAddrsFor, packCStringList_eq, hi])) .discarded
        (inputs.argv[i]'hi ++ [0#8]) :=
  ExecveStackLayoutCore.argv_cstr_ptsTo x86_platformBytes_le x86_taskSize_lt hi
theorem envp_cstr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {i : Nat} (hi : i < inputs.envp.length) :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      X86.ptsTo ((execveEnvpAddrs inputs)[i]'(by simp [execveEnvpAddrs, execveEnvpAddrsFor, packCStringList_eq, hi])) .discarded
        (inputs.envp[i]'hi ++ [0#8]) :=
  ExecveStackLayoutCore.envp_cstr_ptsTo x86_platformBytes_le x86_taskSize_lt hi
theorem execfn_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      X86.ptsTo (execveExecfnAddr inputs) .discarded (inputs.execfn ++ [0#8]) :=
  ExecveStackLayoutCore.execfn_ptsTo x86_platformBytes_le x86_taskSize_lt

end ExecveStackLayout
/-- Extract `StackBelow` and `ExecveStackLayout` from the upper `memPool` (`a ≥ STACK_BASE_MIN`). -/
theorem loadState_stack_extract {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile}
    {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0) :
    X86.memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ⊢
      |==> (StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout (s0.regs.get .rsp) inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  obtain ⟨hwf, _, _, hrsp, _, _, _, _, _, _, _, _, hmem⟩ := loadState_state_props hvalid hbrk hload
  exact loadState_stack_extract_core x86WorldOps x86_platformBytes_le x86_taskSize_lt
    hvalid hwf hbrk hrsp hmem
/-- Carve `X86.fullStateWorld s0` into initial x86-64 architectural resources (`regsOwn`, `fsBaseOwn`, `gsBaseOwn`, stdio/FS, lower `memPool`, `StackBelow`, and `ExecveStackLayout`). -/
theorem loadState_world_init {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile}
    {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0) :
    X86.fullStateWorld s0 ⊢
      |==> (X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
            X86.fsBaseOwn 0#64 ∗
            X86.gsBaseOwn 0#64 ∗
            X86.stdinOwn inputs.stdin ∗
            X86.stdoutOwn [] ∗
            X86.stderrOwn [] ∗
            X86.fsOwn .full (initFsState inputs).entries ∗
            X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout (s0.regs.get .rsp) inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  obtain ⟨hwf, _, _, hrsp, hregs, hfs, hgs, hfsState, htrace, _, _, _, hmem⟩ :=
    loadState_state_props hvalid hbrk hload
  let Wpre : X86.SepProp :=
    X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
    X86.fsBaseOwn 0#64 ∗
    X86.gsBaseOwn 0#64 ∗
    X86.stdinOwn inputs.stdin ∗
    X86.stdoutOwn [] ∗
    X86.stderrOwn [] ∗
    X86.fsOwn .full (initFsState inputs).entries ∗
    X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN))
  have hworld : X86.fullStateWorld s0 =
      (X86.emp ∗ (Wpre ∗ X86.memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)))) := by
    rw [X86.fullStateWorld_eq, hregs, hfs, hgs, hfsState, htrace, memPool_split_at_bound s0.mem STACK_BASE_MIN]
    show _ = (X86.emp ∗ ((_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) ∗ _))
    rw [X86.emp_sepConj]
    simp only [X86.sepConj_assoc]
    rfl
  have hcore := loadState_world_init_core x86WorldOps (FullWorld := X86.fullStateWorld s0)
    (Extra := X86.emp) (Wpre := Wpre) x86_platformBytes_le x86_taskSize_lt
    hvalid hwf hbrk hrsp hmem hworld
  refine X86.Entails.trans hcore (X86.bupd_mono ?_)
  show (Wpre ∗ StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
        ExecveStackLayout (s0.regs.get .rsp) inputs img.phdrVaddr img.phent img.phnum img.entry) ⊢ _
  simp only [Wpre, X86.sepConj_assoc]
  exact X86.Entails.rfl
/-- Initial VA-slot supply bound (`x86VaInitSupply g ≤ countFreeVaSlotsAt g s0.mem`) when the initial stack fits within two `g.slotBytes` windows. -/
theorem loadState_freeVaSlotsAt_ge (g : AtomSep.VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0)
    (hsz : inputs.init.stackSize ≤ 2 * g.slotBytes) :
    X86.x86VaInitSupply g ≤ X86.countFreeVaSlotsAt g s0.mem := by
  obtain ⟨hwf, _, _, _, _, _, _, _, _, _, _, _, hmem⟩ := loadState_state_props hvalid hbrk hload
  exact X86.countFreeVaSlotsAt_ge_initSupply_of_window2 g hsz
    (loadState_mem_unmapped_outside_stack_for x86_platformBytes_le
      (by decide : 2 * x86Assumptions.taskSize ≤ 2 ^ 64) hvalid hwf hbrk hmem)
/-- Carve `X86.fullStateWorldAt g s0` into initial architectural, VM, FD-credit, VA-slot (`g`), signal, lower `memPool`, `StackBelow`, and `ExecveStackLayout` ownership. -/
theorem loadState_world_init_at (g : AtomSep.VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0) :
    X86.fullStateWorldAt g s0 ⊢
      |==> (X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
            X86.fsBaseOwn 0#64 ∗
            X86.gsBaseOwn 0#64 ∗
            X86.stdinOwn inputs.stdin ∗
            X86.stdoutOwn [] ∗
            X86.stderrOwn [] ∗
            X86.fsOwn .full (initFsState inputs).entries ∗
            X86.brkOwn img.brkStart img.brkStart ∗
            X86.physMemOwn inputs.init.physMemAvail ∗
            X86.fdCredit (FsState.maxOpenFds - 3) ∗
            X86.vaSlotsAt g (X86.x86VaInitSupply g) ∗
            X86.sigStateOwn (fun _ => {}) {} 0#64 0#64 ∗
            X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout (s0.regs.get .rsp) inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  obtain ⟨hwf, _, _, hrsp, hregs, hfs, hgs, hfsState, htrace, hsm, hsp, _, hmem⟩ :=
    loadState_state_props hvalid hbrk hload
  obtain ⟨hbrks, hbrke, hpm, hsa, hsas⟩ := loadState_vm_props hvalid hbrk hload
  have hsz : inputs.init.stackSize ≤ 2 * g.slotBytes := by
    have hceil : inputs.init.stackSize ≤ STACK_SIZE_MAX := hvalid.2.1.2.1.size_ceil
    have hmax : STACK_SIZE_MAX = 128 * 1024 * 1024 := rfl
    cases g <;> (dsimp [AtomSep.VaGranularity.slotBytes]; omega)
  have hva_ge := loadState_freeVaSlotsAt_ge g hvalid hbrk hload hsz
  have hva_split : X86.vaSlotsAt g (X86.countFreeVaSlotsAt g s0.mem) =
      (X86.vaSlotsAt g (X86.x86VaInitSupply g) ∗
       X86.vaSlotsAt g (X86.countFreeVaSlotsAt g s0.mem - X86.x86VaInitSupply g)) := by
    conv => lhs; rw [show X86.countFreeVaSlotsAt g s0.mem =
      X86.x86VaInitSupply g + (X86.countFreeVaSlotsAt g s0.mem - X86.x86VaInitSupply g) by omega]
    exact X86.vaSlotsAt_add g _ _
  let Wpre : X86.SepProp :=
    X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
    X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
    X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
    X86.fsOwn .full (initFsState inputs).entries ∗
    X86.brkOwn img.brkStart img.brkStart ∗
    X86.physMemOwn inputs.init.physMemAvail ∗
    X86.fdCredit (FsState.maxOpenFds - 3) ∗
    X86.vaSlotsAt g (X86.x86VaInitSupply g) ∗
    X86.sigStateOwn (fun _ => {}) {} 0#64 0#64 ∗
    X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN))
  have hworld : X86.fullStateWorldAt g s0 =
      (X86.vaSlotsAt g (X86.countFreeVaSlotsAt g s0.mem - X86.x86VaInitSupply g) ∗
        (Wpre ∗ X86.memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)))) := by
    rw [X86.fullStateWorldAt_eq, X86.fullStateWorld_eq, hregs, hfs, hgs, hfsState, htrace,
      hbrks, hbrke, hpm, hsa, hsas, hsm, hsp, AtomSep.countFreeDynamicFds_initFsState, hva_split,
      memPool_split_at_bound s0.mem STACK_BASE_MIN]
    dsimp only [Wpre]
    ac_rfl
  have hcore := loadState_world_init_core x86WorldOps (FullWorld := X86.fullStateWorldAt g s0)
    (Extra := X86.vaSlotsAt g (X86.countFreeVaSlotsAt g s0.mem - X86.x86VaInitSupply g))
    (Wpre := Wpre) x86_platformBytes_le x86_taskSize_lt hvalid hwf hbrk hrsp hmem hworld
  refine X86.Entails.trans hcore (X86.bupd_mono ?_)
  refine X86.Entails.of_eq ?_
  change (Wpre ∗ (StackBelow _ _ ∗ ExecveStackLayout _ _ _ _ _ _)) = _
  dsimp only [Wpre]
  ac_rfl
/-- Carve `X86.fullStateWorldBrk lo hi s0` into initial architectural, `brkOwn`, `brkUnmapped`, `physMemOwn`, lower `memPool`, `StackBelow`, and `ExecveStackLayout` ownership. -/
theorem loadState_world_init_brk {lo hi : Nat}
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    (hvalid : ProcessInputs.Valid inputs) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : loadState img inputs cpu = .ok s0) :
    X86.fullStateWorldBrk lo hi s0 ⊢
      |==> (X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
            X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
            X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
            X86.fsOwn .full (initFsState inputs).entries ∗
            X86.brkOwn img.brkStart img.brkStart ∗ X86.brkUnmapped lo hi ∗
            X86.physMemOwn inputs.init.physMemAvail ∗
            X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
            StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
            ExecveStackLayout (s0.regs.get .rsp) inputs img.phdrVaddr img.phent img.phnum img.entry) := by
  obtain ⟨hwf, _, _, hrsp, hregs, hfs, hgs, hfsState, htrace, _, _, _, hmem⟩ :=
    loadState_state_props hvalid hbrk hload
  obtain ⟨hbrks, hbrke, hpm, _, _⟩ := loadState_vm_props hvalid hbrk hload
  let Wpre : X86.SepProp :=
    X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗ X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
    X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
    X86.fsOwn .full (initFsState inputs).entries ∗
    X86.brkOwn img.brkStart img.brkStart ∗ X86.brkUnmapped lo hi ∗
    X86.physMemOwn inputs.init.physMemAvail ∗
    X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN))
  have hworld : X86.fullStateWorldBrk lo hi s0 =
      (X86.emp ∗ (Wpre ∗ X86.memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)))) := by
    rw [X86.fullStateWorldBrk_eq, X86.fullStateWorld_eq, hregs, hfs, hgs, hfsState, htrace,
      hbrks, hbrke, hpm, memPool_split_at_bound s0.mem STACK_BASE_MIN, X86.emp_sepConj]
    dsimp only [Wpre]; ac_rfl
  have hcore := loadState_world_init_core x86WorldOps (FullWorld := X86.fullStateWorldBrk lo hi s0)
    (Extra := X86.emp) (Wpre := Wpre) x86_platformBytes_le x86_taskSize_lt hvalid hwf hbrk hrsp hmem hworld
  refine X86.Entails.trans hcore (X86.bupd_mono (X86.Entails.of_eq ?_))
  change (Wpre ∗ (StackBelow _ _ ∗ ExecveStackLayout _ _ _ _ _ _)) = _
  dsimp only [Wpre]; ac_rfl

/-! ## 5. Whole-Binary Adequacy (`elfInit_sound`, `ElfRunsTo`) -/

/-- Specialize universally quantified `X86.Process.ElfRunsTo` to a specific CPU feature profile
    `cpu` as `AsmCore.Process.ElfRunsTo (x86MachineFor cpu)`. -/
theorem ElfRunsTo.toMachine {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List X86.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (h : ElfRunsTo elfBytes pre post oom prog tracePost cpuPre)
    {cpu : CpuProfile} (hcpu : cpuPre cpu) :
    AsmCore.Process.ElfRunsTo (x86MachineFor cpu) elfBytes pre post oom prog tracePost := by
  rcases h with ⟨img, hparse, hall⟩
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hs0, hrun⟩ := hall cpu hcpu inputs hpre
  exact ⟨MtState.ofSingle s0, by simp [x86MachineFor, hs0, Except.map], hrun⟩

/-- Specialize universally quantified `X86.Process.ElfRunsTo` (under `CpuProfile.Valid`) to the
    baseline `x86Machine` (`CpuProfile.baseline`). -/
theorem ElfRunsTo.toBaseline {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List X86.Effect → Prop}
    (h : ElfRunsTo elfBytes pre post oom prog tracePost) :
    AsmCore.Process.ElfRunsTo x86Machine elfBytes pre post oom prog tracePost :=
  h.toMachine (by decide)

private theorem loadState_adequacy_setup {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : X86.State}
    (hv : ProcessInputs.Valid inputs) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hs0 : loadState img inputs cpu = .ok s0) :
    s0.status = .Running ∧ s0.rip = img.entry ∧
    (∀ a : BitVec 64, (s0.mem.perm a).mapped = true → a.toNat < X86_USER_VA_LIMIT.toNat) ∧
    ((s0.os.sigPending &&& ~~~s0.os.sigMask) = 0#64 ∧
      (s0.os.sigPending &&& ~~~AsmCore.SIGABRT_MASK) = 0#64 ∧ s0.os.rlimits = {}) ∧
    s0.os.fs = initFsState inputs := by
  obtain ⟨_, hrun, hrip, _, _, _, _, hfsState, _, hsm, hsp, hrlim, _⟩ := loadState_state_props hv hbrk hs0
  refine ⟨hrun, hrip, loadState_userVaMapped hv hbrk hs0, ?_, hfsState⟩
  rw [hsm, hsp, hrlim]; exact ⟨by decide, by decide, rfl⟩
private theorem reaches_false_to_execAt {cfg : X86.RunCfg} {pc : BitVec 64} {P : X86.SepProp}
    (hreach : X86.Reaches cfg pc P (fun _ => ⌜False⌝)) : P ⊢ X86.ExecAt cfg pc := by
  have hr := (X86.Reaches.iff_execAt).mp hreach
  have hfalse : X86.emp ⊢ (∀ₛ pc', ⌜False⌝ -∗ X86.ExecAt cfg pc') :=
    X86.sepForall_intro fun _ =>
      X86.sepImp_intro (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.false_elim _))
  exact X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_emp _).symm)
    (X86.Entails.trans (X86.sepConj_mono_right _ hfalse) hr)
/-- Whole-binary adequacy from `X86.fullStateWorld s0 ⊢ X86.ExecAt ... img.entry`. -/
theorem elfRunsTo_of_loadState_execAt {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hexec : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      X86.fullStateWorld s0 ⊢
        X86.ExecAt ⟨prog, post inputs, fun s => oom inputs (MtState.ofSingle s), fun _ => False⟩ img.entry)
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (parseElf_props hparse).1 hbrk hv cpu
  obtain ⟨hrun, hrip, hva, hsig, hfs⟩ := loadState_adequacy_setup hv hbrk hs0
  refine ⟨s0, hs0, processRunsTo_of_singleThread hNoExt hMode (hOom inputs)
    (X86.execAt_adequacy_fullStateWorld hrun hva hsig (by rw [hfs]; rfl) ?_
      (by rw [hfs]; rfl) (by rw [hfs]; rfl) (by rw [hfs]; rfl) (by rw [hfs]; rfl) (by rw [hfs]; rfl)
      (by rw [hfs]; exact AtomSep.initFsState_cwd_core inputs) (by rw [hfs]; exact AtomSep.initFsState_umask_core inputs)
      (by rw [hfs]; exact X86.fsOfdValid_initFsState inputs))⟩
  rw [hrip]; exact hexec inputs s0 hpre hs0
/-- Whole-binary adequacy from `X86.Reaches ... img.entry (X86.fullStateWorld s0) (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hreach : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      X86.Reaches ⟨prog, post inputs, fun s => oom inputs (MtState.ofSingle s), fun _ => False⟩ img.entry
        (X86.fullStateWorld s0) (fun _ => ⌜False⌝))
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt hparse hbrk hvalid (fun inputs s0 hpre hs0 =>
    reaches_false_to_execAt (hreach inputs s0 hpre hs0)) hNoExt hMode hOom
/-- Whole-binary adequacy from `X86.fullStateWorldAt g s0 ⊢ X86.ExecAt ... img.entry`. -/
theorem elfRunsTo_of_loadState_execAt_at (g : AtomSep.VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hexec : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      X86.fullStateWorldAt g s0 ⊢
        X86.ExecAt ⟨prog, post inputs, fun s => oom inputs (MtState.ofSingle s), fun _ => False⟩ img.entry)
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (parseElf_props hparse).1 hbrk hv cpu
  obtain ⟨hrun, hrip, hva, hsig, hfs⟩ := loadState_adequacy_setup hv hbrk hs0
  refine ⟨s0, hs0, processRunsTo_of_singleThread hNoExt hMode (hOom inputs)
    (X86.execAt_adequacy_fullStateWorldAt g hrun hva hsig (by rw [hfs]; rfl) ?_
      (by rw [hfs]; rfl) (by rw [hfs]; rfl) (by rw [hfs]; rfl) (by rw [hfs]; rfl) (by rw [hfs]; rfl)
      (by rw [hfs]; exact AtomSep.initFsState_cwd_core inputs) (by rw [hfs]; exact AtomSep.initFsState_umask_core inputs)
      (by rw [hfs]; exact X86.fsOfdValid_initFsState inputs))⟩
  rw [hrip]; exact hexec inputs s0 hpre hs0
/-- Whole-binary adequacy from `X86.Reaches ... img.entry (X86.fullStateWorldAt g s0) (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_at (g : AtomSep.VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hreach : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      X86.Reaches ⟨prog, post inputs, fun s => oom inputs (MtState.ofSingle s), fun _ => False⟩ img.entry
        (X86.fullStateWorldAt g s0) (fun _ => ⌜False⌝))
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_at g hparse hbrk hvalid (fun inputs s0 hpre hs0 =>
    reaches_false_to_execAt (hreach inputs s0 hpre hs0)) hNoExt hMode hOom
/-- Whole-binary adequacy from `X86.fullStateWorldBrk (AsmCore.pageAlignUp img.brkStart.toNat) STACK_BASE_MIN s0 ⊢ X86.ExecAt ... img.entry`. -/
theorem elfRunsTo_of_loadState_execAt_brk {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hexec : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      X86.fullStateWorldBrk (AsmCore.pageAlignUp img.brkStart.toNat) STACK_BASE_MIN s0 ⊢
        X86.ExecAt ⟨prog, post inputs, fun s => oom inputs (MtState.ofSingle s), fun _ => False⟩ img.entry)
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu _ inputs hpre => ?_⟩
  have hv := hvalid inputs hpre
  obtain ⟨s0, hs0⟩ := loadState_ok_of_valid (parseElf_props hparse).1 hbrk hv cpu
  obtain ⟨hrun, hrip, hva, hsig, hfs⟩ := loadState_adequacy_setup hv hbrk hs0
  have hlo : AsmCore.pageAlignUp img.brkStart.toNat ≤ STACK_BASE_MIN :=
    Nat.le_trans (AtomSep.pageAlignUp_mono hbrk) (Nat.le_of_eq (AtomSep.pageAlignUp_eq_self (by decide)))
  refine ⟨s0, hs0, processRunsTo_of_singleThread hNoExt hMode (hOom inputs)
    (X86.execAt_adequacy_fullStateWorldBrk hrun hva hsig (by rw [hfs]; rfl) hlo (by decide)
      (fun a h1 h2 => loadState_unmapped_brk_gap hv hbrk hs0 a (Nat.le_trans (AtomSep.le_pageAlignUp _) h1) h2) ?_
      (by rw [hfs]; rfl) (by rw [hfs]; rfl) (by rw [hfs]; rfl) (by rw [hfs]; rfl) (by rw [hfs]; rfl)
      (by rw [hfs]; exact AtomSep.initFsState_cwd_core inputs) (by rw [hfs]; exact AtomSep.initFsState_umask_core inputs)
      (by rw [hfs]; exact X86.fsOfdValid_initFsState inputs))⟩
  rw [hrip]; exact hexec inputs s0 hpre hs0
/-- Whole-binary adequacy from `X86.Reaches ... img.entry (X86.fullStateWorldBrk (AsmCore.pageAlignUp img.brkStart.toNat) STACK_BASE_MIN s0) (fun _ => ⌜False⌝)`. -/
theorem elfRunsTo_of_loadState_reaches_brk {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img) (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hreach : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      X86.Reaches ⟨prog, post inputs, fun s => oom inputs (MtState.ofSingle s), fun _ => False⟩ img.entry
        (X86.fullStateWorldBrk (AsmCore.pageAlignUp img.brkStart.toNat) STACK_BASE_MIN s0) (fun _ => ⌜False⌝))
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_execAt_brk hparse hbrk hvalid (fun inputs s0 hpre hs0 =>
    reaches_false_to_execAt (hreach inputs s0 hpre hs0)) hNoExt hMode hOom
/-- End-to-end initial-state separation-logic soundness theorem: prove `X86.Reaches` from the carved initial x86-64 registers, `fsBase`/`gsBase`, stdio/FS, lower `memPool`, stack, and `ExecveStackLayout` to establish whole-binary `X86.Process.ElfRunsTo`. -/
theorem elfInit_sound {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hreach : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      X86.Reaches ⟨prog, post inputs, fun s => oom inputs (MtState.ofSingle s), fun _ => False⟩ img.entry
        (X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
         X86.fsBaseOwn 0#64 ∗
         X86.gsBaseOwn 0#64 ∗
         X86.stdinOwn inputs.stdin ∗
         X86.stdoutOwn [] ∗
         X86.stderrOwn [] ∗
         X86.fsOwn .full (initFsState inputs).entries ∗
         X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
         StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
         ExecveStackLayout (s0.regs.get .rsp) inputs img.phdrVaddr img.phent img.phnum img.entry)
        (fun _ => ⌜False⌝))
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_reaches hparse hbrk hvalid (fun inputs s0 hpre hs0 =>
    X86.Reaches.bupd_left (loadState_world_init (hvalid inputs hpre) hbrk hs0)
      (hreach inputs s0 hpre hs0)) hNoExt hMode hOom
/-- Whole-binary `ElfCorrect` adequacy from `X86.Reaches`. -/
theorem elfCorrect_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {prog : X86.Program} {minPhysMem : ProcessInputs → Nat}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hreach : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      loadState img inputs cpu = .ok s0 →
      X86.Reaches ⟨prog, fun out => out.exitCode = 0#64 ∧ out.signal = none ∧ post inputs out,
        fun _ => False, fun _ => False⟩ img.entry
        (X86.fullStateWorld s0) (fun _ => ⌜False⌝))
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl) :
    ElfCorrect elfBytes pre post prog minPhysMem cpuPre :=
  elfRunsTo_of_loadState_reaches hparse hbrk (fun inputs h => hvalid inputs h.2)
    (fun inputs s0 h hs0 => hreach inputs s0 h.2 h.1 hs0) hNoExt hMode (fun _ _ _ _ h => h)
/-- Whole-binary `ElfSafe` adequacy from `X86.Reaches`. -/
theorem elfSafe_of_loadState_reaches {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {prog : X86.Program} {minPhysMem : ProcessInputs → Nat}
    {cpuPre : CpuProfile → Prop}
    (hparse : parseElf elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hreach : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → minPhysMem inputs ≤ inputs.init.physMemAvail →
      loadState img inputs cpu = .ok s0 →
      X86.Reaches ⟨prog, fun out => out.exitCode = 0#64 ∧ out.signal = none,
        fun _ => False, fun _ => False⟩ img.entry
        (X86.fullStateWorld s0) (fun _ => ⌜False⌝))
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl) :
    ElfSafe elfBytes pre prog minPhysMem cpuPre :=
  elfCorrect_of_loadState_reaches hparse hbrk hvalid (fun inputs s0 hpre hmem hs0 =>
    X86.Reaches.conseq X86.Entails.rfl (fun _ => X86.Entails.rfl) (by
      simpa only [and_true] using hreach inputs s0 hpre hmem hs0)) hNoExt hMode

end X86.Process

end
