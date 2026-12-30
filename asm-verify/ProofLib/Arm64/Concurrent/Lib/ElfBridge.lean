/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.MtAdequacyUnified
public import ProofLib.Arm64.Object.ElfSlice
public import ProofLib.Arm64.Concurrent.Lib.Steps
public import ProofLib.Arm64.Concurrent.Lib.SpscRing
import ProofLib.Arm64.Concurrent.Lib.SyscallSteps
import ProofLib.Arm64.Core.Model
import ProofLib.Core.Process.ElfInitCore
import Iris.BI.DerivedLaws

/-!
# Whole-Binary ELF Bridge for Unified Iris Concurrency (`ProofLib.Arm64.Concurrent.Lib.ElfBridge`)

- **Layer / Role**: Untrusted AArch64 concurrency library (`Role::Proof`, 0 TCB).
- **Purpose**: Bridges real compiled multi-threaded static ELF64 binaries (`ElfImage.parse` +
  `ElfImage.loadState`) directly into `ProofLib.Core.MtAdequacyUnified` and
  `ProofLib.Arm64.Concurrent.Lib`:
  1. **Erased-trace + Slot-13 ELF adequacy**: `mt_wp_adequacy_elfPartialRunsTo_erased_excl` and
     one-shot `mt_elf_partial_adequacy_loadState{,_at}{,_cpu}`, automatically discharging
     `loadState` existence, `s0.status = .Running`, `UserVaMapped`, `SigStateInvCore`,
     `MtMachineRelProp`, `MtTpidrDiscardOnly`, `MtDitRel`, `MtExclMonUnknownOnly`, and
     `MtHwMonRel` (with `*_cpu` also exposing `cpuPre cpu`, `cpu.AuxvConsistent`, and persistent
     `mtCpuProfileOwn cpu` at process entry).
  2. **Initial world extraction**: `elfInitMachineRegs`, `elfLoadState_cpu`,
     `elfLoadState_state_props`, `fullStateFragAtConc_extract`,
     `loadState_fullStateFragAtConc_extract`, `fullStateFragAtConc_extract_with_stdin`, and
     `loadState_fullStateFragAtConc_extract_with_stdin` unpacking
     `ownMtFrag (atTid mainTid (fullStateFragAtConc g s0))` into initial registers, `tpidr`,
     signal/stdio/fs resources (optionally retaining `fragStdin`), and the full memory pool
     `mtMemPoolFrag s0.mem (fun _ => true)`.
  3. **Byte-range ownership & word splitting/joining**: `ptsToBytes` (with `Timeless`,
     `Persistent` at `.discard`, append/split/replicate helpers), little-endian conversions
     to/from `ptsTo32` and `ptsTo64`, and `ptsToBytes`-typed `SYS_read` (`stdin`) wrappers
     `wpModeStop_read_stdin_ptsToBytes` / `wpStop_read_stdin_ptsToBytes`.
  4. **ELF `PT_LOAD` / `CodeAtom` / `.bss` carving**: `mtMemPool_split_at_bound`,
     `mtMemPool_carve`, `mtMemPool_carve_range_after`, `mtMemPool_carve_below`,
     `mtMemPool_carve_ranges`, `mtMemPool_of_phdrMapsFileSlice_{rx,rw,ro}`,
     `mtMemPool_of_checkPhdrBssDataAtom`, `mtMemPool_of_checkPhdrSliceCodeAtom`,
     `bytesToWords32`, `codeWords_of_fragCodeAt`, `mtOwnCodeWords_of_codeAtom`, and
     `mtOwnCodeWords_of_checkPhdrSliceCodeAtom`.
  5. **Main & worker stack helpers**: `loadState_mainStack_ptsToBytes`, `workerStack_split`,
     and `workerStack_split_4096`.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Concurrent.Lib

open _root_.Arm64 _root_.Arm64.Process AsmCore AsmCore.Process
open AtomSep AtomSep.MtIris AtomSep.ObjLink
open Iris Iris.BI

/-! ## 0. Private BI & `ElfInitCore` Helpers -/

private theorem uPred_eq_of_equiv {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P ⊣⊢ Q) : P = Q := by
  cases P; cases Q
  congr 1
  funext n x
  exact propext ⟨h.mp n x, h.mpr n x⟩

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Associative (BIBase.sep (PROP := MtIPropFor Extra)) where
  assoc _ _ _ := uPred_eq_of_equiv sep_assoc

local instance {Extra : Nat → Iris.GFunctor} :
    Std.Commutative (BIBase.sep (PROP := MtIPropFor Extra)) where
  comm _ _ := uPred_eq_of_equiv sep_comm

private theorem entails_of_eq {Extra : Nat → Iris.GFunctor} {P Q : MtIPropFor Extra}
    (h : P = Q) : P ⊢ Q := by
  rw [h]

private theorem arm64_platformBytes_le : arm64ElfCfg.platformBytes.length ≤ 8 := by decide

private theorem rlimits_eq_default_of_valid_local {inputs : ProcessInputs} (hv : inputs.Valid) :
    inputs.init.rlimits = {} := by
  obtain ⟨hr1, hr2, hr3⟩ := hv.2.1.2.2.1
  cases h : inputs.init.rlimits with
  | mk a d f =>
    simp only [h] at hr1 hr2 hr3
    subst hr1; subst hr2; subst hr3; rfl

private theorem except_ite_err_ok {α : Type} {c : Bool} {msg : String} {k : Except String α} {x : α}
    (h : (if c = true then Except.error msg else k) = Except.ok x) :
    c = false ∧ k = Except.ok x := by
  cases c with
  | true => simp at h
  | false => exact ⟨rfl, h⟩

private theorem except_bind_ok {α β : Type} {m : Except String α} {f : α → Except String β} {y : β}
    (h : (m >>= f) = Except.ok y) :
    ∃ x, m = Except.ok x ∧ f x = Except.ok y := by
  cases m with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok x => exact ⟨x, rfl, h⟩

private theorem buildInitialStack_eq_ok_local {img : ElfImage} {inputs : ProcessInputs}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ ElfInitCore.execveStackBaseNat inputs) :
    buildInitialStack img inputs =
      .ok (ElfInitCore.execveInitialSpFor arm64ElfCfg inputs,
        { start := ElfInitCore.execveInitialSpFor arm64ElfCfg inputs
          perm  := Perm.rw
          bytes := ElfInitCore.execveFrameBytesFor arm64ElfCfg inputs
            img.phdrVaddr img.phent img.phnum img.entry }) :=
  ElfInitCore.buildInitialStackFor_eq_ok arm64_platformBytes_le hvalid hbrk

private theorem loadState_mem_eq_baseline {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : Arm64.State}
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

private theorem loadState_with_cpu {img : ElfImage} {inputs : ProcessInputs} {s0 : Arm64.State}
    (hload : img.loadState inputs = .ok s0) (cpu : CpuProfile) :
    let s0' : Arm64.State := { s0 with cpu := cpu, sve := SveState.ofVlLen cpu.sveVl.toVlLen }
    img.loadState inputs cpu = .ok s0' ∧
    ∀ g, fullStateFragAtConc g s0' = fullStateFragAtConc g s0 := by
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
  exact ⟨rfl, fun _ => rfl⟩

private theorem loadState_unpack_local {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : Arm64.State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    let stackRegion : Snapshot.Region :=
      { start := ElfInitCore.execveInitialSpFor arm64ElfCfg inputs
        perm  := Perm.rw
        bytes := ElfInitCore.execveFrameBytesFor arm64ElfCfg inputs
          img.phdrVaddr img.phent img.phnum img.entry }
    img.WellFormed = true ∧
    s0.status = .Running ∧
    s0.pc = img.entry ∧
    s0.sp = ElfInitCore.execveInitialSpFor arm64ElfCfg inputs ∧
    MachineRegs.ofState s0 = { sp := s0.sp } ∧
    s0.tpidrEl0 = 0#64 ∧
    s0.fs = initFsState inputs ∧
    s0.sigAltStack = {} ∧
    s0.sigMask = 0#64 ∧
    s0.sigPending = 0#64 ∧
    s0.trace = [] ∧
    s0.mem = (⟨Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : Memory).mapZero
      (ElfInitCore.execveStackBase inputs) inputs.init.stackSize := by
  have hb := ElfInitCore.execve_nat_bounds_for arm64_platformBytes_le hvalid
  have hbld_ok := buildInitialStack_eq_ok_local (img := img) hvalid (by omega)
  have hrlim := rlimits_eq_default_of_valid_local hvalid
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
  have hwf : img.WellFormed = true := by cases h : img.WellFormed <;> simp_all
  have hmask : inputs.init.initSigMask &&& ~~~0x40100#64 = 0#64 := by
    rw [hvalid.2.1.2.2.2]; rfl
  exact ⟨hwf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmask, rfl, rfl, rfl⟩

/-! ## 1. ELF Load Non-Vacuity & Adequacy (`ElfPartialRunsTo`) -/

public section

/-- Initial architectural register bank after `ELF_PLAT_INIT`: `sp` set, all GPRs/SIMD/flags zero.
    Definitionally equal to `AtomSep.Process.initMachineRegs sp`. -/
abbrev elfInitMachineRegs (sp : BitVec 64) : MachineRegs :=
  { sp := sp }

/-- Non-vacuity of `ElfImage.loadState`: for any `WellFormed` image with
    `img.brkStart.toNat ≤ STACK_BASE_MIN`, any `inputs.Valid`, and any CPU profile `cpu`,
    `img.loadState inputs cpu` succeeds. -/
theorem elfLoadState_ok_of_valid {img : ElfImage} {inputs : ProcessInputs}
    (hwf : img.WellFormed = true)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (cpu : CpuProfile := .baseline) :
    ∃ s0, img.loadState inputs cpu = .ok s0 := by
  have hbase_ge : STACK_BASE_MIN ≤ ElfInitCore.execveStackBaseNat inputs :=
    hvalid.2.1.2.1.base_floor
  have hbld := buildInitialStack_eq_ok_local (img := img) hvalid (Nat.le_trans hbrk hbase_ge)
  have hrlim := rlimits_eq_default_of_valid_local hvalid
  rcases hvalid with ⟨_, _, hfs⟩
  have hdirs : inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) = false := by
    rw [List.any_eq_false]
    intro d hd
    simp [ElfInitCore.inputPathValid_no_slash_dotdot (hfs.paths.1 d hd)]
  have hfiles : inputs.files.any (fun (p, bs) =>
      hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = false := by
    rw [List.any_eq_false]
    intro f hf
    have hp := ElfInitCore.inputPathValid_no_slash_dotdot (hfs.paths.2 f hf)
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

/-- Initial CPU hardware profile installed by `img.loadState inputs cpu = .ok s0`. -/
theorem elfLoadState_cpu {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : Arm64.State}
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.cpu = cpu :=
  loadState_cpu hload

/-- Core initial-state projections from `img.loadState inputs cpu = .ok s0` under `inputs.Valid`
    and `img.brkStart.toNat ≤ STACK_BASE_MIN`. -/
theorem elfLoadState_state_props {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : Arm64.State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    img.WellFormed = true ∧
    s0.status = .Running ∧
    s0.pc = img.entry ∧
    s0.sp.toNat % 16 = 0 ∧
    0x10000 ≤ s0.sp.toNat - (inputs.init.stackTop.toNat - inputs.init.stackSize) ∧
    MachineRegs.ofState s0 = elfInitMachineRegs s0.sp ∧
    s0.tpidrEl0 = 0#64 ∧
    s0.fs = initFsState inputs ∧
    s0.sigAltStack = {} ∧
    s0.sigMask = 0#64 ∧
    s0.sigPending = 0#64 ∧
    s0.trace = [] := by
  obtain ⟨hwf, hrun, hpc, hsp, hregs, htp, hfs, hsas, hsm, hspnd, htr, _⟩ :=
    loadState_unpack_local hvalid hbrk hload
  have hal : s0.sp.toNat % 16 = 0 :=
    hsp ▸ ElfInitCore.execveInitialSp_aligned16_for arm64_platformBytes_le hvalid
  have hcap : 0x10000 ≤ s0.sp.toNat - (inputs.init.stackTop.toNat - inputs.init.stackSize) := by
    rw [hsp]
    exact ElfInitCore.execveStackCap_ge_0x10000_for arm64_platformBytes_le hvalid
  exact ⟨hwf, hrun, hpc, hal, hcap, hregs, htp, hfs, hsas, hsm, hspnd, htr⟩

/-- **Erased-trace + Slot-13 `exclMonAt` `wpGen` → `ElfPartialRunsTo` adequacy**.
    Exact ELF-level counterpart of `mt_wp_adequacy_processPartialRunsTo_erased_excl`. -/
theorem mt_wp_adequacy_elfPartialRunsTo_erased_excl {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {prog : Arm64.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Arm64.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hrun : ∀ cpu, cpuPre cpu → ∀ inputs, pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      ∃ (s0 : Arm64.State) (f0 : MtMachineFrag),
        img.loadState inputs cpu = .ok s0 ∧
        s0.status = .Running ∧
        UserVaMapped s0.mem ∧
        SigStateInvCore s0.os ∧
        MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧
        MtTpidrDiscardOnly f0 ∧
        MtDitRel (GhostMtState.ofSingle s0) f0 ∧
        MtExclMonUnknownOnly f0 ∧
        MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 ∧
        (iprop(singleThread (.own 1) ∗ ownMtFrag f0 ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
          |={⊤,⊤}=> wpGen (Extra := Extra) prog
            (fun ms term tr => match term with
              | .exited out => post inputs out ∧ tracePost inputs out tr
              | .oom _ => oom inputs ms) mainTid ⊤ s0.pc)) :
    Arm64.Process.ElfPartialRunsTo elfBytes pre post oom prog tracePost (cpuPre := cpuPre) := by
  refine ⟨img, hparse, fun cpu hcpu inputs hpre hauxv => ?_⟩
  obtain ⟨s0, f0, hload, hst, hva, hsig, hrel, hdisc, hdit, hmon, hhw, hwp⟩ :=
    hrun cpu hcpu inputs hpre hauxv
  exact ⟨s0, hload,
    mt_wp_adequacy_processPartialRunsTo_erased_excl hst hva hsig hrel hdisc hdit hwp hmon
      (hhw := hhw)⟩

/-- Automatic discharge of all `MtAdequacyUnified` machine-relation obligations for
    `atTid mainTid (fullStateFragAtConc g s0)` loaded via `img.loadState inputs cpu = .ok s0`. -/
theorem fullStateFragAtConc_loadState_obligations (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs cpu = .ok s0) :
    s0.status = .Running ∧
    s0.pc = img.entry ∧
    UserVaMapped s0.mem ∧
    SigStateInvCore s0.os ∧
    MtMachineRelProp (GhostMtState.ofSingle s0) (atTid mainTid (fullStateFragAtConc g s0)) ∧
    MtTpidrDiscardOnly (atTid mainTid (fullStateFragAtConc g s0)) ∧
    MtDitRel (GhostMtState.ofSingle s0) (atTid mainTid (fullStateFragAtConc g s0)) ∧
    MtExclMonUnknownOnly (atTid mainTid (fullStateFragAtConc g s0)) ∧
    MtHwMonRel .conc (GhostMtState.ofSingle s0) (atTid mainTid (fullStateFragAtConc g s0)) := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  have htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT := hvalid.2.1.2.1.top_aligned.2
  have hrlim : inputs.init.rlimits = {} := rlimits_eq_default_of_valid_local hvalid
  have hva : UserVaMapped s0.mem := loadState_userVaMapped htop hload
  have hsig : SigStateInvCore s0.os := loadState_sigStateInv hrlim hload
  have hrel0 : MachineRelProp s0 (fullStateFragAtConc g s0) := by
    refine machineRelProp_fullStateFragAtConc g ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun a _ => by rw [loadState_icache hload]; exact Nat.le_refl 5)
      (by rw [hfs]; exact fsOfdInv_initFsState inputs)
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; exact initFsState_cwd inputs
    · rw [hfs]; exact initFsState_umask inputs
  have hmon0 : ExclMonUnknownOnly (fullStateFragAtConc g s0).exclMon := by
    dsimp only [fullStateFragAtConc]
    rw [fullStateFragAtCore_eq_struct]
    exact exclMonUnknownOnly_unknown
  have hhw0 : (fullStateFragAtConc g s0).hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := none } := by
    dsimp only [fullStateFragAtConc]
    rw [fullStateFragAtCore_eq_struct]
    rfl
  have hrel : MtMachineRelProp (GhostMtState.ofSingle s0) (atTid mainTid (fullStateFragAtConc g s0)) := by
    rw [mtMachineRelProp_ofSingle_iff]
    exact ⟨hrel0, exclMonUnknownOnly_valid hmon0, by rw [hhw0]; exact ⟨trivial, trivial, trivial, trivial⟩⟩
  have hdisc : MtTpidrDiscardOnly (atTid mainTid (fullStateFragAtConc g s0)) := by
    rw [mtTpidrDiscardOnly_atTid_iff]; rfl
  have hdit : MtDitRel (GhostMtState.ofSingle s0) (atTid mainTid (fullStateFragAtConc g s0)) :=
    mtDitRel_atTid (GhostMtState.ofSingle s0) mainTid (fullStateFragAtConc g s0)
  have hmon : MtExclMonUnknownOnly (atTid mainTid (fullStateFragAtConc g s0)) := by
    rw [mtExclMonUnknownOnly_atTid_iff]
    exact hmon0
  have hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0) (atTid mainTid (fullStateFragAtConc g s0)) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw0]; trivial
    · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
    · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
    · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
    · intro ag hag; simp [atTid, hhw0] at hag
    · intro ag hag; simp [atTid, hhw0] at hag
    · intro ag hag; simp [atTid, hhw0] at hag
  exact ⟨hrun, hpc, hva, hsig, hrel, hdisc, hdit, hmon, hhw⟩

/-- Automatic discharge of all `MtAdequacyUnified` machine-relation obligations for
    `atTid mainTid (fullStateFragAtConc g s0 • AtomSep.fragCpuProfile s0.cpu)` loaded via
    `img.loadState inputs cpu = .ok s0`, minting persistent `mtCpuProfileOwn s0.cpu` at entry. -/
theorem fullStateFragAtConc_cpu_loadState_obligations (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs cpu = .ok s0) :
    let f0 := atTid mainTid (fullStateFragAtConc g s0 • AtomSep.fragCpuProfile s0.cpu)
    s0.status = .Running ∧
    s0.pc = img.entry ∧
    UserVaMapped s0.mem ∧
    SigStateInvCore s0.os ∧
    MtMachineRelProp (GhostMtState.ofSingle s0) f0 ∧
    MtTpidrDiscardOnly f0 ∧
    MtDitRel (GhostMtState.ofSingle s0) f0 ∧
    MtExclMonUnknownOnly f0 ∧
    MtHwMonRel .conc (GhostMtState.ofSingle s0) f0 := by
  obtain ⟨hrun, hpc, hva, hsig, hrel_base, hdisc_base, _, hmon_base, _⟩ :=
    fullStateFragAtConc_loadState_obligations g hvalid hload
  have hbase_parts := (mtMachineRelProp_ofSingle_iff s0 (fullStateFragAtConc g s0)).mp hrel_base
  have hrel0_base : MachineRelProp s0 (fullStateFragAtConc g s0) := hbase_parts.1
  have hmon0 : ExclMonUnknownOnly (fullStateFragAtConc g s0).exclMon :=
    (mtExclMonUnknownOnly_atTid_iff mainTid _).mp hmon_base
  have hhw0 : (fullStateFragAtConc g s0).hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := none } := by
    dsimp only [fullStateFragAtConc]
    rw [fullStateFragAtCore_eq_struct]
    rfl
  have hcpu_hw : (AtomSep.fragCpuProfile s0.cpu).hwMon =
      { exclMonAddr := none, zvaGranule := none, cacheLine := none,
        cpuBits := some (toAgree ⟨cpuProfileToBits s0.cpu⟩) } := rfl
  have hhw_op : (fullStateFragAtConc g s0 • AtomSep.fragCpuProfile s0.cpu).hwMon =
      { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
        cpuBits := some (toAgree ⟨cpuProfileToBits s0.cpu⟩) } := by
    change (fullStateFragAtConc g s0).hwMon • (AtomSep.fragCpuProfile s0.cpu).hwMon = _
    rw [hhw0, hcpu_hw]
    rfl
  have hfrag_eq : fullStateFragAtConc g s0 • AtomSep.fragCpuProfile s0.cpu =
      { fullStateFragAtConc g s0 with
        hwMon := { exclMonAddr := some (.excl ⟨none⟩), zvaGranule := none, cacheLine := none,
                   cpuBits := some (toAgree ⟨cpuProfileToBits s0.cpu⟩) } } :=
    MachineFragCore.ext
      Iris.ORA.unit_right_id
      Iris.ORA.unit_right_id
      Iris.ORA.unit_right_id
      Iris.ORA.unit_right_id
      Iris.ORA.unit_right_id
      Iris.ORA.unit_right_id
      Iris.ORA.unit_right_id
      (funext fun _ => Iris.ORA.unit_right_id)
      hhw_op
  have hrel0 : MachineRelProp s0 (fullStateFragAtConc g s0 • AtomSep.fragCpuProfile s0.cpu) := by
    rw [hfrag_eq]
    exact hrel0_base
  have hrel : MtMachineRelProp (GhostMtState.ofSingle s0)
      (atTid mainTid (fullStateFragAtConc g s0 • AtomSep.fragCpuProfile s0.cpu)) := by
    rw [mtMachineRelProp_ofSingle_iff]
    refine ⟨hrel0, ?_, ?_⟩
    · rw [hfrag_eq]; exact exclMonUnknownOnly_valid hmon0
    · rw [hhw_op]; exact ⟨trivial, trivial, trivial, fun _ => by simp [Agree.Raw.validN, Agree.Raw.toAgree]⟩
  have hdisc : MtTpidrDiscardOnly
      (atTid mainTid (fullStateFragAtConc g s0 • AtomSep.fragCpuProfile s0.cpu)) := by
    rw [mtTpidrDiscardOnly_atTid_iff, hfrag_eq]
    exact (mtTpidrDiscardOnly_atTid_iff mainTid _).mp hdisc_base
  have hdit : MtDitRel (GhostMtState.ofSingle s0)
      (atTid mainTid (fullStateFragAtConc g s0 • AtomSep.fragCpuProfile s0.cpu)) :=
    mtDitRel_atTid (GhostMtState.ofSingle s0) mainTid _
  have hmon : MtExclMonUnknownOnly
      (atTid mainTid (fullStateFragAtConc g s0 • AtomSep.fragCpuProfile s0.cpu)) := by
    rw [mtExclMonUnknownOnly_atTid_iff, hfrag_eq]
    exact hmon0
  have hhw : MtHwMonRel .conc (GhostMtState.ofSingle s0)
      (atTid mainTid (fullStateFragAtConc g s0 • AtomSep.fragCpuProfile s0.cpu)) := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [mtExclMonAddrUnknownOnly_atTid_iff, hhw_op]; trivial
    · intro t _ _; dsimp only [atTid, toThreadCpu]; split <;> trivial
    · intro t; dsimp only [atTid, toThreadCpu]; split <;> trivial
    · intro t ⟨_, hc⟩; dsimp only [atTid, toThreadCpu] at hc; split at hc <;> cases hc
    · intro ag hag; simp [atTid, hhw_op] at hag
    · intro ag hag; simp [atTid, hhw_op] at hag
    · intro ag hag; simp [atTid, hhw_op] at hag; exact hag.symm
  exact ⟨hrun, hpc, hva, hsig, hrel, hdisc, hdit, hmon, hhw⟩

/-- General parameterized one-shot `ElfPartialRunsTo` adequacy for a real compiled static ELF
    loaded via `ElfImage.loadState` at VA granularity `g`, exposing `cpuPre cpu`,
    `cpu.AuxvConsistent inputs.init.auxv`, and persistent `mtCpuProfileOwn cpu` at process entry
    (allowing callers to mint `mtCpuLse` or other CPU-feature assertions). -/
theorem mt_elf_partial_adequacy_loadState_at_cpu {Extra : Nat → Iris.GFunctor}
    (g : VaGranularity)
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {prog : Arm64.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Arm64.Effect → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hwp : ∀ cpu inputs s0, cpuPre cpu → pre inputs → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fullStateFragAtConc g s0)) ∗
            mtCpuProfileOwn (Extra := Extra) cpu ∗
            singleThread (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
        |={⊤,⊤}=> wpStop prog
          (termStop (fun ms term tr => match term with
            | .exited out => post inputs out ∧ tracePost inputs out tr
            | .oom _ => oom inputs ms)) mainTid ⊤ img.entry) :
    Arm64.Process.ElfPartialRunsTo elfBytes pre post oom prog tracePost (cpuPre := cpuPre) := by
  refine mt_wp_adequacy_elfPartialRunsTo_erased_excl (Extra := Extra) hparse
    fun cpu hcpu inputs hpre hauxv => ?_
  have hv := hvalid inputs hpre
  have hwf : img.WellFormed = true := (ElfInitCore.parseFor_props hparse).1
  obtain ⟨s0, hload⟩ := elfLoadState_ok_of_valid hwf hbrk hv cpu
  obtain ⟨hrun, hpc, hva, hsig, hrel, hdisc, hdit, hmon, hhw⟩ :=
    fullStateFragAtConc_cpu_loadState_obligations g hv hload
  have hcpu_eq : s0.cpu = cpu := loadState_cpu hload
  refine ⟨s0, atTid mainTid (fullStateFragAtConc g s0 • AtomSep.fragCpuProfile s0.cpu),
    hload, hrun, hva, hsig, hrel, hdisc, hdit, hmon, hhw, ?_⟩
  rw [wpGen_eq, hpc, atTid_op, ownMtFrag_op, hcpu_eq, ← mtCpuProfileOwn_eq]
  exact (entails_of_eq (by ac_rfl)).trans (hwp cpu inputs s0 hcpu hpre hauxv hload)

/-- One-shot `ElfPartialRunsTo` adequacy with explicit `cpuPre` and initial `mtCpuProfileOwn cpu`
    under `Program.pureMem`, `inputs.Valid`, and `oom := fun _ _ => False`. -/
theorem mt_elf_partial_adequacy_loadState_cpu {Extra : Nat → Iris.GFunctor}
    (cpuPre : CpuProfile → Prop)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {post : ProcessInputs → ProcessOutcome → Prop}
    (g : VaGranularity := .gib64)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hwp : ∀ cpu inputs s0, cpuPre cpu → inputs.Valid → cpu.AuxvConsistent inputs.init.auxv →
      img.loadState inputs cpu = .ok s0 →
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fullStateFragAtConc g s0)) ∗
            mtCpuProfileOwn (Extra := Extra) cpu ∗
            singleThread (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
        |={⊤,⊤}=> wpStop Program.pureMem
          (termStop (fun _ term _ => match term with
            | .exited out => post inputs out ∧ True
            | .oom _ => False)) mainTid ⊤ img.entry) :
    Arm64.Process.ElfPartialRunsTo elfBytes (fun i => i.Valid) post
      (oom := fun _ _ => False) Program.pureMem (cpuPre := cpuPre) :=
  mt_elf_partial_adequacy_loadState_at_cpu (Extra := Extra) g cpuPre hparse hbrk (fun _ hv => hv) hwp

/-- General parameterized one-shot `ElfPartialRunsTo` adequacy for a real compiled static ELF
    loaded via `ElfImage.loadState` at VA granularity `g`. Discharges `loadState` non-vacuity and
    all six machine-relation obligations automatically across every CPU profile satisfying
    `cpuPre` (default `CpuProfile.Valid`). -/
theorem mt_elf_partial_adequacy_loadState_at {Extra : Nat → Iris.GFunctor}
    (g : VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop}
    {prog : Arm64.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List Arm64.Effect → Prop}
    {cpuPre : CpuProfile → Prop}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → inputs.Valid)
    (hwp : ∀ inputs s0, pre inputs → img.loadState inputs = .ok s0 →
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fullStateFragAtConc g s0)) ∗
            singleThread (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
        |={⊤,⊤}=> wpStop prog
          (termStop (fun ms term tr => match term with
            | .exited out => post inputs out ∧ tracePost inputs out tr
            | .oom _ => oom inputs ms)) mainTid ⊤ img.entry) :
    Arm64.Process.ElfPartialRunsTo elfBytes pre post oom prog tracePost (cpuPre := cpuPre) := by
  refine mt_wp_adequacy_elfPartialRunsTo_erased_excl (Extra := Extra) hparse
    fun cpu _ inputs hpre _ => ?_
  have hv := hvalid inputs hpre
  have hwf : img.WellFormed = true := (ElfInitCore.parseFor_props hparse).1
  obtain ⟨s0_base, hload_base⟩ := elfLoadState_ok_of_valid hwf hbrk hv
  obtain ⟨hload, hfrag_eq⟩ := loadState_with_cpu hload_base cpu
  let s0 : Arm64.State := { s0_base with cpu := cpu, sve := SveState.ofVlLen cpu.sveVl.toVlLen }
  obtain ⟨hrun, hpc, hva, hsig, hrel, hdisc, hdit, hmon, hhw⟩ :=
    fullStateFragAtConc_loadState_obligations g hv hload
  refine ⟨s0, atTid mainTid (fullStateFragAtConc g s0), hload, hrun, hva, hsig, hrel, hdisc, hdit,
    hmon, hhw, ?_⟩
  rw [wpGen_eq, hpc, hfrag_eq g]
  exact (entails_of_eq (by ac_rfl)).trans (hwp inputs s0_base hpre hload_base)

/-- One-shot `ElfPartialRunsTo` adequacy for a real compiled static multi-threaded ELF under
    `Program.pureMem`, `inputs.Valid`, and `oom := fun _ _ => False` (no OOM), quantified over
    every CPU profile satisfying `cpuPre` (default `CpuProfile.Valid`). -/
theorem mt_elf_partial_adequacy_loadState {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {post : ProcessInputs → ProcessOutcome → Prop}
    {cpuPre : CpuProfile → Prop}
    (g : VaGranularity := .gib64)
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hwp : ∀ inputs s0, inputs.Valid → img.loadState inputs = .ok s0 →
      iprop(ownMtFrag (Extra := Extra) (atTid mainTid (fullStateFragAtConc g s0)) ∗
            singleThread (.own 1) ∗ erasedTrace ∗ exclMonAt mainTid none) ⊢
        |={⊤,⊤}=> wpStop Program.pureMem
          (termStop (fun _ term _ => match term with
            | .exited out => post inputs out ∧ True
            | .oom _ => False)) mainTid ⊤ img.entry) :
    Arm64.Process.ElfPartialRunsTo elfBytes (fun i => i.Valid) post
      (oom := fun _ _ => False) Program.pureMem (cpuPre := cpuPre) :=
  mt_elf_partial_adequacy_loadState_at (Extra := Extra) g hparse hbrk (fun _ hv => hv) hwp

/-! ## 2. Initial State Extraction from `fullStateFragAtConc` -/

/-- Public memory-pool fragment over domain `dom : BitVec 64 → Bool` (definitionally equal to
    `AtomSep.memPoolFrag m dom`). -/
@[expose] def mtMemPoolFrag (m : Memory) (dom : BitVec 64 → Bool) : MachineFrag where
  dataMem := fun a =>
    if dom a then
      if m.perm a == some Perm.rw then
        if !m.isLazyFree a then
          some (.inr (.own 1, Iris.toAgree ⟨m.read8 a⟩))
        else
          none
      else if (m.perm a == some Perm.ro || m.perm a == some Perm.rx) && !m.isLazyFree a then
        some (.inr (.discard, Iris.toAgree ⟨m.read8 a⟩))
      else
        none
    else
      none
  codeMem := fun a =>
    if dom a && m.perm a == some Perm.rx && !m.isLazyFree a then
      some (Iris.toAgree ⟨m.read8 a⟩)
    else
      none
  os := {}

/-- Address range domain predicate `[addr, addr + len)` (definitionally equal to
    `AtomSep.rangeDom addr len`). -/
abbrev mtRangeDom (addr : BitVec 64) (len : Nat) : BitVec 64 → Bool :=
  fun a => decide ((a - addr).toNat < len)

private theorem mtMemPoolFrag_eq (m : Memory) (dom : BitVec 64 → Bool) :
    mtMemPoolFrag m dom = memPoolFrag m dom := rfl

private theorem mtRangeDom_eq (addr : BitVec 64) (len : Nat) :
    mtRangeDom addr len = rangeDom addr len := rfl

private theorem fullStateFragAtConc_eq_decomp (g : VaGranularity) (s : Arm64.State) :
    let op : MachineFrag → MachineFrag → MachineFrag := (· • ·)
    fullStateFragAtConc g s =
    op (fragStdin s.os.fs.stdin) (op (fragFdOwn 1#64 (.own 1) stdioOutFd)
    (op (fragFdOwn 2#64 (.own 1) stdioOutFd) (op (fragRegs (MachineRegs.ofState s))
    (op (fragTpidr .discard s.tpidrEl0) (op (fragBrk s.os.brkStart s.os.brk)
    (op (fragPhysMem s.os.physMemAvail) (op (fragFdCredit (freeDynamicFds s.os.fs))
    (op (fragVaSlotsAt g (freeVaSlotsAtCore arm64LinuxCpuView.vaCfg g s.mem))
    (op (fragSigActions s.os.sigActions) (op (fragSigAltStack s.os.sigAltStack)
    (op (fragSigMask s.os.sigMask) (op (fragSigPending s.os.sigPending)
    (op (fragStdout (ProcessOutcome.traceStreamBytes .stdout s.os.trace))
    (op (fragStderr (ProcessOutcome.traceStreamBytes .stderr s.os.trace))
    (op (fragFsEntries (.own 1) s.os.fs.entries)
      (memPoolFrag s.mem (fun _ => true))))))))))))))))) := by
  intro op
  have pushL : ∀ (a b : MachineFrag) (tp : BitVec 64), a.tpidr = none →
      ({ op a b with tpidr := some (DFrac.discard, toAgree (DiscreteVal.mk tp)) } : MachineFrag) =
        op a { b with tpidr := some (DFrac.discard, toAgree (DiscreteVal.mk tp)) } := fun a b tp ha => by
    refine MachineFragCore.ext rfl ?_ rfl rfl rfl rfl rfl
    change some _ = (a.tpidr • some (DFrac.discard, toAgree (DiscreteVal.mk tp)) : Option _)
    rw [ha]; rfl
  have pushTp : ∀ (tp : BitVec 64) (rest : MachineFrag), rest.tpidr = none →
      ({ op (fragTpidr (.own 1) tp) rest with
          tpidr := some (DFrac.discard, toAgree (DiscreteVal.mk tp)) } : MachineFrag) =
        op (fragTpidr .discard tp) rest := fun tp rest hr => by
    refine MachineFragCore.ext rfl ?_ rfl rfl rfl rfl rfl
    change some _ = (some (DFrac.discard, toAgree (DiscreteVal.mk tp)) • rest.tpidr : Option _)
    rw [hr]; rfl
  dsimp only [fullStateFragAtConc, fullStateFragAtCore, stateBaseFragAtCore, arm64LinuxCpuView]
  change ({ op (fragStdin s.os.fs.stdin) (op (fragFdOwn 1#64 (.own 1) stdioOutFd)
    (op (fragFdOwn 2#64 (.own 1) stdioOutFd) (op (fragRegs (MachineRegs.ofState s))
    (op (fragTpidr (.own 1) s.tpidrEl0) _)))) with
      tpidr := some (DFrac.discard, toAgree (DiscreteVal.mk s.tpidrEl0)) } : MachineFrag) = _
  rw [pushL _ _ _ rfl, pushL _ _ _ rfl, pushL _ _ _ rfl, pushL _ _ _ rfl, pushTp _ _ rfl]
  rfl

/-- Decompose `ownMtFrag (atTid mainTid (fullStateFragAtConc g s))` for an arbitrary `Arm64.State`
    into main-thread registers, discarded `tpidr`, signal/stdio/fs fragments, and the full
    memory pool `mtMemPoolFrag s.mem (fun _ => true)`. -/
theorem fullStateFragAtConc_extract {Extra : Nat → Iris.GFunctor} (g : VaGranularity)
    (s : Arm64.State) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fullStateFragAtConc g s)) ⊢
      iprop(regsOwnAt mainTid (MachineRegs.ofState s) ∗
            tpidrOwnAt mainTid .discard s.tpidrEl0 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack s.os.sigAltStack)) ∗
            ownMtFrag (atTid mainTid (fragSigMask s.os.sigMask)) ∗
            ownMtFrag (atTid mainTid (fragSigPending s.os.sigPending)) ∗
            ownMtFrag (atTid mainTid (fragStdout (ProcessOutcome.traceStreamBytes .stdout s.os.trace))) ∗
            ownMtFrag (atTid mainTid (fragStderr (ProcessOutcome.traceStreamBytes .stderr s.os.trace))) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) s.os.fs.entries)) ∗
            ownMtFrag (atTid mainTid (mtMemPoolFrag s.mem (fun _ => true)))) := by
  rw [fullStateFragAtConc_eq_decomp g s]
  simp only [atTid_op, ownMtFrag_op, ← regsOwnAt_eq, ← tpidrOwnAt_eq]
  have drop : ∀ {A B C : MtIPropFor Extra}, (B ⊢ C) → iprop(A ∗ B) ⊢ C := fun h =>
    sep_elim_right.trans h
  refine drop <| drop <| drop <| sep_mono .rfl <| sep_mono .rfl <|
    drop <| drop <| drop <| drop <| drop <|
    sep_mono .rfl <| sep_mono .rfl <| sep_mono .rfl <|
    sep_mono .rfl <| sep_mono .rfl <| sep_mono .rfl .rfl

/-- One-shot initial extraction specialized to `img.loadState inputs = .ok s0`: extracts
    `regsOwnAt mainTid (elfInitMachineRegs s0.sp)` (exact `ELF_PLAT_INIT` registers: `sp = s0.sp`,
    all GPRs/SIMD/flags zero), `tpidrOwnAt mainTid .discard 0#64`, initial signal/stdio/fs
    ownership (directly matching `wpStop_clone_first` and `wpStop_exit_group_*`), and the full
    initial `mtMemPoolFrag s0.mem (fun _ => true)`. -/
theorem loadState_fullStateFragAtConc_extract {Extra : Nat → Iris.GFunctor} (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fullStateFragAtConc g s0)) ⊢
      iprop(regsOwnAt mainTid (elfInitMachineRegs s0.sp) ∗
            tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragSigPending 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (initFsState inputs).entries)) ∗
            ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (fun _ => true)))) := by
  obtain ⟨_, _, _, _, _, hregs, htp, hfs, hsas, hsm, hspnd, htr⟩ :=
    elfLoadState_state_props hvalid hbrk hload
  have h1 := fullStateFragAtConc_extract (Extra := Extra) g s0
  have hout : ProcessOutcome.traceStreamBytes .stdout s0.os.trace = [] := by
    change ProcessOutcome.traceStreamBytes .stdout s0.trace = []; rw [htr]; rfl
  have herr : ProcessOutcome.traceStreamBytes .stderr s0.os.trace = [] := by
    change ProcessOutcome.traceStreamBytes .stderr s0.trace = []; rw [htr]; rfl
  have hent : s0.os.fs.entries = (initFsState inputs).entries := by
    change s0.fs.entries = _; rw [hfs]
  have hsas' : s0.os.sigAltStack = {} := hsas
  have hsm' : s0.os.sigMask = 0#64 := hsm
  have hspnd' : s0.os.sigPending = 0#64 := hspnd
  rw [hregs, htp, hsas', hsm', hspnd', hout, herr, hent] at h1
  exact h1

/-- `stdin`-preserving variant of `fullStateFragAtConc_extract`: retains
    `ownMtFrag (atTid mainTid (fragStdin s.os.fs.stdin))` alongside registers, `tpidr`,
    signal/stdio/fs fragments, and the full memory pool `mtMemPoolFrag s.mem (fun _ => true)`. -/
theorem fullStateFragAtConc_extract_with_stdin {Extra : Nat → Iris.GFunctor} (g : VaGranularity)
    (s : Arm64.State) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fullStateFragAtConc g s)) ⊢
      iprop(regsOwnAt mainTid (MachineRegs.ofState s) ∗
            tpidrOwnAt mainTid .discard s.tpidrEl0 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack s.os.sigAltStack)) ∗
            ownMtFrag (atTid mainTid (fragSigMask s.os.sigMask)) ∗
            ownMtFrag (atTid mainTid (fragSigPending s.os.sigPending)) ∗
            ownMtFrag (atTid mainTid (fragStdin s.os.fs.stdin)) ∗
            ownMtFrag (atTid mainTid (fragStdout (ProcessOutcome.traceStreamBytes .stdout s.os.trace))) ∗
            ownMtFrag (atTid mainTid (fragStderr (ProcessOutcome.traceStreamBytes .stderr s.os.trace))) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) s.os.fs.entries)) ∗
            ownMtFrag (atTid mainTid (mtMemPoolFrag s.mem (fun _ => true)))) := by
  rw [fullStateFragAtConc_eq_decomp g s]
  simp only [atTid_op, ownMtFrag_op, ← regsOwnAt_eq, ← tpidrOwnAt_eq]
  have drop : ∀ {A B C : MtIPropFor Extra}, (B ⊢ C) → iprop(A ∗ B) ⊢ C := fun h =>
    sep_elim_right.trans h
  refine (sep_mono .rfl (drop <| drop <| sep_mono .rfl <| sep_mono .rfl <|
    drop <| drop <| drop <| drop <| drop <|
    sep_mono .rfl <| sep_mono .rfl <| sep_mono .rfl <|
    sep_mono .rfl <| sep_mono .rfl <| sep_mono .rfl .rfl)).trans ?_
  exact entails_of_eq (by ac_rfl)

/-- `stdin`-preserving variant of `loadState_fullStateFragAtConc_extract`: retains
    `ownMtFrag (atTid mainTid (fragStdin inputs.stdin))` (using `s0.os.fs.stdin = inputs.stdin`)
    for multi-threaded binaries that read from `stdin` via `SYS_read`. -/
theorem loadState_fullStateFragAtConc_extract_with_stdin {Extra : Nat → Iris.GFunctor}
    (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs}
    {cpu : CpuProfile} {s0 : Arm64.State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fullStateFragAtConc g s0)) ⊢
      iprop(regsOwnAt mainTid (elfInitMachineRegs s0.sp) ∗
            tpidrOwnAt mainTid .discard 0#64 ∗
            ownMtFrag (atTid mainTid (fragSigAltStack {})) ∗
            ownMtFrag (atTid mainTid (fragSigMask 0#64)) ∗
            ownMtFrag (atTid mainTid (fragSigPending 0#64)) ∗
            ownMtFrag (atTid mainTid (fragStdin inputs.stdin)) ∗
            ownMtFrag (atTid mainTid (fragStdout [])) ∗
            ownMtFrag (atTid mainTid (fragStderr [])) ∗
            ownMtFrag (atTid mainTid (fragFsEntries (.own 1) (initFsState inputs).entries)) ∗
            ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (fun _ => true)))) := by
  obtain ⟨_, _, _, _, _, hregs, htp, hfs, hsas, hsm, hspnd, htr⟩ :=
    elfLoadState_state_props hvalid hbrk hload
  have h1 := fullStateFragAtConc_extract_with_stdin (Extra := Extra) g s0
  have hin : s0.os.fs.stdin = inputs.stdin := by
    change s0.fs.stdin = inputs.stdin; rw [hfs]; rfl
  have hout : ProcessOutcome.traceStreamBytes .stdout s0.os.trace = [] := by
    change ProcessOutcome.traceStreamBytes .stdout s0.trace = []; rw [htr]; rfl
  have herr : ProcessOutcome.traceStreamBytes .stderr s0.os.trace = [] := by
    change ProcessOutcome.traceStreamBytes .stderr s0.trace = []; rw [htr]; rfl
  have hent : s0.os.fs.entries = (initFsState inputs).entries := by
    change s0.fs.entries = _; rw [hfs]
  have hsas' : s0.os.sigAltStack = {} := hsas
  have hsm' : s0.os.sigMask = 0#64 := hsm
  have hspnd' : s0.os.sigPending = 0#64 := hspnd
  rw [hregs, htp, hsas', hsm', hspnd', hin, hout, herr, hent] at h1
  exact h1

/-! ## 3. Byte-Range Ownership (`ptsToBytes`) & Word Splitting / Joining -/

/-- Thread-independent fractional ownership of a contiguous byte slice `bs` at `addr`. -/
def ptsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) : MtIPropFor Extra :=
  ownMtFrag (atTid mainTid (fragPtsTo addr dq bs))

theorem ptsToBytes_eq {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) :
    ptsToBytes (Extra := Extra) addr dq bs = ownMtFrag (atTid mainTid (fragPtsTo addr dq bs)) := by
  rfl

theorem ptsToBytes_eq_atTid {Extra : Nat → Iris.GFunctor} (tid : Tid)
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) :
    ptsToBytes (Extra := Extra) addr dq bs = ownMtFrag (atTid tid (fragPtsTo addr dq bs)) := by
  rw [ptsToBytes_eq, atTid_fragPtsTo_eq mainTid tid]

instance instTimelessPtsToBytes {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) :
    Timeless (ptsToBytes (Extra := Extra) addr dq bs) :=
  instTimelessOwnUCMRA 2 MachineGName (◯V (atTid mainTid (fragPtsTo addr dq bs)))

instance instPersistentPtsToBytesDiscard {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    Persistent (ptsToBytes (Extra := Extra) addr .discard bs) where
  persistent := by
    haveI : ORA.CoreId (atTid mainTid (fragPtsTo addr .discard bs)) := by
      refine ⟨congrArg some (MtMachineFrag.ext ?_ ?_)⟩
      · funext t
        change ORA.core (if t == mainTid then toThreadCpu (fragPtsTo addr .discard bs) else {}) =
          if t == mainTid then toThreadCpu (fragPtsTo addr .discard bs) else {}
        split <;> exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl
      · refine LinuxMemFrag.ext (funext fun a => ?_) rfl rfl
        change ORA.core ((fragPtsToCore (Regs := MachineRegs) addr .discard bs).dataMem a) =
          (fragPtsToCore (Regs := MachineRegs) addr .discard bs).dataMem a
        simp only [fragPtsToCore]
        split <;> (split <;> rfl)
    haveI : ORA.CoreId (◯V (atTid mainTid (fragPtsTo addr .discard bs)) : MtMachineUR) :=
      Iris.View.instCoreIdFrag
    exact (ownUCMRA_coreId_pers 2 MachineGName _).trans affinely_elim

theorem ptsToBytes_nil {Extra : Nat → Iris.GFunctor} (addr : BitVec 64) (dq : DFrac) :
    ptsToBytes (Extra := Extra) addr dq [] = iprop(emp) := by
  have hnil : fragPtsTo addr dq [] = ({} : MachineFrag) := by
    refine MachineFragCore.ext rfl rfl (funext fun a => ?_) rfl rfl rfl rfl
    simp [fragPtsTo]; rfl
  rw [ptsToBytes_eq, hnil, atTid_unit]
  exact ownUCMRA_unit 2 MachineGName

theorem ptsToBytes_op {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq1 dq2 : DFrac) (bs : List (BitVec 8)) :
    ptsToBytes (Extra := Extra) addr (dq1 • dq2) bs =
      iprop(ptsToBytes addr dq1 bs ∗ ptsToBytes addr dq2 bs) := by
  simp only [ptsToBytes_eq, AtomSep.fragPtsTo_op_dfrac, atTid_op, ownMtFrag_op]

theorem ptsToBytes_append {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq (bs1 ++ bs2) =
      iprop(ptsToBytes addr dq bs1 ∗ ptsToBytes (addr + BitVec.ofNat 64 bs1.length) dq bs2) := by
  simp only [ptsToBytes_eq, AtomSep.fragPtsTo_append hlen, atTid_op, ownMtFrag_op]

theorem ptsToBytes_split_at {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs =
      iprop(ptsToBytes addr dq (bs.take n) ∗ ptsToBytes (addr + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  have hlen_t : (bs.take n).length = n := by simp [List.length_take, Nat.min_eq_left hn]
  have hlen_d : (bs.drop n).length = bs.length - n := by simp [List.length_drop]
  conv => lhs; rw [← List.take_append_drop n bs]
  rw [ptsToBytes_append addr dq (bs.take n) (bs.drop n) (by omega), hlen_t]

theorem ptsToBytes_replicate_split {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (b : BitVec 8) (n1 n2 : Nat)
    (hlen : n1 + n2 ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq (List.replicate (n1 + n2) b) =
      iprop(ptsToBytes addr dq (List.replicate n1 b) ∗
            ptsToBytes (addr + BitVec.ofNat 64 n1) dq (List.replicate n2 b)) := by
  have hrep : List.replicate (n1 + n2) b = List.replicate n1 b ++ List.replicate n2 b := by
    induction n1 with
    | zero => simp
    | succ k ih => simp [Nat.succ_add, List.replicate_succ]
  rw [hrep, ptsToBytes_append addr dq (List.replicate n1 b) (List.replicate n2 b) (by simp; omega)]
  simp

/-- Exact equality between `ptsToBytes addr dq (leBytes32 v)` and `ptsTo32 addr dq v`. -/
theorem ptsToBytes_leBytes32_eq {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (v : BitVec 32) :
    ptsToBytes (Extra := Extra) addr dq (leBytes32 v) = ptsTo32 addr dq v := by
  rw [ptsToBytes_eq, ptsTo32_eq]

private theorem leBytes32_word32OfBytesLE4 (b0 b1 b2 b3 : BitVec 8) :
    leBytes32 (Arm64.word32OfBytesLE [b0, b1, b2, b3] 0) = [b0, b1, b2, b3] := by
  unfold leBytes32 Arm64.word32OfBytesLE
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, _root_.decide_true,
       Bool.true_and]
     split
     · first | omega | (congr 1; omega)
     · split
       · first | omega | (congr 1; omega)
       · split <;> first | omega | (congr 1; omega))

/-- Convert a 4-byte `ptsToBytes` slice `[b0, b1, b2, b3]` into `ptsTo32`. -/
theorem ptsTo32_of_ptsToBytes4 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (b0 b1 b2 b3 : BitVec 8) :
    ptsToBytes (Extra := Extra) addr dq [b0, b1, b2, b3] =
      ptsTo32 addr dq (Arm64.word32OfBytesLE [b0, b1, b2, b3] 0) := by
  rw [← ptsToBytes_leBytes32_eq, leBytes32_word32OfBytesLE4]

/-- Convert 4 zero bytes (`List.replicate 4 0#8`, e.g., from `.bss`) directly into `ptsTo32 _ _ 0#32`. -/
theorem ptsTo32_zero_of_ptsToBytes_replicate4 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) :
    ptsToBytes (Extra := Extra) addr dq (List.replicate 4 0#8) = ptsTo32 addr dq 0#32 := by
  rw [← ptsToBytes_leBytes32_eq]; rfl

/-- Exact equality between `ptsToBytes addr dq (leBytes64 v)` and `ptsTo64 addr dq v`. -/
theorem ptsToBytes_leBytes64_eq {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (v : BitVec 64) :
    ptsToBytes (Extra := Extra) addr dq (leBytes64 v) = ptsTo64 addr dq v := by
  rw [ptsToBytes_eq, ptsTo64_eq_atTid mainTid]

/-- Convert an 8-byte `ptsToBytes` slice `[b0, ..., b7]` into `ptsTo64`. -/
theorem ptsTo64_of_ptsToBytes8 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ptsToBytes (Extra := Extra) addr dq [b0, b1, b2, b3, b4, b5, b6, b7] =
      ptsTo64 addr dq (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) := by
  have hle : leBytes64 (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) =
      [b0, b1, b2, b3, b4, b5, b6, b7] := by
    have hsplit : leBytes64 (Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0) =
        leBytes32 (Arm64.word32OfBytesLE [b0, b1, b2, b3] 0) ++
        leBytes32 (Arm64.word32OfBytesLE [b4, b5, b6, b7] 0) := by
      unfold leBytes64 leBytes32 Arm64.word64OfBytesLE
      simp only [Nat.zero_add, List.cons_append, List.nil_append, List.cons.injEq, and_true]
      have hlo : Arm64.word32OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 =
          Arm64.word32OfBytesLE [b0, b1, b2, b3] 0 := by simp [Arm64.word32OfBytesLE]
      have hhi : Arm64.word32OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 4 =
          Arm64.word32OfBytesLE [b4, b5, b6, b7] 0 := by simp [Arm64.word32OfBytesLE]
      rw [hlo, hhi]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (apply BitVec.eq_of_getLsbD_eq; intro i hi
         simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, _root_.decide_true,
           Bool.true_and]
         split <;> first | omega | rfl | (congr 1; omega))
    rw [hsplit, leBytes32_word32OfBytesLE4, leBytes32_word32OfBytesLE4]
    rfl
  rw [← ptsToBytes_leBytes64_eq, hle]

/-- Convert 8 zero bytes (`List.replicate 8 0#8`, e.g., from `.bss`) directly into `ptsTo64 _ _ 0#64`. -/
theorem ptsTo64_zero_of_ptsToBytes_replicate8 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) :
    ptsToBytes (Extra := Extra) addr dq (List.replicate 8 0#8) = ptsTo64 addr dq 0#64 := by
  rw [← ptsToBytes_leBytes64_eq]; rfl

/-- Split the leading 32-bit word (`ptsTo32`) off a byte slice of length `≥ 4`. -/
theorem ptsToBytes_split_ptsTo32 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8))
    (h4 : 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs =
      iprop(ptsTo32 addr dq (Arm64.word32OfBytesLE bs 0) ∗
            ptsToBytes (addr + 4#64) dq (bs.drop 4)) := by
  cases bs with
  | nil => simp at h4
  | cons b0 r0 =>
    cases r0 with
    | nil => simp at h4
    | cons b1 r1 =>
      cases r1 with
      | nil => simp at h4
      | cons b2 r2 =>
        cases r2 with
        | nil => simp at h4
        | cons b3 rest =>
          have hsp := ptsToBytes_split_at (Extra := Extra) addr dq (b0 :: b1 :: b2 :: b3 :: rest) 4 h4 hlen
          rw [hsp]
          simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
          rw [ptsTo32_of_ptsToBytes4]
          have hw : Arm64.word32OfBytesLE [b0, b1, b2, b3] 0 =
              Arm64.word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest) 0 := by
            simp [Arm64.word32OfBytesLE]
          rw [hw]

/-- Split the leading 64-bit word (`ptsTo64`) off a byte slice of length `≥ 8`. -/
theorem ptsToBytes_split_ptsTo64 {Extra : Nat → Iris.GFunctor}
    (addr : BitVec 64) (dq : DFrac) (bs : List (BitVec 8))
    (h8 : 8 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) addr dq bs =
      iprop(ptsTo64 addr dq (Arm64.word64OfBytesLE bs 0) ∗
            ptsToBytes (addr + 8#64) dq (bs.drop 8)) := by
  cases bs with
  | nil => simp at h8
  | cons b0 r0 =>
    cases r0 with
    | nil => simp at h8
    | cons b1 r1 =>
      cases r1 with
      | nil => simp at h8
      | cons b2 r2 =>
        cases r2 with
        | nil => simp at h8
        | cons b3 r3 =>
          cases r3 with
          | nil => simp at h8
          | cons b4 r4 =>
            cases r4 with
            | nil => simp at h8
            | cons b5 r5 =>
              cases r5 with
              | nil => simp at h8
              | cons b6 r6 =>
                cases r6 with
                | nil => simp at h8
                | cons b7 rest =>
                  have hsp := ptsToBytes_split_at (Extra := Extra) addr dq
                    (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 8 h8 hlen
                  rw [hsp]
                  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
                  rw [ptsTo64_of_ptsToBytes8]
                  have hw : Arm64.word64OfBytesLE [b0, b1, b2, b3, b4, b5, b6, b7] 0 =
                      Arm64.word64OfBytesLE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0 := by
                    simp [Arm64.word64OfBytesLE, Arm64.word32OfBytesLE]
                  rw [hw]

/-! ## 4. Memory-Pool Carving & ELF `PT_LOAD` / `CodeAtom` Extraction -/

/-- Split the full 64-bit `mtMemPoolFrag` at `bound` (e.g., `STACK_BASE_MIN`) into lower static
    ELF segments (`< bound`) and upper stack memory (`≥ bound`). -/
theorem mtMemPool_split_at_bound {Extra : Nat → Iris.GFunctor} (m : Memory) (bound : Nat) :
    ownMtFrag (Extra := Extra) (atTid mainTid (mtMemPoolFrag m (fun _ => true))) =
      iprop(ownMtFrag (atTid mainTid (mtMemPoolFrag m (fun a => decide (a.toNat < bound)))) ∗
            ownMtFrag (atTid mainTid (mtMemPoolFrag m (fun a => decide (bound ≤ a.toNat))))) := by
  simp only [mtMemPoolFrag_eq]
  have hcarve := memPoolFrag_carve m (dom := fun _ => true)
    (sub := fun a => decide (a.toNat < bound)) (fun _ _ => rfl)
  have hcomp : (fun a : BitVec 64 => true && !decide (a.toNat < bound)) =
      (fun a : BitVec 64 => decide (bound ≤ a.toNat)) := by
    funext a
    by_cases h : a.toNat < bound
    · simp [h, show ¬ (bound ≤ a.toNat) by omega]
    · simp [h, show bound ≤ a.toNat by omega]
  rw [hcomp] at hcarve
  rw [hcarve, atTid_op, ownMtFrag_op]

/-- Carve any sub-domain `sub ⊆ dom` out of a `mtMemPoolFrag` resource. -/
theorem mtMemPool_carve {Extra : Nat → Iris.GFunctor} (m : Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    ownMtFrag (Extra := Extra) (atTid mainTid (mtMemPoolFrag m dom)) =
      iprop(ownMtFrag (atTid mainTid (mtMemPoolFrag m sub)) ∗
            ownMtFrag (atTid mainTid (mtMemPoolFrag m (fun a => dom a && !sub a)))) := by
  simp only [mtMemPoolFrag_eq]
  rw [memPoolFrag_carve m hsub, atTid_op, ownMtFrag_op]

/-- Carve an interval `[base, base + len)` out of the suffix pool `{a | lo ≤ a.toNat}`, leaving
    the remainder suffix `{a | nextLo ≤ a.toNat}` (ideal for ascending ELF addresses). -/
theorem mtMemPool_carve_range_after {Extra : Nat → Iris.GFunctor} (m : Memory)
    {lo nextLo len : Nat} {base : BitVec 64}
    (hlo : lo ≤ base.toNat) (hhi : base.toNat + len ≤ nextLo) (hbound : nextLo ≤ 2 ^ 64) :
    ownMtFrag (Extra := Extra) (atTid mainTid (mtMemPoolFrag m (fun a => decide (lo ≤ a.toNat)))) ⊢
      iprop(ownMtFrag (atTid mainTid (mtMemPoolFrag m (mtRangeDom base len))) ∗
            ownMtFrag (atTid mainTid (mtMemPoolFrag m (fun a => decide (nextLo ≤ a.toNat))))) := by
  have hsub1 : ∀ a : BitVec 64, mtRangeDom base len a = true → decide (lo ≤ a.toNat) = true := by
    intro a ha
    simp only [mtRangeDom, decide_eq_true_eq] at ha ⊢
    have := BitVec.toNat_sub a base; omega
  have hsub2 : ∀ a : BitVec 64, decide (nextLo ≤ a.toNat) = true →
      (decide (lo ≤ a.toNat) && !mtRangeDom base len a) = true := by
    intro a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true', mtRangeDom,
      decide_eq_true_eq, decide_eq_false_iff_not] at ha ⊢
    have := BitVec.toNat_sub a base; exact ⟨by omega, by omega⟩
  rw [mtMemPool_carve m hsub1,
      mtMemPool_carve m (dom := fun a => decide (lo ≤ a.toNat) && !mtRangeDom base len a) hsub2]
  exact sep_mono .rfl sep_elim_left

/-- Big separating conjunction over a list of `MtIPropFor Extra` assertions. -/
@[expose] def sepBigMt {Extra : Nat → Iris.GFunctor} : List (MtIPropFor Extra) → MtIPropFor Extra
  | [] => iprop(emp)
  | P :: Ps => iprop(P ∗ sepBigMt Ps)

@[simp] theorem sepBigMt_nil {Extra : Nat → Iris.GFunctor} :
    sepBigMt (Extra := Extra) [] = iprop(emp) := rfl

@[simp] theorem sepBigMt_cons {Extra : Nat → Iris.GFunctor}
    (P : MtIPropFor Extra) (Ps : List (MtIPropFor Extra)) :
    sepBigMt (P :: Ps) = iprop(P ∗ sepBigMt Ps) := rfl

/-- Batch-carve a list of pairwise-disjoint intervals (`ObjLink.rangesDisjointIn ivs bound = true`)
    out of `mtMemPoolFrag m (fun a => decide (a.toNat < bound))`. -/
theorem mtMemPool_carve_below {Extra : Nat → Iris.GFunctor} {m : Memory}
    {ivs : List (BitVec 64 × Nat)} {bound : Nat}
    (hbound : bound ≤ 2 ^ 64)
    (hdisj : ObjLink.rangesDisjointIn ivs bound = true) :
    ownMtFrag (Extra := Extra) (atTid mainTid (mtMemPoolFrag m (fun a => decide (a.toNat < bound)))) ⊢
      sepBigMt (ivs.map fun iv => ownMtFrag (atTid mainTid (mtMemPoolFrag m (mtRangeDom iv.1 iv.2)))) := by
  obtain ⟨hin, hpw⟩ := ObjLink.rangesDisjointIn_sound hdisj
  have haux : ∀ (xs : List (BitVec 64 × Nat)) (dom : BitVec 64 → Bool),
      (∀ iv ∈ xs, iv.1.toNat + iv.2 ≤ bound ∧ ∀ a, mtRangeDom iv.1 iv.2 a = true → dom a = true) →
      (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i ≠ j →
        ObjLink.IntervalDisjoint xs[i] xs[j]) →
      ownMtFrag (Extra := Extra) (atTid mainTid (mtMemPoolFrag m dom)) ⊢
        sepBigMt (xs.map fun iv =>
          ownMtFrag (atTid mainTid (mtMemPoolFrag m (mtRangeDom iv.1 iv.2)))) := by
    intro xs
    induction xs with
    | nil =>
      intro dom _ _
      exact affine
    | cons iv rest ih =>
      intro dom hdom hdisj'
      simp only [List.map_cons, sepBigMt_cons]
      have hiv := hdom iv (List.mem_cons_self ..)
      rw [mtMemPool_carve m hiv.2]
      refine sep_mono .rfl (ih (fun a => dom a && !mtRangeDom iv.1 iv.2 a) ?_ ?_)
      · intro iv2 hiv2
        have hiv2_dom := hdom iv2 (List.mem_cons_of_mem iv hiv2)
        refine ⟨hiv2_dom.1, fun a ha2 => ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', hiv2_dom.2 a ha2, true_and]
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hiv2
        have hdj := hdisj' 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hdj
        simp only [mtRangeDom, decide_eq_true_eq, decide_eq_false_iff_not] at ha2 ⊢
        have h1 := BitVec.toNat_sub a iv.1
        have h2 := BitVec.toNat_sub a rest[j].1
        unfold ObjLink.IntervalDisjoint at hdj
        omega
      · intro i j hi hj hne
        exact hdisj' (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
  refine haux ivs (fun a => decide (a.toNat < bound)) ?_ hpw
  intro iv hiv
  have hb := hin iv hiv
  refine ⟨hb, fun a ha => ?_⟩
  simp only [mtRangeDom, decide_eq_true_eq] at ha ⊢
  have := BitVec.toNat_sub a iv.1
  omega

/-- Batch-carve a list of pairwise-disjoint intervals (`ObjLink.rangesDisjointIn ivs (2 ^ 64) = true`)
    out of the full 64-bit `mtMemPoolFrag m (fun _ => true)`. -/
theorem mtMemPool_carve_ranges {Extra : Nat → Iris.GFunctor} {m : Memory}
    {ivs : List (BitVec 64 × Nat)}
    (hdisj : ObjLink.rangesDisjointIn ivs (2 ^ 64) = true) :
    ownMtFrag (Extra := Extra) (atTid mainTid (mtMemPoolFrag m (fun _ => true))) ⊢
      sepBigMt (ivs.map fun iv => ownMtFrag (atTid mainTid (mtMemPoolFrag m (mtRangeDom iv.1 iv.2)))) := by
  have heq : (fun _ : BitVec 64 => true) = (fun a : BitVec 64 => decide (a.toNat < 2 ^ 64)) := by
    funext a; simp [a.isLt]
  rw [heq]
  exact mtMemPool_carve_below (Nat.le_refl _) hdisj

/-- Convert a carved `mtMemPoolFrag` RX (`PF_R | PF_X`, non-`PF_W`) ELF slice into persistent
    `fragCodeAt` + read-only `ptsToBytes .discard`. -/
theorem mtMemPool_of_phdrMapsFileSlice_rx {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 5 2 = true) :
    ownMtFrag (Extra := Extra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom vaddr len))) =
      iprop(ownMtFrag (atTid mainTid (fragCodeAt vaddr slice)) ∗ ptsToBytes vaddr .discard slice) := by
  obtain ⟨s0', hload', hmem⟩ := loadState_mem_eq_baseline hload
  rw [← hmem, mtMemPoolFrag_eq, mtRangeDom_eq]
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_rx_sound hparse hload' hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq, memPoolFrag_range_rx s0'.mem vaddr slice (by omega)
    (fun i hi => hcells i (hlen_eq ▸ hi)), atTid_op, ownMtFrag_op, ptsToBytes_eq]

/-- Convert a carved `mtMemPoolFrag` RW (`PF_R | PF_W`, non-`PF_X`) ELF slice into exclusive
    writable `ptsToBytes vaddr (.own 1) slice`. -/
theorem mtMemPool_of_phdrMapsFileSlice_rw {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 6 1 = true) :
    ownMtFrag (Extra := Extra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom vaddr len))) =
      ptsToBytes vaddr (.own 1) slice := by
  obtain ⟨s0', hload', hmem⟩ := loadState_mem_eq_baseline hload
  rw [← hmem, mtMemPoolFrag_eq, mtRangeDom_eq]
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_rw_sound hparse hload' hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [← hlen_eq, memPoolFrag_range_rw s0'.mem vaddr slice (by omega)
    (fun i hi => hcells i (hlen_eq ▸ hi)), ptsToBytes_eq]

/-- Convert a carved `mtMemPoolFrag` RO (`PF_R`, non-`PF_W`, covering both `Perm.ro` and `Perm.rx`
    segments) ELF slice into persistent `ptsToBytes vaddr .discard slice`. -/
theorem mtMemPool_of_phdrMapsFileSlice_ro {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 4 2 = true) :
    ownMtFrag (Extra := Extra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom vaddr len))) ⊢
      ptsToBytes vaddr .discard slice := by
  obtain ⟨s0', hload', hmem⟩ := loadState_mem_eq_baseline hload
  rw [← hmem, mtMemPoolFrag_eq, mtRangeDom_eq]
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    ObjLink.phdrMapsFileSlice_ro_sound hparse hload' hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  have hlen_le : slice.length ≤ 2 ^ 64 := by omega
  have hsplit : memPoolFrag s0'.mem (rangeDom vaddr len) =
      fragPtsTo vaddr .discard slice •
        ({ dataMem := fun _ => none
           codeMem := (memPoolFrag s0'.mem (rangeDom vaddr len)).codeMem
           os := {} } : MachineFrag) := by
    refine MachineFragCore.ext rfl rfl (funext fun a => ?_) (funext fun a => ?_) rfl rfl rfl
    · change (memPoolFrag s0'.mem (rangeDom vaddr len)).dataMem a =
        (fragPtsToCore (Regs := MachineRegs) vaddr .discard slice).dataMem a • (none : Option DataCellUR)
      have hopR : ∀ x : Option DataCellUR, x • (none : Option DataCellUR) = x := fun x => by cases x <;> rfl
      rw [hopR]
      by_cases hidx : (a - vaddr).toNat < len
      · have haddr : vaddr + BitVec.ofNat 64 (a - vaddr).toNat = a := by
          have : BitVec.ofNat 64 (a - vaddr).toNat = a - vaddr := by
            simpa using BitVec.ofNat_toNat 64 (a - vaddr)
          rw [this]; bv_omega
        have hc := hcells (a - vaddr).toNat hidx
        rw [haddr] at hc
        have hidx' : (a - vaddr).toNat < slice.length := hlen_eq.symm ▸ hidx
        rcases hc with ⟨hperm, _, hlf, hbyte⟩
        have hne_rw : (s0'.mem.perm a == some Perm.rw) = false := by
          rcases hperm with h | h <;> (rw [h]; decide)
        have hro_rx : (s0'.mem.perm a == some Perm.ro || s0'.mem.perm a == some Perm.rx) = true := by
          rcases hperm with h | h <;> (rw [h]; decide)
        simp only [memPoolFrag, rangeDom, rangeDomCore, fragPtsToCore, hidx, hidx', hlen_le,
          hne_rw, hro_rx, hlf, hbyte, _root_.decide_true, Bool.not_false, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      · have hidx' : ¬ ((a - vaddr).toNat < slice.length) := by omega
        simp only [memPoolFrag, rangeDom, rangeDomCore, fragPtsToCore, hidx, hidx', hlen_le,
          decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    · change (memPoolFrag s0'.mem (rangeDom vaddr len)).codeMem a =
        (none : Option CodeCellUR) • (memPoolFrag s0'.mem (rangeDom vaddr len)).codeMem a
      rfl
  rw [hsplit, atTid_op, ownMtFrag_op, ← ptsToBytes_eq]
  exact sep_elim_left

/-- Convert a carved `mtMemPoolFrag` `.bss` atom verified by `checkPhdrBssDataAtom` into exclusive
    zero-initialized `ptsToBytes (pl.atomAddr atom.id) (.own 1) (List.replicate atom.size 0#8)`. -/
theorem mtMemPool_of_checkPhdrBssDataAtom {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {atom : ObjLink.ObjDataAtom} {pl : ObjLink.LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hcheck : ObjLink.checkPhdrBssDataAtom hdrBytes atom pl = true) :
    ownMtFrag (Extra := Extra)
        (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (pl.atomAddr atom.id) atom.size))) =
      ptsToBytes (pl.atomAddr atom.id) (.own 1) (List.replicate atom.size 0#8) := by
  obtain ⟨s0', hload', hmem⟩ := loadState_mem_eq_baseline hload
  rw [← hmem, mtMemPoolFrag_eq, mtRangeDom_eq]
  obtain ⟨hbrk_le, _, _, hcells⟩ :=
    ObjLink.checkPhdrBssDataAtom_sound hparse hload' hhdr hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  have hrep_len : (List.replicate atom.size (0#8)).length = atom.size := List.length_replicate
  conv => lhs; rw [← hrep_len]
  rw [memPoolFrag_range_rw s0'.mem (pl.atomAddr atom.id) (List.replicate atom.size 0#8)
    (by omega) (fun i hi => by
      have hc := hcells i (hrep_len ▸ hi)
      simpa [List.getElem_replicate] using hc), ptsToBytes_eq]

/-- Convert a carved `mtMemPoolFrag` `CodeAtom` slice verified by `checkPhdrSliceCodeAtom` into
    persistent `fragCodeAt` + read-only `ptsToBytes .discard`. -/
theorem mtMemPool_of_checkPhdrSliceCodeAtom {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.bytes.length)
    (hcheck : ObjLink.checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    ownMtFrag (Extra := Extra)
        (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (pl.atomAddr atom.id) atom.bytes.length))) =
      iprop(ownMtFrag (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ∗
            ptsToBytes (pl.atomAddr atom.id) .discard slice) := by
  obtain ⟨s0', hload', hmem⟩ := loadState_mem_eq_baseline hload
  rw [← hmem, mtMemPoolFrag_eq, mtRangeDom_eq]
  obtain ⟨_, _, _, hlen_eq, hreal, _, _, hcells⟩ :=
    ObjLink.checkPhdrSliceCodeAtom_sound hparse hload' hhdr hslice hcheck
  have hb := ObjLink.codeAtomRealizesSlice_bounds hreal
  have hlen_le : slice.length ≤ 2 ^ 64 := by omega
  rw [← hlen_eq, memPoolFrag_range_rx s0'.mem (pl.atomAddr atom.id) slice hlen_le
    (fun i hi => hcells i (hlen_eq ▸ hi)), atTid_op, ownMtFrag_op, ptsToBytes_eq]

/-! ## 5. Little-Endian Byte-to-Word Decoding & `codeWords` Extraction -/

/-- Parse a little-endian byte list into 32-bit instruction words (4 bytes per word). -/
@[expose] def bytesToWords32 : List (BitVec 8) → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest =>
      Arm64.word32OfBytesLE [b0, b1, b2, b3] 0 :: bytesToWords32 rest
  | _ => []

theorem bytesToWords32_length (bs : List (BitVec 8)) :
    (bytesToWords32 bs).length = bs.length / 4 := by
  match bs with
  | [] => rfl
  | [_] => simp [bytesToWords32]
  | [_, _] => simp [bytesToWords32]
  | [_, _, _] => simp [bytesToWords32]
  | b0 :: b1 :: b2 :: b3 :: rest =>
    simp only [bytesToWords32, List.length_cons, bytesToWords32_length rest]
    omega

theorem wordsToBytes_bytesToWords32 (bs : List (BitVec 8)) (h4 : bs.length % 4 = 0) :
    wordsToBytes (bytesToWords32 bs) = bs := by
  match bs with
  | [] => rfl
  | [_] => simp at h4
  | [_, _] => simp at h4
  | [_, _, _] => simp at h4
  | b0 :: b1 :: b2 :: b3 :: rest =>
    have hrest : rest.length % 4 = 0 := by simp at h4; omega
    simp only [bytesToWords32, wordsToBytes, List.flatMap_cons, leBytes32_word32OfBytesLE4]
    exact congrArg (fun xs => b0 :: b1 :: b2 :: b3 :: xs) (wordsToBytes_bytesToWords32 rest hrest)

/-- Extract `codeWords pc (bytesToWords32 bs)` from any 4-byte-aligned `fragCodeAt pc bs`. -/
theorem codeWords_of_fragCodeAt {Extra : Nat → Iris.GFunctor}
    (pc : BitVec 64) (bs : List (BitVec 8))
    (h4 : bs.length % 4 = 0) (hlen : bs.length ≤ 2 ^ 64) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt pc bs)) ⊢
      codeWords pc (bytesToWords32 bs) := by
  have hlen' : 4 * (bytesToWords32 bs).length ≤ 2 ^ 64 := by
    rw [bytesToWords32_length]; omega
  have hconv := codeWords_of_frag (Extra := Extra) pc (bytesToWords32 bs) hlen'
  rwa [wordsToBytes_bytesToWords32 bs h4] at hconv

/-- Extract a single `codeWord (pc + BitVec.ofNat 64 off) w` at any 4-byte offset `off` inside
    `fragCodeAt pc bs`. -/
theorem codeWord_of_fragCodeAt_offset {Extra : Nat → Iris.GFunctor}
    {pc : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hfit : off + 4 ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64)
    (hw : (bs.drop off).take 4 = leBytes32 w) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt pc bs)) ⊢
      codeWord (pc + BitVec.ofNat 64 off) w := by
  have hpre : bs = bs.take off ++ (bs.drop off).take 4 ++ bs.drop (off + 4) := by
    rw [List.append_assoc]
    have hmid : (bs.drop off).take 4 ++ bs.drop (off + 4) = bs.drop off := by
      have hdd : bs.drop (off + 4) = (bs.drop off).drop 4 := by
        rw [List.drop_drop, Nat.add_comm]
      rw [hdd, List.take_append_drop]
    rw [hmid, List.take_append_drop]
  have hlen1 : (bs.take off).length = off := by simp [List.length_take]; omega
  have hlen2 : ((bs.drop off).take 4).length = 4 := by
    simp [List.length_take, List.length_drop]; omega
  have hlen3 : (bs.drop (off + 4)).length = bs.length - (off + 4) := by simp [List.length_drop]
  conv => lhs; rw [hpre]
  rw [AtomSep.fragCodeAt_append (by rw [List.length_append, hlen1, hlen2, hlen3]; omega),
      AtomSep.fragCodeAt_append (by rw [hlen1, hlen2]; omega),
      hlen1, hw, atTid_op, atTid_op, ownMtFrag_op, ownMtFrag_op, ← codeWord_eq]
  exact sep_elim_left.trans sep_elim_right

/-- Extract `codeWords baseAddr (bytesToWords32 slice)` for a `CodeAtom` whose realized bytes
    in the ELF image are `slice` at `baseAddr = pl.atomAddr atom.id`. -/
theorem mtOwnCodeWords_of_codeAtom {Extra : Nat → Iris.GFunctor}
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement} {slice : List (BitVec 8)}
    (hreal : ObjLink.codeAtomRealizesSlice atom pl slice = true) :
    ownMtFrag (Extra := Extra) (atTid mainTid (fragCodeAt (pl.atomAddr atom.id) slice)) ⊢
      codeWords (pl.atomAddr atom.id) (bytesToWords32 slice) := by
  obtain ⟨h4, hlen_eq, _, _, hbound⟩ := ObjLink.codeAtomRealizesSlice_bounds hreal
  exact codeWords_of_fragCodeAt (pl.atomAddr atom.id) slice (by omega) (by omega)

/-- One-shot extraction of `codeWords (pl.atomAddr atom.id) (bytesToWords32 slice)` directly from
    a carved `mtMemPoolFrag` slice verified by `checkPhdrSliceCodeAtom`. -/
theorem mtOwnCodeWords_of_checkPhdrSliceCodeAtom {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat}
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take atom.bytes.length)
    (hcheck : ObjLink.checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    ownMtFrag (Extra := Extra)
        (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (pl.atomAddr atom.id) atom.bytes.length))) ⊢
      codeWords (pl.atomAddr atom.id) (bytesToWords32 slice) := by
  obtain ⟨s0', hload', _⟩ := loadState_mem_eq_baseline hload
  have hreal : ObjLink.codeAtomRealizesSlice atom pl slice = true :=
    (ObjLink.checkPhdrSliceCodeAtom_sound hparse hload' hhdr hslice hcheck).2.2.2.2.1
  rw [mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hhdr hslice hcheck]
  exact sep_elim_left.trans (mtOwnCodeWords_of_codeAtom hreal)

/-- One-shot extraction of `codeWords vaddr (bytesToWords32 slice)` directly from a carved
    `mtMemPoolFrag` RX `PT_LOAD` slice verified by `phdrMapsFileSlice ... 5 2 = true`. -/
theorem mtOwnCodeWords_of_phdrMapsFileSlice_rx {Extra : Nat → Iris.GFunctor}
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hcheck : ObjLink.phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len 5 2 = true)
    (h4 : len % 4 = 0) :
    ownMtFrag (Extra := Extra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom vaddr len))) ⊢
      codeWords vaddr (bytesToWords32 slice) := by
  obtain ⟨s0', hload', _⟩ := loadState_mem_eq_baseline hload
  obtain ⟨hbrk_le, hlen_eq, _, _⟩ :=
    ObjLink.phdrMapsFileSlice_rx_sound hparse hload' hhdr hslice hcheck
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  rw [mtMemPool_of_phdrMapsFileSlice_rx hparse hload hhdr hslice hcheck]
  exact sep_elim_left.trans (codeWords_of_fragCodeAt vaddr slice (by omega) (by omega))

/-! ## 6. Main-Thread Initial Stack & Cloned Worker `.bss` Stack Helpers -/

/-- Extract `n` writable zero-initialized bytes `[s0.sp - n, s0.sp)` below the initial main-thread
    stack pointer from the upper initial memory pool (`a.toNat ≥ STACK_BASE_MIN`).
    Valid for any `n ≤ s0.sp.toNat - (inputs.init.stackTop.toNat - inputs.init.stackSize)` (in
    particular any `n ≤ 0x10000`, guaranteed by `elfLoadState_state_props`). -/
theorem loadState_mainStack_ptsToBytes {Extra : Nat → Iris.GFunctor}
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs cpu = .ok s0)
    (n : Nat)
    (hn : n ≤ s0.sp.toNat - (inputs.init.stackTop.toNat - inputs.init.stackSize)) :
    ownMtFrag (Extra := Extra)
        (atTid mainTid (mtMemPoolFrag s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)))) ⊢
      ptsToBytes (s0.sp - BitVec.ofNat 64 n) (.own 1) (List.replicate n 0#8) := by
  obtain ⟨hwf, _, _, hsp, _, _, _, _, _, _, _, hmem⟩ := loadState_unpack_local hvalid hbrk hload
  have hb := ElfInitCore.execve_nat_bounds_for arm64_platformBytes_le hvalid
  have hbase_ge : STACK_BASE_MIN ≤ ElfInitCore.execveStackBaseNat inputs := hvalid.2.1.2.1.base_floor
  have htop_le : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT := hvalid.2.1.2.1.top_aligned.2
  have hva_le : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
  have hbase_def : ElfInitCore.execveStackBaseNat inputs =
      inputs.init.stackTop.toNat - inputs.init.stackSize := rfl
  let base := s0.sp - BitVec.ofNat 64 n
  have hbase_toNat : base.toNat = s0.sp.toNat - n := by
    have hn_le : n ≤ s0.sp.toNat := by omega
    have hof : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [show base = s0.sp - BitVec.ofNat 64 n from rfl,
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hof]
  have hsub : ∀ a : BitVec 64, mtRangeDom base n a = true → decide (STACK_BASE_MIN ≤ a.toNat) = true := by
    intro a ha
    simp only [mtRangeDom, decide_eq_true_eq] at ha ⊢
    have := BitVec.toNat_sub a base
    omega
  rw [mtMemPool_carve s0.mem hsub]
  refine sep_elim_left.trans ?_
  rw [mtMemPoolFrag_eq, mtRangeDom_eq]
  have hrep_len : (List.replicate n (0#8)).length = n := List.length_replicate
  have hpool : memPoolFrag s0.mem (rangeDom base n) = fragPtsTo base (.own 1) (List.replicate n 0#8) := by
    conv => lhs; rw [← hrep_len]
    apply memPoolFrag_range_rw s0.mem base (List.replicate n 0#8) (by omega)
    intro i hi
    rw [hrep_len] at hi
    let a := base + BitVec.ofNat 64 i
    have ha_toNat : a.toNat = base.toNat + i := by
      simp only [a, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have ha_ge_sbm : STACK_BASE_MIN ≤ a.toNat := by omega
    have ha_ge_stk : ElfInitCore.execveStackBaseNat inputs ≤ a.toNat := by omega
    have ha_lt_sp : a.toNat < (ElfInitCore.execveInitialSpFor arm64ElfCfg inputs).toNat := by
      rw [← hsp]; omega
    have hsub_stk : (a - ElfInitCore.execveStackBase inputs).toNat =
        a.toNat - ElfInitCore.execveStackBaseNat inputs := by
      have hstk_toNat : (ElfInitCore.execveStackBase inputs).toNat =
          ElfInitCore.execveStackBaseNat inputs := by
        simp only [ElfInitCore.execveStackBase, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hstk_toNat]
    have hsub_sp : ¬ ((a - ElfInitCore.execveInitialSpFor arm64ElfCfg inputs).toNat <
        (ElfInitCore.execveFrameBytesFor arm64ElfCfg inputs
          img.phdrVaddr img.phent img.phnum img.entry).length) := by
      have hflen := ElfInitCore.length_execveFrameBytesFor arm64ElfCfg img.phdrVaddr img.phent
        img.phnum img.entry hvalid.2.1.1.random16
      have hfr_le : (ElfInitCore.execveInitialSpFor arm64ElfCfg inputs).toNat +
          (ElfInitCore.execveFrameBytesFor arm64ElfCfg inputs
            img.phdrVaddr img.phent img.phnum img.entry).length ≤ inputs.init.stackTop.toNat := by
        rw [hflen]; omega
      have hwrap := BitVec.toNat_sub a (ElfInitCore.execveInitialSpFor arm64ElfCfg inputs)
      omega
    have hload_cell : Snapshot.loadCellAt (img.segments ++
        [{ start := ElfInitCore.execveInitialSpFor arm64ElfCfg inputs
           perm  := Perm.rw
           bytes := ElfInitCore.execveFrameBytesFor arm64ElfCfg inputs
             img.phdrVaddr img.phent img.phnum img.entry }]) a = none := by
      rw [ElfInitCore.loadCellAt_above_brk_for _ hwf hbrk ha_ge_sbm]
      unfold Snapshot.loadCellAt
      simp only [List.findSome?_cons, List.findSome?_nil, hsub_sp, ↓reduceDIte]
    have hlt_sz : (a - ElfInitCore.execveStackBase inputs).toNat < inputs.init.stackSize := by
      rw [hsub_stk]; omega
    dsimp only [a] at hload_cell hlt_sz
    rw [hmem]
    simp only [Mem.perm, Mem.isLazyFree, Mem.read8, Mem.mapZero, hload_cell, hlt_sz,
      _root_.decide_true, List.getElem_replicate]
    exact ⟨rfl, rfl, rfl⟩
  rw [hpool, ptsToBytes_eq]

/-- Split a `.bss` worker stack `ptsToBytes stackBase (.own 1) (List.replicate totalLen 0#8)`
    into unused lower bytes `[stackBase, stackBase + (totalLen - frameBytes))` and an active
    top frame `[stackBase + totalLen - frameBytes, stackBase + totalLen)` ready for a cloned
    worker thread initialized with `sp = stackBase + BitVec.ofNat 64 totalLen`. -/
theorem workerStack_split {Extra : Nat → Iris.GFunctor}
    (stackBase : BitVec 64) (totalLen frameBytes : Nat)
    (hfit : frameBytes ≤ totalLen) (hlen : totalLen ≤ 2 ^ 64) :
    ptsToBytes (Extra := Extra) stackBase (.own 1) (List.replicate totalLen 0#8) =
      iprop(ptsToBytes stackBase (.own 1) (List.replicate (totalLen - frameBytes) 0#8) ∗
            ptsToBytes ((stackBase + BitVec.ofNat 64 totalLen) - BitVec.ofNat 64 frameBytes) (.own 1)
              (List.replicate frameBytes 0#8)) := by
  have hsum : totalLen = (totalLen - frameBytes) + frameBytes := by omega
  have haddr : stackBase + BitVec.ofNat 64 (totalLen - frameBytes) =
      (stackBase + BitVec.ofNat 64 totalLen) - BitVec.ofNat 64 frameBytes := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  conv => lhs; rw [hsum]
  rw [ptsToBytes_replicate_split stackBase (.own 1) 0#8 (totalLen - frameBytes) frameBytes (by omega),
      haddr]

/-- Specialized 4096-byte worker stack splitter for a 4 KiB `.bss` stack buffer
    (`uint8_t worker_stack[4096] __attribute__((aligned(16)))`): splits
    `ptsToBytes stackBase (.own 1) (List.replicate 4096 0#8)` at `top = stackBase + 4096#64`
    into lower slack and an active upper frame of `frameBytes ≤ 4096` zero bytes. -/
theorem workerStack_split_4096 {Extra : Nat → Iris.GFunctor}
    (stackBase : BitVec 64) (frameBytes : Nat) (hfit : frameBytes ≤ 4096) :
    ptsToBytes (Extra := Extra) stackBase (.own 1) (List.replicate 4096 0#8) =
      iprop(ptsToBytes stackBase (.own 1) (List.replicate (4096 - frameBytes) 0#8) ∗
            ptsToBytes ((stackBase + 4096#64) - BitVec.ofNat 64 frameBytes) (.own 1)
              (List.replicate frameBytes 0#8)) :=
  workerStack_split stackBase 4096 frameBytes hfit (by decide)

/-! ## 6. `ptsToBytes` Wrappers for `SYS_read` on `stdin` -/

/-- Mode-polymorphic CPS step rule for `SYS_read` (`63`) on `stdin` (`fd = 0`) into a
    `ptsToBytes` writable byte buffer. -/
theorem wpModeStop_read_stdin_ptsToBytes {Extra : Nat → Iris.GFunctor}
    {m : WpMode} {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc buf : BitVec 64} {rb : MachineRegs}
    {rem oldBuf : List (BitVec 8)} {r : ExclRes} {P F : MtIPropFor Extra}
    (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hbuf : rb.x1 = buf)
    (hcnt_le : rb.x2.toNat ≤ oldBuf.length)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT)
    (hzero : oldBuf = [] → buf.toNat ≤ USER_VA_LIMIT)
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗
                        regsOwnAt tid rb ∗
                        ownMtFrag (atTid tid (fragStdin rem)) ∗
                        ptsToBytes buf (.own 1) oldBuf ∗
                        exclMonAt tid r ∗
                        erasedTrace ∗ F))
    (hcont :
      let chunk := rem.take rb.x2.toNat
      iprop(regsOwnAt tid { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
            ownMtFrag (atTid tid (fragStdin (rem.drop chunk.length))) ∗
            ptsToBytes buf (.own 1) (chunk ++ oldBuf.drop chunk.length) ∗
            exclMonAt tid none ∗ F) ⊢
        wpModeStop m prog stop tid E (pc + 4#64)) :
    P ⊢ wpModeStop m prog stop tid E pc := by
  dsimp only at hcont
  rw [ptsToBytes_eq_atTid tid] at hsplit hcont
  exact wpModeStop_read_stdin hsvc halign hnr hfd hbuf hcnt_le hmax hzero hsplit hcont

/-- Partial-correctness CPS step rule for `SYS_read` (`63`) on `stdin` (`fd = 0`) into a
    `ptsToBytes` writable byte buffer. -/
theorem wpStop_read_stdin_ptsToBytes {Extra : Nat → Iris.GFunctor}
    {prog : Arm64.Program}
    {stop : MtState → List Arm64.Effect → Prop}
    {tid : Tid} {E : CoPset} {pc buf : BitVec 64} {rb : MachineRegs}
    {rem oldBuf : List (BitVec 8)} {r : ExclRes} {P F : MtIPropFor Extra}
    (hsvc : prog.svc = Syscall.standard)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hbuf : rb.x1 = buf)
    (hcnt_le : rb.x2.toNat ≤ oldBuf.length)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT)
    (hzero : oldBuf = [] → buf.toNat ≤ USER_VA_LIMIT)
    (hsplit : P ⊢ iprop(codeWord pc svc0WordU ∗
                        regsOwnAt tid rb ∗
                        ownMtFrag (atTid tid (fragStdin rem)) ∗
                        ptsToBytes buf (.own 1) oldBuf ∗
                        exclMonAt tid r ∗
                        erasedTrace ∗ F))
    (hcont :
      let chunk := rem.take rb.x2.toNat
      iprop(regsOwnAt tid { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
            ownMtFrag (atTid tid (fragStdin (rem.drop chunk.length))) ∗
            ptsToBytes buf (.own 1) (chunk ++ oldBuf.drop chunk.length) ∗
            exclMonAt tid none ∗ F) ⊢
        wpStop prog stop tid E (pc + 4#64)) :
    P ⊢ wpStop prog stop tid E pc := by
  dsimp only at hcont
  rw [ptsToBytes_eq_atTid tid] at hsplit hcont
  exact wpStop_read_stdin hsvc halign hnr hfd hbuf hcnt_le hmax hzero hsplit hcont

end

end ProofLib.Arm64.Concurrent.Lib
