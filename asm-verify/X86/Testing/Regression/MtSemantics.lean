/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import X86.Trusted.Process

/-!
# Multi-Threaded Operational Semantics Regression Tests (`X86.Testing.Regression.MtSemantics`)

- **Layer / Role**: Untrusted semantics regression tests (`Role::Test`, `0` TCB edits).
- **Coverage**:
  1. `MtState.ofSingle` / `toThreadSingle` / `applyThreadSingle` roundtrips, `procStatus`, and
     `toLinuxOsState`.
  2. `MtCloneStep` (`__NR_clone = 56`): valid thread spawn (`0x50f00`), `CLONE_SETTLS` canonical vs
     non-canonical `-EPERM`, `CLONE_PARENT_SETTID` (valid write, unmapped `-EFAULT`, page-straddling
     fail-closed `.Exception`), `CLONE_CHILD_CLEARTID`, transient `-EAGAIN`/`-ENOMEM` &
     `PID_MAX_LIMIT`, and unsupported-flag `.Exception` trap.
  3. `MtExitThreadStep` (`__NR_exit = 60`): non-last thread exit (`*clearChildTid := 0`,
     `groupExit = none`, `mtStepEffects` suppression), last-thread exit (`groupExit = some`), and
     page-straddling `clearChildTid` fail-closed vs last-thread skip.
  4. `MtExitGroupStep` (`__NR_exit_group = 231`): immediate `groupExit` with sibling threads live.
  5. `MtFutexStep` (`__NR_futex = 202`): `FUTEX_WAIT[_BITSET]`, `FUTEX_WAKE[_BITSET]`,
     `FUTEX_REQUEUE`, `FUTEX_CMP_REQUEUE`, `FUTEX_WAKE_OP`, `MtStep.futex_spurious_wake`, and
     `MtStep.futex_deadlock_stutter` non-reachability witness.
  6. Multi-thread interleaving `MtSteps` witnesses for atomic `LOCK XADD` and `LOCK CMPXCHG`.
  7. `SYS_gettid` (`186`), `SYS_set_tid_address` (`218`), and `SYS_sched_yield` (`24`) via
     `MtStep.exec_svc` under `Program.pureMem`.
-/

set_option autoImplicit false

namespace X86.Testing.Regression.MtSemantics

open AsmCore X86 X86.Process

private def codeBase : BitVec 64 := 0x400000#64
private def dataBase : BitVec 64 := 0x10000#64

/-- Single RW page `[0x10000, 0x11000)`; `0x11000` is unmapped. -/
private def oneRwPageMem : Memory := Mem.mapZero Mem.empty dataBase 0x1000

/-- Overlay read-execute instruction bytes at `[base, base + bs.length)` onto `m`. -/
private def mapRxBytes (m : Memory) (base : BitVec 64) (bs : List (BitVec 8)) : Memory :=
  ⟨fun a =>
    let off := (a - base).toNat
    if h : off < bs.length then
      some (some (AsmCore.Perm.rx, AsmCore.VmMeta.defaultMeta), bs[off])
    else m.cells a⟩

private def syscallBytes : List (BitVec 8) := [0x0F#8, 0x05#8]
private def lockXaddBytes : List (BitVec 8) := [0xF0#8, 0x0F#8, 0xC1#8, 0x07#8]
private def lockCmpxchgBytes : List (BitVec 8) := [0xF0#8, 0x0F#8, 0xB1#8, 0x0F#8]

private def mkMs1 (mem : Memory) (tid : Tid) (ts : ThreadState) : MtState :=
  { shared := { mem := mem }, threads := fun t => if t == tid then some ts else none }

private def mkMs2 (mem : Memory) (ts1 ts2 : ThreadState) : MtState :=
  { shared := { mem := mem }
    threads := fun t => if t == 1 then some ts1 else if t == 2 then some ts2 else none }

private def mkMs3 (mem : Memory) (ts1 ts2 ts3 : ThreadState) : MtState :=
  { shared := { mem := mem }
    threads := fun t =>
      if t == 1 then some ts1 else if t == 2 then some ts2 else if t == 3 then some ts3 else none }

private abbrev execThreadPure (ms : MtState) (tid : Tid) (ts : ThreadState)
    (inst : Instr) (len : Nat) : MtState :=
  ms.applyThreadSingle tid ts (execInstPure inst len (ms.toThreadSingle ts)).state

private theorem agrees_refl (res : EvalResult AsmCore.LinuxOsState AsmCore.LinuxVmMeta) :
    res.Agrees res.state :=
  ⟨fun _ _ => by split <;> rfl, rfl, rfl, rfl, rfl,
   ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem valid_straddle_false : validUserWrite4Addr oneRwPageMem 0x10ffe#64 = false := by decide
private theorem partial_straddle_true : partialUserWrite4Addr oneRwPageMem 0x10ffe#64 = true := by decide

/-- Regression: 4-byte `put_user` straddling `X86_USER_VA_LIMIT` (`addr = X86_USER_VA_LIMIT - 2`
    with writable bytes below the limit) is rejected by `validUserWrite4Addr` and flagged as a
    partial write by `partialUserWrite4Addr` (matching ARM64 per-byte checks). -/
private def vaBoundaryRwMem : Memory :=
  Mem.mapZero Mem.empty (X86_USER_VA_LIMIT - 0x1000#64) 0x1000

private theorem valid_va_boundary_straddle_false :
    validUserWrite4Addr vaBoundaryRwMem (X86_USER_VA_LIMIT - 2#64) = false := by decide

private theorem partial_va_boundary_straddle_true :
    partialUserWrite4Addr vaBoundaryRwMem (X86_USER_VA_LIMIT - 2#64) = true := by decide

/-- Regression: a `lazyFree` writable byte inside `[addr, addr + 4)` still has raw `.w` perm and
    is flagged by `partialUserWrite4Addr` even when `canWrite` fails on the remaining bytes. -/
private def lazyFreePageMem : Memory :=
  ⟨fun a =>
    if 0x10000 ≤ a.toNat ∧ a.toNat < 0x11000 then
      some (some (AsmCore.Perm.rw, { lazyFree := true, anon := true }), 0#8)
    else none⟩

private theorem partial_lazy_free_straddle_true :
    partialUserWrite4Addr lazyFreePageMem 0x10ffe#64 = true := by decide

/-! ## 1. `MtState` Roundtrip, `procStatus`, & `toLinuxOsState` -/

theorem mtState_ofSingle_roundtrip (s : X86.State) :
    (MtState.ofSingle s).threads mainTid = some (ThreadState.ofSingle s) ∧
    (∀ tid, tid ≠ mainTid → (MtState.ofSingle s).threads tid = none) ∧
    (MtState.ofSingle s).toThreadSingle (ThreadState.ofSingle s) = s ∧
    (MtState.ofSingle s).procStatus = s.status ∧
    (MtState.ofSingle s).toLinuxOsState = s.os := by
  refine ⟨rfl, fun tid hne => by simp [MtState.ofSingle, hne], ?_, ?_, ?_⟩
  · cases s; rfl
  · unfold MtState.procStatus MtState.ofSingle SharedState.ofSingle; cases s.status <;> rfl
  · cases s; rfl

theorem mtState_applyThreadSingle_preserves_and_propagates
    (ms : MtState) (ts1 ts2 : ThreadState) (sRun sExit : X86.State)
    (h2 : ms.threads 2 = some ts2) (hge : ms.shared.groupExit = none)
    (hrun : sRun.status = .Running) (hexit : sExit.status = .Exited 9#64) :
    let msRun := ms.applyThreadSingle 1 ts1 sRun
    let msExit := ms.applyThreadSingle 1 ts1 sExit
    msRun.threads 2 = some ts2 ∧
    (msRun.threads 1).map (·.clearChildTid) = some ts1.clearChildTid ∧
    (msRun.threads 1).map (·.futexWait) = some none ∧
    msRun.procStatus = .Running ∧
    msRun.toThreadSingle ((msRun.threads 1).getD {}) = sRun ∧
    msExit.shared.groupExit = some (.Exited 9#64) ∧
    msExit.procStatus = .Exited 9#64 := by
  dsimp only
  refine ⟨by simp [MtState.applyThreadSingle, h2], by simp [MtState.applyThreadSingle],
    by simp [MtState.applyThreadSingle],
    by simp [MtState.procStatus, MtState.applyThreadSingle, hrun, hge],
    by cases sRun; simp [MtState.toThreadSingle, MtState.applyThreadSingle],
    by simp [MtState.applyThreadSingle, hexit],
    by simp [MtState.procStatus, MtState.applyThreadSingle, hexit]⟩

/-! ## 2. `MtCloneStep` (`__NR_clone = 56`) -/

private def cloneSpawnStack : BitVec 64 := 0x20ff0#64
private def cloneSpawnTs : ThreadState :=
  { regs := (RegFile.empty.set .rdi 0x50f00#64).set .rsi cloneSpawnStack, rip := codeBase }

theorem clone_valid_spawn_thread :
    0x50f00#64 = (CLONE_THREAD_REQUIRED ||| CLONE_SYSVSEM) ∧
    ∃ ms', MtCloneStep (mkMs1 oneRwPageMem mainTid cloneSpawnTs) mainTid cloneSpawnTs 2 ms' ∧
      (ms'.threads mainTid).map (fun p => (p.regs.get .rax, p.rip)) =
        some (42#64, codeBase + 2#64) ∧
      (ms'.threads 42).map (fun c => (c.regs.get .rax, c.regs.get .rsp, c.rip, c.status, c.futexWait)) =
        some (0#64, cloneSpawnStack, codeBase + 2#64, .Running, none) := by
  refine ⟨by decide, ?_⟩
  let ms := mkMs1 oneRwPageMem mainTid cloneSpawnTs
  let parentTs := cloneSpawnTs.syscallRet 42#64 (codeBase + 2#64) 0#64 0#64
  let childTs : ThreadState := {
    cloneSpawnTs with
    regs := (((cloneSpawnTs.regs.set .rsp cloneSpawnStack).set .rax 0#64).set .rcx 0#64).set .r11 0#64
    rip := codeBase + 2#64, status := .Running, sigAltStack := {}, sigPending := 0#64
    clearChildTid := none, futexWait := none }
  refine ⟨{ shared := ms.shared
            threads := fun t => if t == 42 then some childTs else if t == mainTid then some parentTs else ms.threads t }, ?_, rfl, rfl⟩
  unfold MtCloneStep
  refine ⟨0#64, 0#64, Or.inr ⟨42, by decide, by decide, by decide, ?_, 0#64, 0#64, rfl⟩⟩
  intro ts' h; simp [mkMs1, mainTid] at h

private def cloneTlsGoodTs : ThreadState :=
  { regs := (RegFile.empty.set .rdi (CLONE_THREAD_REQUIRED ||| CLONE_SETTLS)).set .r8 0x20000#64
    rip := codeBase, fsBase := 0x1000#64 }
private def cloneTlsBadTs : ThreadState :=
  { regs := (RegFile.empty.set .rdi (CLONE_THREAD_REQUIRED ||| CLONE_SETTLS)).set .r8 X86_USER_VA_LIMIT
    rip := codeBase }

theorem clone_settls_valid_and_noncanonical :
    (∃ ms', MtCloneStep (mkMs1 oneRwPageMem mainTid cloneTlsGoodTs) mainTid cloneTlsGoodTs 2 ms' ∧
      (ms'.threads 2).map (·.fsBase) = some 0x20000#64 ∧
      (ms'.threads mainTid).map (·.fsBase) = some 0x1000#64) ∧
    (∀ ms', MtCloneStep (mkMs1 oneRwPageMem mainTid cloneTlsBadTs) mainTid cloneTlsBadTs 2 ms' →
      (ms'.threads mainTid).map (fun p => (p.regs.get .rax, p.rip)) =
        some (-EPERM, codeBase + 2#64) ∧
      ms'.threads 2 = none) := by
  constructor
  · let ms := mkMs1 oneRwPageMem mainTid cloneTlsGoodTs
    let parentTs := cloneTlsGoodTs.syscallRet 2#64 (codeBase + 2#64) 0#64 0#64
    let childTs : ThreadState := {
      cloneTlsGoodTs with
      regs := ((cloneTlsGoodTs.regs.set .rax 0#64).set .rcx 0#64).set .r11 0#64
      rip := codeBase + 2#64, fsBase := 0x20000#64, status := .Running
      sigAltStack := {}, sigPending := 0#64, clearChildTid := none, futexWait := none }
    refine ⟨{ shared := ms.shared
              threads := fun t => if t == 2 then some childTs else if t == mainTid then some parentTs else ms.threads t }, ?_, rfl, rfl⟩
    unfold MtCloneStep
    refine ⟨0#64, 0#64, Or.inr ⟨2, by decide, by decide, by decide, ?_, 0#64, 0#64, rfl⟩⟩
    intro ts' h; simp [mkMs1, mainTid] at h
  · intro ms' h; unfold MtCloneStep at h; rcases h with ⟨_, _, hms'⟩; rw [hms']; exact ⟨rfl, rfl⟩

private def cloneTidTs (ptid : BitVec 64) : ThreadState :=
  let flags := CLONE_THREAD_REQUIRED ||| CLONE_PARENT_SETTID ||| CLONE_CHILD_CLEARTID
  { regs := ((RegFile.empty.set .rdi flags).set .rdx ptid).set .r10 (dataBase + 8#64), rip := codeBase }

theorem clone_parent_settid_and_child_cleartid :
    (∃ ms', MtCloneStep (mkMs1 oneRwPageMem mainTid (cloneTidTs dataBase)) mainTid (cloneTidTs dataBase) 2 ms' ∧
      ms'.shared.mem.read32 dataBase = 2#32 ∧
      (ms'.threads 2).map (·.clearChildTid) = some (some (dataBase + 8#64)) ∧
      (ms'.threads mainTid).map (·.clearChildTid) = some none) ∧
    (∃ ms', MtCloneStep (mkMs1 oneRwPageMem mainTid (cloneTidTs 0#64)) mainTid (cloneTidTs 0#64) 2 ms' ∧
      (ms'.threads mainTid).map (·.regs.get .rax) = some 2#64 ∧
      (ms'.threads 2).map (·.regs.get .rax) = some 0#64 ∧
      ms'.shared.mem = oneRwPageMem) ∧
    (∃ ms', MtCloneStep (mkMs1 oneRwPageMem mainTid (cloneTidTs 0x10ffe#64)) mainTid (cloneTidTs 0x10ffe#64) 2 ms' ∧
      ms'.shared.groupExit = some (.Exception "unmodeled partial-fault 4-byte user write")) := by
  refine ⟨?_, ?_, ?_⟩
  · let ts := cloneTidTs dataBase
    let ms := mkMs1 oneRwPageMem mainTid ts
    let parentTs := ts.syscallRet 2#64 (codeBase + 2#64) 0#64 0#64
    let childTs : ThreadState := {
      ts with
      regs := ((ts.regs.set .rax 0#64).set .rcx 0#64).set .r11 0#64
      rip := codeBase + 2#64, status := .Running, sigAltStack := {}, sigPending := 0#64
      clearChildTid := some (dataBase + 8#64), futexWait := none }
    refine ⟨{ shared := { ms.shared with mem := oneRwPageMem.writeBytes dataBase (leBytes32 2#32) }
              threads := fun t => if t == 2 then some childTs else if t == mainTid then some parentTs else ms.threads t }, ?_, by decide, rfl, rfl⟩
    unfold MtCloneStep
    refine ⟨0#64, 0#64, Or.inr ⟨2, by decide, by decide, by decide, ?_, 0#64, 0#64, rfl⟩⟩
    intro ts' h; simp [mkMs1, mainTid] at h
  · let ts := cloneTidTs 0#64
    let ms := mkMs1 oneRwPageMem mainTid ts
    let parentTs := ts.syscallRet 2#64 (codeBase + 2#64) 0#64 0#64
    let childTs : ThreadState := {
      ts with
      regs := ((ts.regs.set .rax 0#64).set .rcx 0#64).set .r11 0#64
      rip := codeBase + 2#64, status := .Running, sigAltStack := {}, sigPending := 0#64
      clearChildTid := some (dataBase + 8#64), futexWait := none }
    refine ⟨{ shared := ms.shared
              threads := fun t => if t == 2 then some childTs else if t == mainTid then some parentTs else ms.threads t }, ?_, rfl, rfl, rfl⟩
    unfold MtCloneStep
    refine ⟨0#64, 0#64, Or.inr ⟨2, by decide, by decide, by decide, ?_, 0#64, 0#64, rfl⟩⟩
    intro ts' h; simp [mkMs1, mainTid] at h
  · let ts := cloneTidTs 0x10ffe#64
    let ms := mkMs1 oneRwPageMem mainTid ts
    refine ⟨ms.applyThreadSingle mainTid ts
      ((ms.toThreadSingle ts).setStatus (.Exception "unmodeled partial-fault 4-byte user write")),
      ?_, rfl⟩
    unfold MtCloneStep
    refine ⟨0#64, 0#64, Or.inr ⟨2, by decide, by decide, by decide, ?_, rfl⟩⟩
    intro ts' h; simp [mkMs1, mainTid] at h

private def cloneMinTs : ThreadState :=
  { regs := RegFile.empty.set .rdi CLONE_THREAD_REQUIRED, rip := codeBase }
private def cloneForkTs : ThreadState :=
  { regs := RegFile.empty.set .rdi 0#64, rip := codeBase }
private def cloneExtraFlagTs : ThreadState :=
  -- `0x01000000` = `CLONE_CHILD_SETTID` (unmodeled flag bit outside `CLONE_SUPPORTED_MASK`).
  { regs := RegFile.empty.set .rdi (CLONE_THREAD_REQUIRED ||| 0x01000000#64), rip := codeBase }

theorem clone_transient_failure_and_unsupported_flags :
    let msFull : MtState := {
      shared := { mem := oneRwPageMem }
      threads := fun t => if decide (0 < t ∧ t < X86.Process.PID_MAX_LIMIT) then some cloneMinTs else none
    }
    (∃ ms', MtCloneStep (mkMs1 oneRwPageMem mainTid cloneMinTs) mainTid cloneMinTs 2 ms' ∧
      (ms'.threads mainTid).map (·.regs.get .rax) = some (-EAGAIN)) ∧
    (∃ ms', MtCloneStep (mkMs1 oneRwPageMem mainTid cloneMinTs) mainTid cloneMinTs 2 ms' ∧
      (ms'.threads mainTid).map (·.regs.get .rax) = some (-ENOMEM)) ∧
    (∀ ms', MtCloneStep msFull mainTid cloneMinTs 2 ms' →
      ((ms'.threads mainTid).map (·.regs.get .rax) = some (-EAGAIN) ∨
       (ms'.threads mainTid).map (·.regs.get .rax) = some (-ENOMEM))) ∧
    (∀ ms', MtCloneStep (mkMs1 oneRwPageMem mainTid cloneForkTs) mainTid cloneForkTs 2 ms' →
      ms'.shared.groupExit = some (.Exception "unmodeled clone flags")) ∧
    (∀ ms', MtCloneStep (mkMs1 oneRwPageMem mainTid cloneExtraFlagTs) mainTid cloneExtraFlagTs 2 ms' →
      ms'.shared.groupExit = some (.Exception "unmodeled clone flags")) := by
  dsimp only
  let msFull : MtState := {
    shared := { mem := oneRwPageMem }
    threads := fun t => if decide (0 < t ∧ t < X86.Process.PID_MAX_LIMIT) then some cloneMinTs else none
  }
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(mkMs1 oneRwPageMem mainTid cloneMinTs).setThread mainTid
        (cloneMinTs.syscallRet (-EAGAIN) (codeBase + 2#64) 0#64 0#64), ?_, rfl⟩
    unfold MtCloneStep; exact ⟨0#64, 0#64, Or.inl ⟨-EAGAIN, Or.inl rfl, rfl⟩⟩
  · refine ⟨(mkMs1 oneRwPageMem mainTid cloneMinTs).setThread mainTid
        (cloneMinTs.syscallRet (-ENOMEM) (codeBase + 2#64) 0#64 0#64), ?_, rfl⟩
    unfold MtCloneStep; exact ⟨0#64, 0#64, Or.inl ⟨-ENOMEM, Or.inr rfl, rfl⟩⟩
  · intro ms' h; unfold MtCloneStep at h
    rcases h with ⟨rcxP, r11P, ⟨err, herr, rfl⟩ | ⟨childTid, hne0, _, hlt, hfree, _⟩⟩
    · rcases herr with rfl | rfl
      · exact Or.inl (by simp [MtState.setThread, ThreadState.syscallRet, RegFile.get, RegFile.set])
      · exact Or.inr (by simp [MtState.setThread, ThreadState.syscallRet, RegFile.get, RegFile.set])
    · exfalso; exact hfree cloneMinTs (by simp [Nat.pos_of_ne_zero hne0, hlt]) rfl
  · intro ms' h; unfold MtCloneStep at h; rw [h]; rfl
  · intro ms' h; unfold MtCloneStep at h; rw [h]; rfl

theorem clone_existential_reuse_and_exclusivity :
    let tsLive : ThreadState := { status := .Running }
    let tsExited : ThreadState := { status := .Exited 0#64 }
    let ms : MtState := {
      shared := { mem := oneRwPageMem }
      threads := fun t =>
        if t == mainTid then some cloneMinTs
        else if t == 3 then some tsLive
        else if t == 7 then some tsExited
        else none
    }
    (∃ ms', MtCloneStep ms mainTid cloneMinTs 2 ms' ∧
      (ms'.threads mainTid).map (·.regs.get .rax) = some 7#64 ∧
      (ms'.threads 7).map (·.status) = some .Running) ∧
    (∀ ms', MtCloneStep ms mainTid cloneMinTs 2 ms' →
      (ms'.threads mainTid).map (·.regs.get .rax) ≠ some 0#64 ∧
      (ms'.threads mainTid).map (·.regs.get .rax) ≠ some 1#64 ∧
      (ms'.threads mainTid).map (·.regs.get .rax) ≠ some 3#64 ∧
      (ms'.threads mainTid).map (·.regs.get .rax) ≠ some (BitVec.ofNat 64 X86.Process.PID_MAX_LIMIT)) := by
  dsimp only
  let tsLive : ThreadState := { status := .Running }
  let tsExited : ThreadState := { status := .Exited 0#64 }
  let ms : MtState := {
    shared := { mem := oneRwPageMem }
    threads := fun t =>
      if t == mainTid then some cloneMinTs
      else if t == 3 then some tsLive
      else if t == 7 then some tsExited
      else none
  }
  constructor
  · let parentTs := cloneMinTs.syscallRet 7#64 (codeBase + 2#64) 0#64 0#64
    let childTs : ThreadState := {
      cloneMinTs with
      regs := ((cloneMinTs.regs.set .rax 0#64).set .rcx 0#64).set .r11 0#64
      rip := codeBase + 2#64, status := .Running, sigAltStack := {}, sigPending := 0#64
      clearChildTid := none, futexWait := none }
    refine ⟨{ shared := ms.shared
              threads := fun t => if t == 7 then some childTs else if t == mainTid then some parentTs else ms.threads t },
      ?_, rfl, rfl⟩
    unfold MtCloneStep
    refine ⟨0#64, 0#64, Or.inr ⟨7, by decide, by decide, by decide, ?_, 0#64, 0#64, rfl⟩⟩
    intro ts' h; simp [mainTid] at h; subst h; decide
  · intro ms' h; unfold MtCloneStep at h
    rcases h with ⟨rcxP, r11P, ⟨err, herr, rfl⟩ | ⟨childTid, hne0, hneMain, hlt, hfree, rcxC, r11C, rfl⟩⟩
    · rcases herr with rfl | rfl <;>
        refine ⟨by simp [MtState.setThread, ThreadState.syscallRet, RegFile.get, RegFile.set]; decide,
                by simp [MtState.setThread, ThreadState.syscallRet, RegFile.get, RegFile.set]; decide,
                by simp [MtState.setThread, ThreadState.syscallRet, RegFile.get, RegFile.set]; decide,
                by simp [MtState.setThread, ThreadState.syscallRet, RegFile.get, RegFile.set]; decide⟩
    · have hne1 : (mainTid == childTid) = false := beq_eq_false_iff_ne.mpr (Ne.symm hneMain)
      have hne3 : childTid ≠ 3 := fun heq => by subst heq; exact hfree tsLive rfl rfl
      have hmod : childTid % 2 ^ 64 = childTid := Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))
      simp only [hne1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        Option.map_some, ThreadState.syscallRet, RegFile.get, RegFile.set]
      have hne_bv : ∀ k : Nat, k < 2 ^ 64 → childTid ≠ k →
          some (BitVec.ofNat 64 childTid) ≠ some (BitVec.ofNat 64 k) := by
        intro k hk hnek heq
        have hnat := congrArg (fun o => o.map BitVec.toNat) heq
        simp only [Option.map_some, BitVec.toNat_ofNat, hmod, Nat.mod_eq_of_lt hk] at hnat
        exact hnek (Option.some.inj hnat)
      refine ⟨hne_bv 0 (by decide) hne0, hne_bv 1 (by decide) hneMain, hne_bv 3 (by decide) hne3,
              hne_bv X86.Process.PID_MAX_LIMIT (by decide) (Nat.ne_of_lt hlt)⟩

/-! ## 3. `MtExitThreadStep` (`__NR_exit = 60`) -/

private def exitMem : Memory :=
  (mapRxBytes oneRwPageMem codeBase syscallBytes).writeBytes dataBase (leBytes32 2#32)
private def exitTs1 : ThreadState :=
  { regs := (RegFile.empty.set .rax __NR_exit).set .rdi 0x107#64
    rip := codeBase, clearChildTid := some dataBase }
private def exitTs2 : ThreadState := { rip := codeBase }

theorem exit_nonlast_and_last_thread :
    (∀ ms', MtExitThreadStep (mkMs2 exitMem exitTs1 exitTs2) 1 exitTs1 ms' →
      ms'.shared.groupExit = none ∧
      (ms'.threads 1).map (·.status) = some (.Exited 7#64) ∧
      ms'.threads 2 = some exitTs2 ∧
      ms'.shared.mem.read32 dataBase = 0#32 ∧
      mtStepEffects Program.pureMem (mkMs2 exitMem exitTs1 exitTs2) 1 ms' =
        [.pc codeBase, .svcObs __NR_exit [0x107#64], .memWrite dataBase 4, .varTime]) ∧
    (∀ ms', MtExitThreadStep (mkMs1 exitMem 1 exitTs1) 1 exitTs1 ms' →
      ms'.shared.groupExit = some (.Exited 7#64) ∧
      ms'.procStatus = .Exited 7#64 ∧
      (ms'.threads 1).map (·.status) = some (.Exited 7#64)) := by
  have hvalid : validUserWrite4Addr exitMem dataBase = true := by decide
  constructor
  · intro ms' h; unfold MtExitThreadStep at h; rcases h with ⟨isLast, hisLast, hms'⟩
    have hnotLast : ¬(mkMs2 exitMem exitTs1 exitTs2).noOtherLiveThreads 1 :=
      fun hno => hno 2 exitTs2 (by decide) rfl rfl
    have hisF : isLast = false := by
      cases isLast with | false => rfl | true => exact False.elim (hnotLast (hisLast.mp rfl))
    subst hisF
    simp only [mkMs2, exitTs1, hvalid, Bool.not_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] at hms'
    rcases hms' with ⟨woken, wokenRcx, wokenR11, _, _, hwoken, hms'⟩
    have hw0 : woken = [] := by
      cases woken with
      | nil => rfl
      | cons wt rest =>
        rcases hwoken wt (by simp) with ⟨hne1, wts, hth, _, hfw, _⟩
        by_cases h2 : wt = 2
        · subst h2; simp [exitTs2] at hth; subst hth; simp at hfw
        · simp [hne1, h2] at hth
    subst hw0; rw [hms']
    refine ⟨rfl, rfl, rfl, by dsimp only; decide, ?_⟩
    unfold mtStepEffects; simp only [mkMs2, exitTs1, List.not_mem_nil, beq_self_eq_true, ↓reduceIte]
    decide
  · intro ms' h; unfold MtExitThreadStep at h; rcases h with ⟨isLast, hisLast, hms'⟩
    have hLast : (mkMs1 exitMem 1 exitTs1).noOtherLiveThreads 1 := fun t _ hne ht => by
      simp [mkMs1, hne] at ht
    have hisT : isLast = true := hisLast.mpr hLast
    subst hisT
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hms'
    rw [hms']; exact ⟨rfl, rfl, rfl⟩

private def straddleExitTs : ThreadState := { clearChildTid := some 0x10ffe#64 }

theorem exit_straddling_ctid_nonlast_fails_closed_last_succeeds :
    (∀ ms', MtExitThreadStep (mkMs2 oneRwPageMem straddleExitTs {}) 1 straddleExitTs ms' →
      ms'.shared.groupExit = some (.Exception "unmodeled partial-fault 4-byte user write")) ∧
    (∀ ms', MtExitThreadStep (mkMs1 oneRwPageMem 1 straddleExitTs) 1 straddleExitTs ms' →
      ms'.shared.groupExit = some (.Exited 0#64)) := by
  constructor
  · intro ms' h; unfold MtExitThreadStep at h; rcases h with ⟨isLast, hisLast, hms'⟩
    have hnotLast : ¬(mkMs2 oneRwPageMem straddleExitTs {}).noOtherLiveThreads 1 :=
      fun hno => hno 2 {} (by decide) rfl rfl
    have hisF : isLast = false := by
      cases isLast with | false => rfl | true => exact False.elim (hnotLast (hisLast.mp rfl))
    subst hisF
    simp only [mkMs2, straddleExitTs, valid_straddle_false, partial_straddle_true,
      Bool.not_false, Bool.and_self, ↓reduceIte] at hms'
    rw [hms']; rfl
  · intro ms' h; unfold MtExitThreadStep at h; rcases h with ⟨isLast, hisLast, hms'⟩
    have hLast : (mkMs1 oneRwPageMem 1 straddleExitTs).noOtherLiveThreads 1 := fun t _ hne ht => by
      simp [mkMs1, hne] at ht
    have hisT : isLast = true := hisLast.mpr hLast
    subst hisT
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hms'
    rw [hms']; rfl

/-! ## 4. `MtExitGroupStep` (`__NR_exit_group = 231`) -/

private def exitGroupTs1 : ThreadState :=
  { regs := (RegFile.empty.set .rax __NR_exit_group).set .rdi 0x22a#64, rip := codeBase }

theorem exit_group_terminates_immediately_with_sibling_live :
    ∀ ms', MtExitGroupStep (mkMs2 oneRwPageMem exitGroupTs1 exitTs2) 1 exitGroupTs1 ms' →
      ms'.shared.groupExit = some (.Exited 0x2a#64) ∧
      ms'.procStatus = .Exited 0x2a#64 ∧
      (ms'.threads 1).map (·.status) = some (.Exited 0x2a#64) := by
  intro ms' h; unfold MtExitGroupStep at h; rw [h]; exact ⟨rfl, rfl, rfl⟩

/-! ## 5. `MtFutexStep` (`__NR_futex = 202`), Spurious Wake, & Deadlock Stutter -/

private theorem futexKeyCheck_eq_ok {vaLim : Nat} {mem : Memory} {uaddr : BitVec 64}
    {isPrivate requireWrite : Bool}
    (h : futexKeyCheck vaLim mem uaddr isPrivate requireWrite = .ok ()) :
    futexKeyCheck vaLim mem uaddr isPrivate requireWrite = .ok () := h

private theorem futexWakeOpDecode_eq {v : BitVec 32}
    {res : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32}
    (h : futexWakeOpDecode v = res) : futexWakeOpDecode v = res := h

private theorem futexWakeOpCompute_eq {opCode oldVal oparg : BitVec 32}
    {res : Option (BitVec 32)}
    (h : futexWakeOpCompute opCode oldVal oparg = res) :
    futexWakeOpCompute opCode oldVal oparg = res := h

private theorem futexWakeOpCmp_eq {cmpCode oldVal cmparg : BitVec 32} {res : Option Bool}
    (h : futexWakeOpCmp cmpCode oldVal cmparg = res) :
    futexWakeOpCmp cmpCode oldVal cmparg = res := h

private def FUTEX_WAIT_PRIVATE : BitVec 32 := 128#32
private def futexMem : Memory := oneRwPageMem.writeBytes dataBase (leBytes32 5#32)
private def futexWaitTs (val : BitVec 64) : ThreadState :=
  { regs := (((RegFile.empty.set .rdi dataBase).set .rsi (FUTEX_WAIT_PRIVATE.zeroExtend 64)).set .rdx val).set .r10 0#64
    rip := codeBase }
private def futexWakeTs : ThreadState :=
  { regs := ((RegFile.empty.set .rdi dataBase).set .rsi (FUTEX_WAKE_PRIVATE.zeroExtend 64)).set .rdx 1#64
    rip := codeBase }

theorem futex_wait_mismatch_park_and_wake :
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 (futexWaitTs 9#64)) 1 (futexWaitTs 9#64) 2 ms' →
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (-EAGAIN, codeBase + 2#64, none)) ∧
    (∃ msParked msWoken,
      MtFutexStep (mkMs2 futexMem (futexWaitTs 5#64) futexWakeTs) 1 (futexWaitTs 5#64) 2 msParked ∧
      (msParked.threads 1).map (fun t => (t.rip, t.futexWait)) =
        some (codeBase + 2#64, some dataBase) ∧
      MtFutexStep msParked 2 futexWakeTs 2 msWoken ∧
      (msWoken.threads 1).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (0#64, codeBase + 2#64, none) ∧
      (msWoken.threads 2).map (fun t => (t.regs.get .rax, t.rip)) =
        some (1#64, codeBase + 2#64)) := by
  constructor
  · intro ms' h; unfold MtFutexStep at h; rcases h with ⟨_, _, hms'⟩; rw [hms']; rfl
  · let ms0 := mkMs2 futexMem (futexWaitTs 5#64) futexWakeTs
    let ts1Parked : ThreadState := { futexWaitTs 5#64 with rip := codeBase + 2#64, futexWait := some dataBase }
    let msParked : MtState := ms0.setThread 1 ts1Parked
    let ts2Ret : ThreadState := futexWakeTs.syscallRet 1#64 (codeBase + 2#64) 0#64 0#64
    let msWoken : MtState := {
      msParked with
      threads := fun t =>
        if t == 2 then some ts2Ret
        else if t ∈ ([1] : List Tid) then
          (msParked.threads t).map fun wts =>
            { (wts.syscallRet 0#64 wts.rip 0#64 0#64) with futexWait := none }
        else msParked.threads t }
    refine ⟨msParked, msWoken, ?_, rfl, ?_, rfl, rfl⟩
    · unfold MtFutexStep; exact ⟨0#64, 0#64, rfl⟩
    · unfold MtFutexStep
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨0#64, 0#64, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)]
      dsimp only
      refine ⟨[1], fun _ => 0#64, fun _ => 0#64, by decide, by decide, ?_, rfl⟩
      intro wt hwt; simp at hwt; subst hwt; exact ⟨ts1Parked, rfl, rfl, rfl, by decide, by decide⟩

private def futexWaitBitsetTs (uaddr : BitVec 64) (op : BitVec 32) (val : BitVec 64)
    (timeout : BitVec 64) (val3 : BitVec 32) : ThreadState :=
  { regs := ((((RegFile.empty.set .rdi uaddr).set .rsi (op.zeroExtend 64)).set
      .rdx val).set .r10 timeout).set .r9 (val3.zeroExtend 64)
    rip := codeBase }

theorem futex_wait_bitset_mismatch_park_wake_and_errors :
    let tsMismatch := futexWaitBitsetTs dataBase FUTEX_WAIT_BITSET_PRIVATE 9#64 0#64 FUTEX_BITSET_MATCH_ANY
    let tsMatch := futexWaitBitsetTs dataBase FUTEX_WAIT_BITSET_PRIVATE 5#64 0#64 FUTEX_BITSET_MATCH_ANY
    let tsClockRt := futexWaitBitsetTs dataBase (FUTEX_WAIT_BITSET_PRIVATE ||| FUTEX_CLOCK_REALTIME)
      9#64 0#64 FUTEX_BITSET_MATCH_ANY
    let tsZero := futexWaitBitsetTs 0#64 FUTEX_WAIT_BITSET_PRIVATE 5#64 0#64 0#32
    let tsPartial := futexWaitBitsetTs dataBase FUTEX_WAIT_BITSET_PRIVATE 5#64 0#64 1#32
    let tsTimeout := futexWaitBitsetTs dataBase FUTEX_WAIT_BITSET_PRIVATE 5#64 1#64 FUTEX_BITSET_MATCH_ANY
    let tsWaitClockRt := futexWaitBitsetTs dataBase (FUTEX_WAIT ||| FUTEX_CLOCK_REALTIME) 5#64 0#64 0#32
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 tsMismatch) 1 tsMismatch 2 ms' →
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (-EAGAIN, codeBase + 2#64, none)) ∧
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 tsClockRt) 1 tsClockRt 2 ms' →
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (-EAGAIN, codeBase + 2#64, none)) ∧
    (∃ msParked msWoken,
      MtFutexStep (mkMs2 futexMem tsMatch futexWakeTs) 1 tsMatch 2 msParked ∧
      (msParked.threads 1).map (fun t => (t.rip, t.futexWait)) =
        some (codeBase + 2#64, some dataBase) ∧
      MtFutexStep msParked 2 futexWakeTs 2 msWoken ∧
      (msWoken.threads 1).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (0#64, codeBase + 2#64, none)) ∧
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 tsZero) 1 tsZero 2 ms' →
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip, t.status)) =
        some (-EINVAL, codeBase + 2#64, .Running)) ∧
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 tsPartial) 1 tsPartial 2 ms' →
      (ms'.threads 1).map (fun t => (t.rip, t.futexWait, t.futexBitset)) =
        some (codeBase + 2#64, some dataBase, 1#32)) ∧
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 tsTimeout) 1 tsTimeout 2 ms' →
      (ms'.threads 1).map (·.status) = some (.Exception "unmodeled futex wait timeout")) ∧
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 tsWaitClockRt) 1 tsWaitClockRt 2 ms' →
      (ms'.threads 1).map (·.status) = some (.Exception "unmodeled futex op")) := by
  intro tsMismatch tsMatch tsClockRt tsZero tsPartial tsTimeout tsWaitClockRt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_left (by decide), ite_eq_right (by decide)] at h
    rcases h with ⟨_, _, hms'⟩
    rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)] at hms'
    dsimp only at hms'
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_left (by decide), ite_eq_right (by decide)] at h
    rcases h with ⟨_, _, hms'⟩
    rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)] at hms'
    dsimp only at hms'
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · let ms0 := mkMs2 futexMem tsMatch futexWakeTs
    let ts1Parked : ThreadState :=
      { tsMatch with rip := codeBase + 2#64, futexWait := some dataBase, futexBitset := FUTEX_BITSET_MATCH_ANY }
    let msParked : MtState := ms0.setThread 1 ts1Parked
    let ts2Ret : ThreadState := futexWakeTs.syscallRet 1#64 (codeBase + 2#64) 0#64 0#64
    let msWoken : MtState := {
      msParked with
      threads := fun t =>
        if t == 2 then some ts2Ret
        else if t ∈ ([1] : List Tid) then
          (msParked.threads t).map fun wts =>
            { (wts.syscallRet 0#64 wts.rip 0#64 0#64) with futexWait := none }
        else msParked.threads t }
    refine ⟨msParked, msWoken, ?_, rfl, ?_, rfl⟩
    · unfold MtFutexStep
      rw [ite_eq_left (by decide), ite_eq_right (by decide)]
      refine ⟨0#64, 0#64, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)]
      dsimp only
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only [msParked, ts1Parked]; congr 2 <;> decide
    · unfold MtFutexStep
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨0#64, 0#64, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)]
      dsimp only
      refine ⟨[1], fun _ => 0#64, fun _ => 0#64, by decide, by decide, ?_, rfl⟩
      intro wt hwt; simp at hwt; subst hwt; exact ⟨ts1Parked, rfl, rfl, rfl, by decide, by decide⟩
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_left (by decide), ite_eq_right (by decide)] at h
    rcases h with ⟨_, _, hms'⟩
    rw [ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_left (by decide), ite_eq_right (by decide)] at h
    rcases h with ⟨_, _, hms'⟩
    rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)] at hms'
    dsimp only at hms'
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at hms'
    rw [hms']; simp only [MtState.setThread, mkMs1, beq_self_eq_true, ↓reduceIte, Option.map_some]
    decide
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_left (by decide), ite_eq_left (by decide)] at h
    rw [h]; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
    rw [h]; rfl

private def futexCallTs (uaddr : BitVec 64) (op : BitVec 32) (val val2 uaddr2 : BitVec 64)
    (val3 : BitVec 32) : ThreadState :=
  { regs := (((((RegFile.empty.set .rdi uaddr).set .rsi (op.zeroExtend 64)).set
      .rdx val).set .r10 val2).set .r8 uaddr2).set .r9 (val3.zeroExtend 64)
    rip := codeBase }

private def mkFutexWakeOpVal3 (opCode cmpCode oparg cmparg : BitVec 32) : BitVec 32 :=
  ((opCode &&& 0xf#32) <<< 28) ||| ((cmpCode &&& 0xf#32) <<< 24) |||
    ((oparg &&& 0xfff#32) <<< 12) ||| (cmparg &&& 0xfff#32)

private def wakeThreads (ms : MtState) (tid : Tid) (parentTs : ThreadState) (woken : List Tid) :
    Tid → Option ThreadState :=
  fun t =>
    if t == tid then some parentTs
    else if t ∈ woken then
      (ms.threads t).map fun wts =>
        { (wts.syscallRet 0#64 wts.rip 0#64 0#64) with futexWait := none }
    else ms.threads t

private def requeueThreads (ms : MtState) (tid : Tid) (parentTs : ThreadState)
    (woken requeued : List Tid) (uaddr2 : BitVec 64) : Tid → Option ThreadState :=
  fun t =>
    if t == tid then some parentTs
    else if t ∈ woken then
      (ms.threads t).map fun wts =>
        { (wts.syscallRet 0#64 wts.rip 0#64 0#64) with futexWait := none }
    else if t ∈ requeued then
      (ms.threads t).map fun rts => { rts with futexWait := some uaddr2 }
    else ms.threads t

private def wakeOpThreads (ms : MtState) (tid : Tid) (parentTs : ThreadState)
    (woken1 woken2 : List Tid) : Tid → Option ThreadState :=
  fun t =>
    if t == tid then some parentTs
    else if t ∈ woken1 ∨ t ∈ woken2 then
      (ms.threads t).map fun wts =>
        { (wts.syscallRet 0#64 wts.rip 0#64 0#64) with futexWait := none }
    else ms.threads t

theorem futex_wait_wake_bitset_mask_and_errors :
    let tsWait := futexWaitBitsetTs dataBase FUTEX_WAIT_BITSET_PRIVATE 5#64 0#64 0x1#32
    let tsWakeDisj := futexCallTs dataBase FUTEX_WAKE_BITSET_PRIVATE 1#64 0#64 0#64 0x2#32
    let tsWakeOverlap := futexCallTs dataBase FUTEX_WAKE_BITSET_PRIVATE 1#64 0#64 0#64 0x3#32
    let tsWakeZero := futexCallTs 0#64 FUTEX_WAKE_BITSET 1#64 0#64 0#64 0#32
    let tsWakeClockRt := futexCallTs dataBase (FUTEX_WAKE_BITSET ||| FUTEX_CLOCK_REALTIME) 1#64 0#64 0#64 0x1#32
    (∃ msParked msDisj msWoken,
      MtFutexStep (mkMs3 futexMem tsWait tsWakeDisj tsWakeOverlap) 1 tsWait 2 msParked ∧
      (msParked.threads 1).map (fun t => (t.rip, t.futexWait, t.futexBitset)) =
        some (codeBase + 2#64, some dataBase, 0x1#32) ∧
      MtFutexStep msParked 2 tsWakeDisj 2 msDisj ∧
      (∀ ms', MtFutexStep msParked 2 tsWakeDisj 2 ms' →
        (ms'.threads 2).map (fun t => (t.regs.get .rax, t.rip)) = some (0#64, codeBase + 2#64) ∧
        (ms'.threads 1).map (fun t => (t.futexWait, t.futexBitset)) = some (some dataBase, 0x1#32)) ∧
      MtFutexStep msParked 3 tsWakeOverlap 2 msWoken ∧
      (msWoken.threads 1).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (0#64, codeBase + 2#64, none) ∧
      (msWoken.threads 3).map (fun t => (t.regs.get .rax, t.rip)) =
        some (1#64, codeBase + 2#64)) ∧
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 tsWakeZero) 1 tsWakeZero 2 ms' →
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip, t.status)) =
        some (-EINVAL, codeBase + 2#64, .Running)) ∧
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 tsWakeClockRt) 1 tsWakeClockRt 2 ms' →
      (ms'.threads 1).map (·.status) = some (.Exception "unmodeled futex op")) := by
  intro tsWait tsWakeDisj tsWakeOverlap tsWakeZero tsWakeClockRt
  refine ⟨?_, ?_, ?_⟩
  · let ms0 := mkMs3 futexMem tsWait tsWakeDisj tsWakeOverlap
    let ts1Parked : ThreadState :=
      { tsWait with rip := codeBase + 2#64, futexWait := some dataBase, futexBitset := 0x1#32 }
    let msParked : MtState := ms0.setThread 1 ts1Parked
    let msDisj : MtState :=
      { msParked with threads := wakeThreads msParked 2 (tsWakeDisj.syscallRet 0#64 (codeBase + 2#64) 0#64 0#64) [] }
    let msWoken : MtState :=
      { msParked with threads := wakeThreads msParked 3 (tsWakeOverlap.syscallRet 1#64 (codeBase + 2#64) 0#64 0#64) [1] }
    refine ⟨msParked, msDisj, msWoken, ?_, rfl, ?_, ?_, ?_, rfl, rfl⟩
    · unfold MtFutexStep
      rw [ite_eq_left (by decide), ite_eq_right (by decide)]
      refine ⟨0#64, 0#64, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)]
      dsimp only
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      dsimp only [msParked, ts1Parked]; congr 2 <;> decide
    · unfold MtFutexStep
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨0#64, 0#64, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)]
      dsimp only
      refine ⟨[], fun _ => 0#64, fun _ => 0#64, by decide, by decide, ?_, rfl⟩
      intro wt hwt; simp at hwt
    · intro ms' h
      unfold MtFutexStep at h
      rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
      rcases h with ⟨rcx', r11', h⟩
      rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)] at h
      dsimp only at h
      rcases h with ⟨woken, wokenRcx, wokenR11, _, _, hwoken, hms'⟩
      have hw0 : woken = [] := by
        cases woken with
        | nil => rfl
        | cons wt rest =>
          rcases hwoken wt (by simp) with ⟨wts, hth, _, hfw, _, hmask⟩
          by_cases h1 : wt = 1
          · subst h1
            have hts : wts = ts1Parked := by
              simpa [msParked, ms0, mkMs3, MtState.setThread] using hth.symm
            subst hts; exact absurd (by decide) hmask
          · by_cases h2 : wt = 2
            · subst h2
              have hts : wts = tsWakeDisj := by
                simpa [msParked, ms0, mkMs3, MtState.setThread] using hth.symm
              subst hts; simp [tsWakeDisj, futexCallTs] at hfw
            · by_cases h3 : wt = 3
              · subst h3
                have hts : wts = tsWakeOverlap := by
                  simpa [msParked, ms0, mkMs3, MtState.setThread] using hth.symm
                subst hts; simp [tsWakeOverlap, futexCallTs] at hfw
              · simp [msParked, ms0, mkMs3, MtState.setThread, h1, h2, h3] at hth
      subst hw0; rw [hms']; exact ⟨rfl, rfl⟩
    · unfold MtFutexStep
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨0#64, 0#64, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)]
      dsimp only
      refine ⟨[1], fun _ => 0#64, fun _ => 0#64, by decide, by decide, ?_, rfl⟩
      intro wt hwt; simp at hwt; subst hwt; exact ⟨ts1Parked, rfl, rfl, rfl, by decide, by decide⟩
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, hms'⟩
    rw [ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)] at h
    rw [h]; rfl

theorem futex_requeue_and_cmp_requeue :
    let uaddr2 := dataBase + 4#64
    let tsNegWake := futexCallTs dataBase FUTEX_REQUEUE_PRIVATE 0xffffffff#64 1#64 uaddr2 0#32
    let tsNegRequeue := futexCallTs dataBase FUTEX_CMP_REQUEUE_PRIVATE 1#64 0xffffffff#64 uaddr2 5#32
    let tsCmpMismatch := futexCallTs dataBase FUTEX_CMP_REQUEUE_PRIVATE 1#64 1#64 uaddr2 9#32
    let tsPlainRequeue := futexCallTs dataBase FUTEX_REQUEUE_PRIVATE 0#64 1#64 uaddr2 9#32
    let tsCmpMatch := futexCallTs dataBase FUTEX_CMP_REQUEUE_PRIVATE 1#64 1#64 uaddr2 5#32
    let tsWakeDisj := futexCallTs uaddr2 FUTEX_WAKE_BITSET_PRIVATE 1#64 0#64 0#64 0x1#32
    let tsWakeMatch := futexCallTs uaddr2 FUTEX_WAKE_BITSET_PRIVATE 1#64 0#64 0#64 0x4#32
    let tsW1 : ThreadState :=
      { rip := codeBase + 2#64, status := .Running, futexWait := some dataBase, futexBitset := 0x1#32 }
    let tsW2 : ThreadState :=
      { rip := codeBase + 2#64, status := .Running, futexWait := some dataBase, futexBitset := 0x4#32 }
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 tsNegWake) 1 tsNegWake 2 ms' →
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip)) = some (-EINVAL, codeBase + 2#64)) ∧
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 tsNegRequeue) 1 tsNegRequeue 2 ms' →
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip)) = some (-EINVAL, codeBase + 2#64)) ∧
    (∀ ms', MtFutexStep (mkMs1 futexMem 1 tsCmpMismatch) 1 tsCmpMismatch 2 ms' →
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip)) = some (-EAGAIN, codeBase + 2#64)) ∧
    (∃ msPlain,
      MtFutexStep (mkMs2 futexMem tsW2 tsPlainRequeue) 2 tsPlainRequeue 2 msPlain ∧
      (msPlain.threads 1).map (fun t => (t.futexWait, t.futexBitset)) = some (some uaddr2, 0x4#32) ∧
      (msPlain.threads 2).map (fun t => (t.regs.get .rax, t.rip)) = some (1#64, codeBase + 2#64)) ∧
    (∃ msReq msWoken2,
      MtFutexStep (mkMs3 futexMem tsW1 tsW2 tsCmpMatch) 3 tsCmpMatch 2 msReq ∧
      (msReq.threads 1).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (0#64, codeBase + 2#64, none) ∧
      (msReq.threads 2).map (fun t => (t.rip, t.futexWait, t.futexBitset)) =
        some (codeBase + 2#64, some uaddr2, 0x4#32) ∧
      (msReq.threads 3).map (fun t => (t.regs.get .rax, t.rip)) =
        some (2#64, codeBase + 2#64) ∧
      (∀ ms', MtFutexStep (msReq.setThread 3 tsWakeDisj) 3 tsWakeDisj 2 ms' →
        (ms'.threads 3).map (·.regs.get .rax) = some 0#64 ∧
        (ms'.threads 2).map (fun t => (t.futexWait, t.futexBitset)) = some (some uaddr2, 0x4#32)) ∧
      MtFutexStep (msReq.setThread 3 tsWakeMatch) 3 tsWakeMatch 2 msWoken2 ∧
      (msWoken2.threads 2).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (0#64, codeBase + 2#64, none) ∧
      (msWoken2.threads 3).map (fun t => (t.regs.get .rax, t.rip)) =
        some (1#64, codeBase + 2#64)) := by
  intro uaddr2 tsNegWake tsNegRequeue tsCmpMismatch tsPlainRequeue tsCmpMatch tsWakeDisj tsWakeMatch tsW1 tsW2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, hms'⟩
    rw [ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, hms'⟩
    rw [ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, hms'⟩
    rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide), futexKeyCheck_eq_ok (by decide)] at hms'
    dsimp only at hms'
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at hms'
    rw [hms']; rfl
  · let ms0 := mkMs2 futexMem tsW2 tsPlainRequeue
    let msPlain : MtState :=
      { ms0 with threads := requeueThreads ms0 2 (tsPlainRequeue.syscallRet 1#64 (codeBase + 2#64) 0#64 0#64) [] [1] uaddr2 }
    refine ⟨msPlain, ?_, rfl, rfl⟩
    unfold MtFutexStep
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨0#64, 0#64, ?_⟩
    rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide), futexKeyCheck_eq_ok (by decide)]
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨[], [1], fun _ => 0#64, fun _ => 0#64, by decide, by decide, by decide, by decide, by decide,
      Or.inr rfl, ?_, ?_, rfl⟩
    · intro wt hwt; simp at hwt
    · intro rt hrt; simp at hrt; subst hrt; exact ⟨tsW2, rfl, rfl, rfl, by decide⟩
  · let ms0 := mkMs3 futexMem tsW1 tsW2 tsCmpMatch
    let msReq : MtState :=
      { ms0 with threads := requeueThreads ms0 3 (tsCmpMatch.syscallRet 2#64 (codeBase + 2#64) 0#64 0#64) [1] [2] uaddr2 }
    let msReqWake : MtState := msReq.setThread 3 tsWakeMatch
    let msWoken2 : MtState :=
      { msReqWake with threads := wakeThreads msReqWake 3 (tsWakeMatch.syscallRet 1#64 (codeBase + 2#64) 0#64 0#64) [2] }
    refine ⟨msReq, msWoken2, ?_, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
    · unfold MtFutexStep
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨0#64, 0#64, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide), futexKeyCheck_eq_ok (by decide)]
      dsimp only
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
      refine ⟨[1], [2], fun _ => 0#64, fun _ => 0#64, by decide, by decide, by decide, by decide, by decide,
        Or.inr rfl, ?_, ?_, rfl⟩
      · intro wt hwt; simp at hwt; subst hwt; exact ⟨tsW1, rfl, rfl, rfl, by decide⟩
      · intro rt hrt; simp at hrt; subst hrt; exact ⟨tsW2, rfl, rfl, rfl, by decide⟩
    · intro ms' h
      unfold MtFutexStep at h
      rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
      rcases h with ⟨rcx', r11', h⟩
      rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)] at h
      dsimp only at h
      rcases h with ⟨woken, wokenRcx, wokenR11, _, _, hwoken, hms'⟩
      have hw0 : woken = [] := by
        cases woken with
        | nil => rfl
        | cons wt rest =>
          rcases hwoken wt (by simp) with ⟨wts, hth, _, hfw, _, hmask⟩
          by_cases h1 : wt = 1
          · subst h1
            have hts : wts = { (tsW1.syscallRet 0#64 tsW1.rip 0#64 0#64) with futexWait := none } := by
              simpa [msReq, ms0, mkMs3, MtState.setThread, requeueThreads] using hth.symm
            subst hts; simp at hfw
          · by_cases h2 : wt = 2
            · subst h2
              have hts : wts = { tsW2 with futexWait := some uaddr2 } := by
                simpa [msReq, ms0, mkMs3, MtState.setThread, requeueThreads] using hth.symm
              subst hts; exact absurd (by decide) hmask
            · by_cases h3 : wt = 3
              · subst h3
                have hts : wts = tsWakeDisj := by
                  simpa [msReq, ms0, mkMs3, MtState.setThread, requeueThreads] using hth.symm
                subst hts; simp [tsWakeDisj, futexCallTs] at hfw
              · simp [msReq, ms0, mkMs3, MtState.setThread, requeueThreads, h1, h2, h3] at hth
      subst hw0; rw [hms']; exact ⟨rfl, rfl⟩
    · unfold MtFutexStep
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      refine ⟨0#64, 0#64, ?_⟩
      rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)]
      dsimp only
      refine ⟨[2], fun _ => 0#64, fun _ => 0#64, by decide, by decide, ?_, rfl⟩
      intro wt hwt; simp at hwt; subst hwt
      exact ⟨{ tsW2 with futexWait := some uaddr2 }, rfl, rfl, rfl, by decide, by decide⟩

private def wakeOpMem : Memory :=
  futexMem.writeBytes (dataBase + 4#64) (leBytes32 10#32)

theorem futex_wake_op_ops_cmp_and_errors :
    let uaddr1 := dataBase
    let uaddr2 := dataBase + 4#64
    let unmappedAddr := 0x11000#64
    let tsW1 : ThreadState := { rip := codeBase + 2#64, status := .Running, futexWait := some uaddr1 }
    let tsW2 : ThreadState := { rip := codeBase + 2#64, status := .Running, futexWait := some uaddr2 }
    let tsAddEq := futexCallTs uaddr1 FUTEX_WAKE_OP_PRIVATE 1#64 1#64 uaddr2
      (mkFutexWakeOpVal3 FUTEX_OP_ADD FUTEX_OP_CMP_EQ 7#32 10#32)
    let tsOrShiftLt := futexCallTs uaddr1 FUTEX_WAKE_OP_PRIVATE 1#64 1#64 uaddr2
      (mkFutexWakeOpVal3 (FUTEX_OP_OR ||| FUTEX_OP_OPARG_SHIFT) FUTEX_OP_CMP_LT 2#32 5#32)
    let tsBadOp := futexCallTs uaddr1 FUTEX_WAKE_OP_PRIVATE 1#64 1#64 uaddr2
      (mkFutexWakeOpVal3 5#32 FUTEX_OP_CMP_EQ 1#32 10#32)
    let tsBadCmp := futexCallTs uaddr1 FUTEX_WAKE_OP_PRIVATE 1#64 1#64 uaddr2
      (mkFutexWakeOpVal3 FUTEX_OP_ADD 6#32 7#32 10#32)
    let tsUnmapped2 := futexCallTs uaddr1 FUTEX_WAKE_OP_PRIVATE 1#64 1#64 unmappedAddr
      (mkFutexWakeOpVal3 FUTEX_OP_ADD FUTEX_OP_CMP_EQ 1#32 0#32)
    (∃ ms',
      MtFutexStep (mkMs3 wakeOpMem tsW1 tsW2 tsAddEq) 3 tsAddEq 2 ms' ∧
      ms'.shared.mem.read32 uaddr2 = 17#32 ∧
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (0#64, codeBase + 2#64, none) ∧
      (ms'.threads 2).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (0#64, codeBase + 2#64, none) ∧
      (ms'.threads 3).map (fun t => (t.regs.get .rax, t.rip)) =
        some (2#64, codeBase + 2#64)) ∧
    (∃ ms',
      MtFutexStep (mkMs3 wakeOpMem tsW1 tsW2 tsOrShiftLt) 3 tsOrShiftLt 2 ms' ∧
      ms'.shared.mem.read32 uaddr2 = 14#32 ∧
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (0#64, codeBase + 2#64, none) ∧
      (ms'.threads 2).map (·.futexWait) = some (some uaddr2) ∧
      (ms'.threads 3).map (fun t => (t.regs.get .rax, t.rip)) =
        some (1#64, codeBase + 2#64)) ∧
    (∀ ms', MtFutexStep (mkMs3 wakeOpMem tsW1 tsW2 tsOrShiftLt) 3 tsOrShiftLt 2 ms' →
      ms'.shared.mem.read32 uaddr2 = 14#32 ∧
      (ms'.threads 2).map (·.futexWait) = some (some uaddr2)) ∧
    (∀ ms', MtFutexStep (mkMs1 wakeOpMem 1 tsBadOp) 1 tsBadOp 2 ms' →
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip)) = some (-ENOSYS, codeBase + 2#64) ∧
      ms'.shared.mem.read32 uaddr2 = 10#32) ∧
    (∀ ms', MtFutexStep (mkMs1 wakeOpMem 1 tsBadCmp) 1 tsBadCmp 2 ms' →
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip)) = some (-ENOSYS, codeBase + 2#64) ∧
      ms'.shared.mem.read32 uaddr2 = 17#32) ∧
    (∀ ms', MtFutexStep (mkMs1 wakeOpMem 1 tsUnmapped2) 1 tsUnmapped2 2 ms' →
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.rip)) = some (-EFAULT, codeBase + 2#64)) := by
  intro uaddr1 uaddr2 unmappedAddr tsW1 tsW2 tsAddEq tsOrShiftLt tsBadOp tsBadCmp tsUnmapped2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · let ms0 := mkMs3 wakeOpMem tsW1 tsW2 tsAddEq
    let ms' : MtState := {
      shared := { ms0.shared with mem := wakeOpMem.writeBytes uaddr2 (leBytes32 17#32) }
      threads := wakeOpThreads ms0 3 (tsAddEq.syscallRet 2#64 (codeBase + 2#64) 0#64 0#64) [1] [2] }
    refine ⟨ms', ?_, by decide, rfl, rfl, rfl⟩
    unfold MtFutexStep
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨0#64, 0#64, ?_⟩
    rw [futexKeyCheck_eq_ok (by decide), futexKeyCheck_eq_ok (by decide)]; dsimp only
    rw [futexWakeOpDecode_eq (res := (FUTEX_OP_ADD, FUTEX_OP_CMP_EQ, 7#32, 10#32)) (by decide)]; dsimp only
    rw [futexWakeOpCompute_eq (res := some 7#32) (by decide)]; dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [futexWakeOpCmp_eq (res := some true) (by decide)]; dsimp only
    refine ⟨[1], [2], fun _ => 0#64, fun _ => 0#64, by decide, by decide, by decide, by decide, by decide,
      ?_, ?_, ?_⟩
    · intro wt hwt; simp at hwt; subst hwt; exact ⟨tsW1, rfl, rfl, rfl, by decide⟩
    · intro wt hwt; simp at hwt; subst hwt; exact ⟨tsW2, rfl, rfl, rfl, by decide⟩
    · rw [futexWakeOpCompute_eq (res := some 17#32) (by decide)]; rfl
  · let ms0 := mkMs3 wakeOpMem tsW1 tsW2 tsOrShiftLt
    let ms' : MtState := {
      shared := { ms0.shared with mem := wakeOpMem.writeBytes uaddr2 (leBytes32 14#32) }
      threads := wakeOpThreads ms0 3 (tsOrShiftLt.syscallRet 1#64 (codeBase + 2#64) 0#64 0#64) [1] [] }
    refine ⟨ms', ?_, by decide, rfl, rfl, rfl⟩
    unfold MtFutexStep
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨0#64, 0#64, ?_⟩
    rw [futexKeyCheck_eq_ok (by decide), futexKeyCheck_eq_ok (by decide)]; dsimp only
    rw [futexWakeOpDecode_eq (res := (FUTEX_OP_OR, FUTEX_OP_CMP_LT, 4#32, 5#32)) (by decide)]; dsimp only
    rw [futexWakeOpCompute_eq (res := some 4#32) (by decide)]; dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [futexWakeOpCmp_eq (res := some false) (by decide)]; dsimp only
    refine ⟨[1], [], fun _ => 0#64, fun _ => 0#64, by decide, by decide, by decide, by decide, by decide,
      ?_, ?_, ?_⟩
    · intro wt hwt; simp at hwt; subst hwt; exact ⟨tsW1, rfl, rfl, rfl, by decide⟩
    · intro wt hwt; simp at hwt
    · rw [futexWakeOpCompute_eq (res := some 14#32) (by decide)]; rfl
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨rcx', r11', h⟩
    rw [futexKeyCheck_eq_ok (by decide), futexKeyCheck_eq_ok (by decide)] at h; dsimp only at h
    rw [futexWakeOpDecode_eq (res := (FUTEX_OP_OR, FUTEX_OP_CMP_LT, 4#32, 5#32)) (by decide)] at h; dsimp only at h
    rw [futexWakeOpCompute_eq (res := some 4#32) (by decide)] at h; dsimp only at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h
    rw [futexWakeOpCmp_eq (res := some false) (by decide)] at h; dsimp only at h
    rcases h with ⟨woken1, woken2, wokenRcx, wokenR11, _, _, _, _, hlen2, hw1, _, hms'⟩
    have hw2_nil : woken2 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen2)
    have h2_not_w1 : (2 : Tid) ∉ woken1 := by
      intro hmem
      rcases hw1 2 hmem with ⟨wts, hth, _, hfw, _⟩
      have hts : wts = tsW2 := by simpa [mkMs3] using hth.symm
      subst hts; exact absurd hfw (by decide)
    subst hw2_nil; rw [hms']
    refine ⟨by dsimp only; decide, ?_⟩
    simp [h2_not_w1, mkMs3, tsW2]
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, hms'⟩
    rw [futexKeyCheck_eq_ok (by decide), futexKeyCheck_eq_ok (by decide)] at hms'; dsimp only at hms'
    rw [futexWakeOpDecode_eq (res := (5#32, FUTEX_OP_CMP_EQ, 1#32, 10#32)) (by decide)] at hms'; dsimp only at hms'
    rw [futexWakeOpCompute_eq (res := none) (by decide)] at hms'; dsimp only at hms'
    rw [hms']; exact ⟨rfl, by dsimp only [MtState.setThread]; decide⟩
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, hms'⟩
    rw [futexKeyCheck_eq_ok (by decide), futexKeyCheck_eq_ok (by decide)] at hms'; dsimp only at hms'
    rw [futexWakeOpDecode_eq (res := (FUTEX_OP_ADD, 6#32, 7#32, 10#32)) (by decide)] at hms'; dsimp only at hms'
    rw [futexWakeOpCompute_eq (res := some 7#32) (by decide)] at hms'; dsimp only at hms'
    rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hms'
    rw [futexWakeOpCmp_eq (res := none) (by decide)] at hms'; dsimp only at hms'
    rw [hms']; exact ⟨rfl, by dsimp only; decide⟩
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, hms'⟩
    rw [futexKeyCheck_eq_ok (by decide), futexKeyCheck_eq_ok (by decide)] at hms'; dsimp only at hms'
    rw [futexWakeOpDecode_eq (res := (FUTEX_OP_ADD, FUTEX_OP_CMP_EQ, 1#32, 0#32)) (by decide)] at hms'; dsimp only at hms'
    rw [futexWakeOpCompute_eq (res := some 1#32) (by decide)] at hms'; dsimp only at hms'
    rw [ite_eq_left (by decide)] at hms'
    rw [hms']; rfl

private theorem not_mtStepReaches_of_self_step {prog : X86.Program} {done : MtState → Prop}
    {ms : MtState} (hnd : ¬ done ms) (hself : MtStepU prog ms ms) :
    ¬ MtStepReaches prog done ms := by
  intro h; induction h with
  | here hdone => exact hnd hdone
  | step _ _ _ ih => exact ih _ hself hnd hself

private def blockedTs : ThreadState :=
  { rip := codeBase + 2#64, status := .Running, futexWait := some dataBase }

theorem futex_spurious_wake_and_deadlock_stutter :
    let msBlocked := mkMs1 Mem.empty mainTid blockedTs
    (∃ msWoken, MtStep Program.pureMem msBlocked mainTid msWoken ∧
      (msWoken.threads mainTid).map (fun t => (t.regs.get .rax, t.rip, t.futexWait)) =
        some (0#64, codeBase + 2#64, none)) ∧
    MtStep Program.pureMem msBlocked mainTid msBlocked ∧
    ¬ MtStepReaches Program.pureMem (fun s => s.procStatus ≠ .Running) msBlocked := by
  dsimp only
  let msBlocked := mkMs1 Mem.empty mainTid blockedTs
  have hstutter : MtStep Program.pureMem msBlocked mainTid msBlocked := by
    refine MtStep.futex_deadlock_stutter rfl rfl rfl rfl ?_
    intro t ts' ht
    by_cases h1 : t = mainTid
    · subst h1; simp only [msBlocked, mkMs1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at ht
      subst ht; rfl
    · simp [msBlocked, mkMs1, h1] at ht
  refine ⟨⟨msBlocked.setThread mainTid
      { (blockedTs.syscallRet 0#64 blockedTs.rip 0#64 0#64) with futexWait := none },
      MtStep.futex_spurious_wake rfl rfl rfl rfl, rfl⟩,
    hstutter,
    not_mtStepReaches_of_self_step (by simp [MtState.procStatus, mkMs1]) ⟨mainTid, hstutter⟩⟩

/-! ## 6. Multi-Thread Interleaving `MtSteps` Witnesses (`LOCK XADD` & `LOCK CMPXCHG`) -/

theorem decode_atomic_and_syscall_bytes :
    decode syscallBytes = some (.syscall, 2) ∧
    decode lockXaddBytes = some (.lockXadd .D32 { base := some .rdi } (.reg .rax), 4) ∧
    decode lockCmpxchgBytes = some (.lockCmpxchg .D32 { base := some .rdi } (.reg .rcx), 4) := by
  decide

private def xaddMem : Memory :=
  (mapRxBytes oneRwPageMem codeBase lockXaddBytes).writeBytes dataBase (leBytes32 10#32)
private def xaddTs (inc : BitVec 64) : ThreadState :=
  { regs := (RegFile.empty.set .rdi dataBase).set .rax inc, rip := codeBase }

theorem mt_interleaving_lock_xadd_sum :
    ∃ msFinal, MtSteps Program.pureMem (mkMs2 xaddMem (xaddTs 7#64) (xaddTs 15#64)) msFinal ∧
      msFinal.shared.mem.read32 dataBase = 32#32 ∧
      (msFinal.threads 1).map (·.regs.get .rax) = some 10#64 ∧
      (msFinal.threads 2).map (·.regs.get .rax) = some 17#64 := by
  let inst : Instr := .lockXadd .D32 { base := some .rdi } (.reg .rax)
  let ms0 := mkMs2 xaddMem (xaddTs 7#64) (xaddTs 15#64)
  let ms1 := execThreadPure ms0 1 (xaddTs 7#64) inst 4
  let ms2 := execThreadPure ms1 2 (xaddTs 15#64) inst 4
  have hstep1 : MtStep Program.pureMem ms0 1 ms1 :=
    MtStep.exec rfl rfl rfl rfl (by decide) (by decide) (Or.inl rfl) (agrees_refl _)
  have hstep2 : MtStep Program.pureMem ms1 2 ms2 :=
    MtStep.exec (by decide) rfl rfl rfl (by decide) (by decide) (Or.inl rfl) (agrees_refl _)
  exact ⟨ms2, MtSteps.step ⟨1, hstep1⟩ (MtSteps.step ⟨2, hstep2⟩ (MtSteps.refl ms2)),
    by decide, by decide, by decide⟩

private def casMem : Memory :=
  (mapRxBytes oneRwPageMem codeBase lockCmpxchgBytes).writeBytes dataBase (leBytes32 0#32)
private def casTs (desired : BitVec 64) : ThreadState :=
  { regs := ((RegFile.empty.set .rdi dataBase).set .rax 0#64).set .rcx desired, rip := codeBase }

theorem mt_interleaving_lock_cmpxchg_race :
    ∃ msFinal, MtSteps Program.pureMem (mkMs2 casMem (casTs 1#64) (casTs 2#64)) msFinal ∧
      msFinal.shared.mem.read32 dataBase = 1#32 ∧
      (msFinal.threads 1).map (·.rflags.zf) = some true ∧
      (msFinal.threads 2).map (fun t => (t.rflags.zf, t.regs.get .rax)) = some (false, 1#64) := by
  let inst : Instr := .lockCmpxchg .D32 { base := some .rdi } (.reg .rcx)
  let ms0 := mkMs2 casMem (casTs 1#64) (casTs 2#64)
  let ms1 := execThreadPure ms0 1 (casTs 1#64) inst 4
  let ms2 := execThreadPure ms1 2 (casTs 2#64) inst 4
  have hstep1 : MtStep Program.pureMem ms0 1 ms1 :=
    MtStep.exec rfl rfl rfl rfl (by decide) (by decide) (Or.inl rfl) (agrees_refl _)
  have hstep2 : MtStep Program.pureMem ms1 2 ms2 :=
    MtStep.exec (by decide) rfl rfl rfl (by decide) (by decide) (Or.inl rfl) (agrees_refl _)
  exact ⟨ms2, MtSteps.step ⟨1, hstep1⟩ (MtSteps.step ⟨2, hstep2⟩ (MtSteps.refl ms2)),
    by decide, by decide, by decide⟩

/-! ## 7. `SYS_gettid` (`186`), `SYS_set_tid_address` (`218`), & `SYS_sched_yield` (`24`) -/

private def svcMem : Memory := mapRxBytes oneRwPageMem codeBase syscallBytes
private def gettidTs : ThreadState :=
  { regs := RegFile.empty.set .rax __NR_gettid, rip := codeBase }
private def setTidAddrTs : ThreadState :=
  { regs := (RegFile.empty.set .rax __NR_set_tid_address).set .rdi dataBase, rip := codeBase }
private def schedYieldTs : ThreadState :=
  { regs := RegFile.empty.set .rax __NR_sched_yield, rip := codeBase }

theorem mt_svc_gettid_set_tid_address_sched_yield :
    (∃ ms', MtStep Program.pureMem (mkMs1 svcMem 2 gettidTs) 2 ms' ∧
      (ms'.threads 2).map (fun t => (t.regs.get .rax, t.rip)) = some (2#64, codeBase + 2#64)) ∧
    (∃ ms', MtStep Program.pureMem (mkMs1 svcMem 2 setTidAddrTs) 2 ms' ∧
      (ms'.threads 2).map (fun t => (t.regs.get .rax, t.rip, t.clearChildTid)) =
        some (2#64, codeBase + 2#64, some dataBase)) ∧
    (∃ ms', MtStep Program.pureMem (mkMs1 svcMem 2 schedYieldTs) 2 ms' ∧
      (ms'.threads 2).map (fun t => (t.regs.get .rax, t.rip)) = some (0#64, codeBase + 2#64)) := by
  have hfetch : Program.pureMem.fetchMem svcMem codeBase = some (.syscall, 2) := by decide
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(mkMs1 svcMem 2 gettidTs).setThread 2 (gettidTs.syscallRet 2#64 (codeBase + 2#64) 0#64 0#64),
      MtStep.exec_svc rfl rfl rfl rfl hfetch ?_, rfl⟩
    unfold MtSvcStep; exact ⟨0#64, 0#64, rfl⟩
  · refine ⟨(mkMs1 svcMem 2 setTidAddrTs).setThread 2
      { (setTidAddrTs.syscallRet 2#64 (codeBase + 2#64) 0#64 0#64) with clearChildTid := some dataBase },
      MtStep.exec_svc rfl rfl rfl rfl hfetch ?_, rfl⟩
    unfold MtSvcStep; exact ⟨0#64, 0#64, rfl⟩
  · refine ⟨(mkMs1 svcMem 2 schedYieldTs).setThread 2 (schedYieldTs.syscallRet 0#64 (codeBase + 2#64) 0#64 0#64),
      MtStep.exec_svc rfl rfl rfl rfl hfetch ?_, rfl⟩
    unfold MtSvcStep; exact ⟨0#64, 0#64, rfl⟩

/-- `x86Abi` configures the 12-byte packed `struct epoll_event` layout (`include/uapi/linux/eventpoll.h:77-86`). -/
theorem x86Abi_epoll_event_packed :
    x86Abi.epollEventLayout = .packed12 ∧
    AsmCore.epollEventSize x86Abi = 12 ∧
    AsmCore.epollEventDataOff x86Abi = 4#64 := by
  decide

/-! ## 8. Futex Soundness Regressions (MT-F1..MT-F4) -/

/-- MT-F1: Linux `FUTEX_WAKE_PRIVATE` with `val = 0` or `val = -1` (`0xffffffff`) wakes up to `1`
    waiter (matching `kernel/futex/waitwake.c` post-increment `if (++ret >= nr_wake) break;`). -/
theorem futex_wake_nonpositive_wakes_one :
    let tsParked : ThreadState :=
      { rip := codeBase + 2#64, status := .Running, futexWait := some dataBase, futexPrivate := true }
    let tsWakeZero := futexCallTs dataBase FUTEX_WAKE_PRIVATE 0#64 0#64 0#64 0#32
    let tsWakeNeg  := futexCallTs dataBase FUTEX_WAKE_PRIVATE 0xffffffff#64 0#64 0#64 0#32
    (∃ ms', MtFutexStep (mkMs2 futexMem tsParked tsWakeZero) 2 tsWakeZero 2 ms' ∧
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.futexWait)) = some (0#64, none) ∧
      (ms'.threads 2).map (·.regs.get .rax) = some 1#64) ∧
    (∃ ms', MtFutexStep (mkMs2 futexMem tsParked tsWakeNeg) 2 tsWakeNeg 2 ms' ∧
      (ms'.threads 1).map (fun t => (t.regs.get .rax, t.futexWait)) = some (0#64, none) ∧
      (ms'.threads 2).map (·.regs.get .rax) = some 1#64) := by
  intro tsParked tsWakeZero tsWakeNeg
  constructor
  · let ms0 := mkMs2 futexMem tsParked tsWakeZero
    let ms' : MtState :=
      { ms0 with threads := wakeThreads ms0 2 (tsWakeZero.syscallRet 1#64 (codeBase + 2#64) 0#64 0#64) [1] }
    refine ⟨ms', ?_, rfl, rfl⟩
    unfold MtFutexStep
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨0#64, 0#64, ?_⟩
    rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)]
    dsimp only
    refine ⟨[1], fun _ => 0#64, fun _ => 0#64, by decide, by decide, ?_, rfl⟩
    intro wt hwt; simp at hwt; subst hwt; exact ⟨tsParked, rfl, rfl, rfl, by decide, by decide⟩
  · let ms0 := mkMs2 futexMem tsParked tsWakeNeg
    let ms' : MtState :=
      { ms0 with threads := wakeThreads ms0 2 (tsWakeNeg.syscallRet 1#64 (codeBase + 2#64) 0#64 0#64) [1] }
    refine ⟨ms', ?_, rfl, rfl⟩
    unfold MtFutexStep
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨0#64, 0#64, ?_⟩
    rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)]
    dsimp only
    refine ⟨[1], fun _ => 0#64, fun _ => 0#64, by decide, by decide, ?_, rfl⟩
    intro wt hwt; simp at hwt; subst hwt; exact ⟨tsParked, rfl, rfl, rfl, by decide, by decide⟩

/-- MT-F2: Non-last `MtExitThreadStep` with `clearChildTid = some dataBase` clears `*dataBase := 0`
    and can wake 1 shared waiter (`futexPrivate = false`), while never waking a private waiter
    (`futexPrivate = true`). -/
theorem exit_clear_child_tid_wakes_shared_not_private :
    let tsSharedWaiter : ThreadState :=
      { rip := codeBase + 2#64, status := .Running, futexWait := some dataBase, futexPrivate := false }
    let tsPrivateWaiter : ThreadState :=
      { rip := codeBase + 2#64, status := .Running, futexWait := some dataBase, futexPrivate := true }
    (∃ ms', MtExitThreadStep (mkMs2 exitMem exitTs1 tsSharedWaiter) 1 exitTs1 ms' ∧
      ms'.shared.mem.read32 dataBase = 0#32 ∧
      (ms'.threads 2).map (fun t => (t.regs.get .rax, t.futexWait)) = some (0#64, none)) ∧
    (∀ ms', MtExitThreadStep (mkMs2 exitMem exitTs1 tsPrivateWaiter) 1 exitTs1 ms' →
      (ms'.threads 2).map (·.futexWait) = some (some dataBase)) := by
  intro tsSharedWaiter tsPrivateWaiter
  have hvalid : validUserWrite4Addr exitMem dataBase = true := by decide
  constructor
  · let ms0 := mkMs2 exitMem exitTs1 tsSharedWaiter
    let ts1' : ThreadState := { exitTs1 with status := .Exited 7#64, futexWait := none }
    let ms' : MtState := {
      ms0 with
      shared := { ms0.shared with mem := exitMem.writeBytes dataBase (leBytes32 0#32) }
      threads := wakeThreads ms0 1 ts1' [2] }
    refine ⟨ms', ?_, by decide, rfl⟩
    unfold MtExitThreadStep
    refine ⟨false, ⟨fun h => Bool.noConfusion h, fun hno => False.elim (hno 2 tsSharedWaiter (by decide) rfl rfl)⟩, ?_⟩
    rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    refine ⟨[2], fun _ => 0#64, fun _ => 0#64, by decide, by decide, ?_, ?_⟩
    · intro wt hwt; simp at hwt; subst hwt
      exact ⟨by decide, tsSharedWaiter, rfl, rfl, rfl, rfl⟩
    · simp only [ms', ms0, ts1', exitTs1, mkMs2, hvalid, Bool.false_eq_true, ↓reduceIte]
      congr 1; funext t; dsimp only [wakeThreads]
      split
      · congr 2; decide
      · rfl
  · intro ms' h
    unfold MtExitThreadStep at h; rcases h with ⟨isLast, hisLast, hms'⟩
    have hnotLast : ¬(mkMs2 exitMem exitTs1 tsPrivateWaiter).noOtherLiveThreads 1 :=
      fun hno => hno 2 tsPrivateWaiter (by decide) rfl rfl
    have hisF : isLast = false := by
      cases isLast with | false => rfl | true => exact False.elim (hnotLast (hisLast.mp rfl))
    subst hisF
    simp only [mkMs2, exitTs1, hvalid, Bool.not_true, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte] at hms'
    rcases hms' with ⟨woken, _, _, _, _, hwoken, hms'⟩
    have h2not : (2 : Tid) ∉ woken := by
      intro hmem
      rcases hwoken 2 hmem with ⟨_, wts, hth, _, _, hpriv⟩
      have : wts = tsPrivateWaiter := by simpa [mkMs2] using hth.symm
      subst this; cases hpriv
    rw [hms']; simp [h2not, tsPrivateWaiter]

private theorem futexKeyCheck_eq_trap {vaLim : Nat} {m : Memory} {uaddr : BitVec 64}
    {isPriv reqW : Bool} {msg : String}
    (h : futexKeyCheck vaLim m uaddr isPriv reqW = .trap msg) :
    futexKeyCheck vaLim m uaddr isPriv reqW = .trap msg := h

/-- MT-F3: Shared `FUTEX_WAIT` (without `FUTEX_PRIVATE_FLAG`) on read-only (`PROT_READ`) memory
    traps fail-closed via `futexKeyCheck`. -/
theorem futex_shared_wait_on_ro_traps :
    let roMem := Mem.setPermNonFrozen futexMem dataBase 4096 Perm.ro
    let tsSharedWait := futexCallTs dataBase FUTEX_WAIT 5#64 0#64 0#64 0#32
    ∀ ms', MtFutexStep (mkMs1 roMem 1 tsSharedWait) 1 tsSharedWait 2 ms' →
      (ms'.threads 1).map (·.status) = some (.Exception "unmodeled shared futex on non-writable memory") := by
  intro roMem tsSharedWait ms' h
  unfold MtFutexStep at h
  rw [ite_eq_left (by decide), ite_eq_right (by decide)] at h
  rcases h with ⟨_, _, hms'⟩
  rw [ite_eq_right (by decide),
    futexKeyCheck_eq_trap (msg := "unmodeled shared futex on non-writable memory") (by decide)] at hms'
  dsimp only at hms'
  rw [hms']; rfl

/-- MT-F4: Private and shared futex hash queues are isolated: `FUTEX_WAKE_PRIVATE` cannot wake a
    shared waiter (`futexPrivate = false`), and shared `FUTEX_WAKE` cannot wake a private waiter
    (`futexPrivate = true`). -/
theorem futex_private_shared_isolation :
    let tsSharedWaiter : ThreadState :=
      { rip := codeBase + 2#64, status := .Running, futexWait := some dataBase, futexPrivate := false }
    let tsPrivateWaiter : ThreadState :=
      { rip := codeBase + 2#64, status := .Running, futexWait := some dataBase, futexPrivate := true }
    let tsWakePriv   := futexCallTs dataBase FUTEX_WAKE_PRIVATE 1#64 0#64 0#64 0#32
    let tsWakeShared := futexCallTs dataBase FUTEX_WAKE 1#64 0#64 0#64 0#32
    (∀ ms', MtFutexStep (mkMs2 futexMem tsSharedWaiter tsWakePriv) 2 tsWakePriv 2 ms' →
      (ms'.threads 2).map (·.regs.get .rax) = some 0#64 ∧
      (ms'.threads 1).map (·.futexWait) = some (some dataBase)) ∧
    (∀ ms', MtFutexStep (mkMs2 futexMem tsPrivateWaiter tsWakeShared) 2 tsWakeShared 2 ms' →
      (ms'.threads 2).map (·.regs.get .rax) = some 0#64 ∧
      (ms'.threads 1).map (·.futexWait) = some (some dataBase)) := by
  intro tsSharedWaiter tsPrivateWaiter tsWakePriv tsWakeShared
  constructor
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, h⟩
    rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)] at h
    dsimp only at h
    rcases h with ⟨woken, _, _, _, _, hwoken, hms'⟩
    have hw0 : woken = [] := by
      cases woken with
      | nil => rfl
      | cons wt _ =>
        rcases hwoken wt (by simp) with ⟨wts, hth, _, hfw, hpriv, _⟩
        by_cases h1 : wt = 1
        · subst h1; have : wts = tsSharedWaiter := by simpa [mkMs2] using hth.symm
          subst this; exact absurd hpriv (by decide)
        · by_cases h2 : wt = 2
          · subst h2; have : wts = tsWakePriv := by simpa [mkMs2] using hth.symm
            subst this; simp [tsWakePriv, futexCallTs] at hfw
          · simp [mkMs2, h1, h2] at hth
    subst hw0; rw [hms']; exact ⟨rfl, rfl⟩
  · intro ms' h
    unfold MtFutexStep at h
    rw [ite_eq_right (by decide), ite_eq_left (by decide)] at h
    rcases h with ⟨_, _, h⟩
    rw [ite_eq_right (by decide), futexKeyCheck_eq_ok (by decide)] at h
    dsimp only at h
    rcases h with ⟨woken, _, _, _, _, hwoken, hms'⟩
    have hw0 : woken = [] := by
      cases woken with
      | nil => rfl
      | cons wt _ =>
        rcases hwoken wt (by simp) with ⟨wts, hth, _, hfw, hpriv, _⟩
        by_cases h1 : wt = 1
        · subst h1; have : wts = tsPrivateWaiter := by simpa [mkMs2] using hth.symm
          subst this; exact absurd hpriv (by decide)
        · by_cases h2 : wt = 2
          · subst h2; have : wts = tsWakeShared := by simpa [mkMs2] using hth.symm
            subst this; simp [tsWakeShared, futexCallTs] at hfw
          · simp [mkMs2, h1, h2] at hth
    subst hw0; rw [hms']; exact ⟨rfl, rfl⟩

/-- MT-F5 (D2.A): Non-last `MtExitThreadStep` with `clearChildTid = some dataBase` on read-only
    (`Perm.ro`) memory propagates `futexKeyCheck`'s fail-closed trap to `groupExit` and thread
    status; when exiting as the last thread (`isLast = true`), no futex wake is attempted and the
    process exits cleanly. -/
theorem exit_clear_child_tid_ro_traps :
    let roMem := Mem.setPermNonFrozen exitMem dataBase 4096 Perm.ro
    let tsOther : ThreadState :=
      { rip := codeBase + 2#64, status := .Running }
    (∀ ms', MtExitThreadStep (mkMs2 roMem exitTs1 tsOther) 1 exitTs1 ms' →
      ms'.shared.groupExit = some (.Exception "unmodeled shared futex on non-writable memory") ∧
      (ms'.threads 1).map (·.status) =
        some (.Exception "unmodeled shared futex on non-writable memory")) ∧
    (∀ ms', MtExitThreadStep (mkMs1 roMem 1 exitTs1) 1 exitTs1 ms' →
      ms'.shared.groupExit = some (.Exited 7#64) ∧
      (ms'.threads 1).map (·.status) = some (.Exited 7#64)) := by
  intro roMem tsOther
  have hnotValid : validUserWrite4Addr roMem dataBase = false := by decide
  have htrap :
      futexKeyCheck X86_USER_VA_LIMIT.toNat roMem dataBase false false =
        .trap "unmodeled shared futex on non-writable memory" := by decide
  constructor
  · intro ms' h
    unfold MtExitThreadStep at h; rcases h with ⟨isLast, hisLast, hms'⟩
    have hnotLast : ¬(mkMs2 roMem exitTs1 tsOther).noOtherLiveThreads 1 :=
      fun hno => hno 2 tsOther (by decide) rfl rfl
    have hisF : isLast = false := by
      cases isLast with | false => rfl | true => exact False.elim (hnotLast (hisLast.mp rfl))
    subst hisF
    simp only [mkMs2, exitTs1, hnotValid, Bool.false_eq_true, ↓reduceIte, htrap] at hms'
    rw [hms']; exact ⟨rfl, rfl⟩
  · intro ms' h
    unfold MtExitThreadStep at h; rcases h with ⟨isLast, hisLast, hms'⟩
    have hLast : (mkMs1 roMem 1 exitTs1).noOtherLiveThreads 1 := by
      intro t' ts' hne hth
      have : t' = 1 := by simp [mkMs1] at hth; exact hth.1
      exact absurd this hne
    have hisT : isLast = true := hisLast.mpr hLast
    subst hisT
    simp only [mkMs1, exitTs1, hnotValid, ↓reduceIte] at hms'
    rw [hms']
    exact ⟨by decide, by decide⟩

end X86.Testing.Regression.MtSemantics
